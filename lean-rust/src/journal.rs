//! Validate all seals, then load authenticated targets, then replay in time order.
//! An authenticated future object does not count as a published parent.
use crate::codec::{address, frame, id, reference, Check, Map, Reader, Snapshot};
use crate::kernel::{decide, eligible, Verdict};
use std::collections::{BTreeMap, HashSet};

const MAGIC: &[u8] = b"Tig 1\n";

struct Event {
    name: String,
    expected: String,
    next: String,
}

impl Event {
    fn encode(&self, out: &mut Vec<u8>) {
        frame(out, &self.name);
        frame(out, &self.expected);
        frame(out, &self.next);
    }

    fn seal(&self, previous: &str) -> String {
        let mut bytes = b"event\0".to_vec();
        frame(&mut bytes, previous);
        self.encode(&mut bytes);
        address(&bytes)
    }
}

pub struct Journal {
    prefix: Vec<u8>,
    seal: String,
    events: Vec<Event>,
    pub refs: Map,
    pub parents: BTreeMap<String, (String, String)>,
}

impl Default for Journal {
    fn default() -> Self {
        Self {
            prefix: MAGIC.to_vec(),
            seal: String::new(),
            events: Vec::new(),
            refs: Map::new(),
            parents: BTreeMap::new(),
        }
    }
}

impl Journal {
    fn decode(mut bytes: Vec<u8>) -> Check<Self> {
        let mut r = Reader(bytes.strip_prefix(MAGIC).ok_or("unknown Tig format")?);
        if r.0.is_empty() {
            return Err("missing journal footer");
        }
        let mut j = Self::default();
        loop {
            let at = bytes.len() - r.0.len();
            let name = r.text()?;
            if name.is_empty() {
                let footer = r.text()?;
                if !r.0.is_empty() {
                    return Err("trailing journal data");
                }
                if j.events.is_empty() || footer != j.seal {
                    return Err("invalid journal footer");
                }
                bytes.truncate(at);
                j.prefix = bytes;
                return Ok(j);
            }
            let e = Event {
                name,
                expected: r.text()?,
                next: r.text()?,
            };
            let seal = r.text()?;
            if !reference(&e.name)
                || !id(&e.next)
                || (!e.expected.is_empty() && !id(&e.expected))
                || !id(&seal)
            {
                return Err("invalid event");
            }
            if e.seal(&j.seal) != seal {
                return Err("event seal mismatch");
            }
            j.events.push(e);
            j.seal = seal;
        }
    }

    pub fn replay(bytes: Vec<u8>, load: impl Fn(&str) -> Check<Snapshot>) -> Check<Self> {
        let mut j = Self::decode(bytes)?;
        let mut targets = BTreeMap::new();
        for e in &j.events {
            if !targets.contains_key(&e.next) {
                targets.insert(e.next.clone(), load(&e.next)?);
            }
        }
        for e in &j.events {
            let t = &targets[&e.next];
            if j.check(e, t, None) != Verdict::Accept {
                return Err("journal rejected");
            }
            j.refs.insert(e.name.clone(), e.next.clone());
            j.parents
                .entry(e.next.clone())
                .or_insert_with(|| (t.first.clone(), t.second.clone()));
        }
        Ok(j)
    }

    // Kernel.lean: valid + check. Empty framed IDs represent Option.none.
    fn check(&self, e: &Event, t: &Snapshot, required: Option<&str>) -> Verdict {
        let valid = eligible(
            self.refs.is_empty(),
            e.expected.is_empty(),
            e.name == "main" && t.first.is_empty() && t.second.is_empty() && t.tree.is_empty(),
            self.parents.contains_key(&e.next),
            t.first == e.expected,
            t.second.is_empty() || self.parents.contains_key(&t.second),
            e.expected != e.next,
        );
        decide(
            self.refs.get(&e.name).map_or("", String::as_str) == e.expected,
            required.is_none_or(|r| r == e.next),
            valid,
        )
    }

    pub fn append(
        self,
        name: &str,
        expected: &str,
        next: &str,
        target: &Snapshot,
        required: Option<&str>,
    ) -> Check<Vec<u8>> {
        if !reference(name) {
            return Err("invalid ref");
        }
        if !id(next) {
            return Err("invalid object ID");
        }
        let e = Event {
            name: name.into(),
            expected: expected.into(),
            next: next.into(),
        };
        match self.check(&e, target, required) {
            Verdict::Conflict => return Err("conflict"),
            Verdict::Invalid => return Err("invalid publication"),
            Verdict::Accept => {}
        }
        Ok(self.record(e))
    }

    fn record(self, e: Event) -> Vec<u8> {
        let mut bytes = self.prefix;
        let seal = e.seal(&self.seal);
        e.encode(&mut bytes);
        frame(&mut bytes, &seal);
        frame(&mut bytes, "");
        frame(&mut bytes, &seal);
        bytes
    }

    pub fn head(&self, name: &str) -> Check<&str> {
        self.refs.get(name).map(String::as_str).ok_or("unknown ref")
    }

    pub fn log(&self, name: &str) -> Check<Vec<&str>> {
        self.head(name)?;
        Ok(self
            .events
            .iter()
            .filter(|e| e.name == name)
            .map(|e| e.next.as_str())
            .collect())
    }

    pub fn roots(&self) -> impl Iterator<Item = &str> {
        let mut visited = HashSet::new();
        self.events
            .iter()
            .rev()
            .map(|e| e.next.as_str())
            .filter(move |id| visited.insert(*id))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn genesis() -> (String, Vec<u8>) {
        let t = Snapshot::default();
        let id = address(&t.encode());
        let bytes = Journal::default()
            .append("main", "", &id, &t, None)
            .unwrap();
        (id, bytes)
    }

    #[test]
    fn refuse_bad_footer_and_seal_before_loading() {
        let (_, mut bytes) = genesis();
        for cut in 0..bytes.len() {
            assert!(Journal::replay(bytes[..cut].to_vec(), |_| panic!()).is_err());
        }
        bytes[14] = b'z';
        assert_eq!(Journal::decode(bytes).err(), Some("event seal mismatch"));
    }

    #[test]
    fn reject_resealed_bad_cas_and_unseen_parents() {
        let (root, bytes) = genesis();
        let load = |_: &str| Ok(Snapshot::default());
        let j = Journal::replay(bytes.clone(), load).unwrap();
        let stale = j.record(Event {
            name: "main".into(),
            expected: String::new(),
            next: root.clone(),
        });
        assert_eq!(Journal::replay(stale, load).err(), Some("journal rejected"));
        let j = Journal::replay(bytes, load).unwrap();
        let bad = Snapshot {
            first: root.clone(),
            second: address(b"absent"),
            tree: Map::new(),
        };
        assert_eq!(
            j.append("main", &root, &address(&bad.encode()), &bad, None),
            Err("invalid publication")
        );
    }
}
