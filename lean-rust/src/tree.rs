//! Snapshot reads and copy-on-write edits. Published IDs are capabilities
//! for reads only within the locked journal's history.
use crate::codec::{self, blob, bucket, path, read_blob, read_bucket, slot, Check, Map, Snapshot};
use crate::kernel::{decide, Verdict};
use crate::store::Store;
use std::collections::{BTreeMap, HashSet};

pub type Patch = BTreeMap<String, Option<Vec<u8>>>;
pub(crate) type Changes = BTreeMap<String, Option<String>>;

impl Store {
    fn root(&self, id: &str) -> Check<Snapshot> {
        if !self.journal.parents.contains_key(id) {
            return Err("unpublished snapshot");
        }
        self.snapshot(id)
    }

    pub fn cat(&self, id: &str, key: &str) -> Check<Vec<u8>> {
        let root = self.root(id)?;
        let tag = slot(key);
        let child = root.tree.get(&tag).ok_or("unknown key")?;
        let entries = read_bucket(&self.read(child)?, &tag)?;
        let data = self.read(entries.get(key).ok_or("unknown key")?)?;
        Ok(read_blob(&data)?.into())
    }

    fn check_blobs(&self, entries: &Map) -> Check<()> {
        for id in entries.values() {
            read_blob(&self.read(id)?)?;
        }
        Ok(())
    }

    pub fn entries(&self, id: &str) -> Check<Map> {
        let mut out = Map::new();
        for (key, child) in self.root(id)?.tree {
            let entries = read_bucket(&self.read(&child)?, &key)?;
            self.check_blobs(&entries)?;
            out.extend(entries);
        }
        Ok(out)
    }

    pub fn recover(&self) -> Check<&Map> {
        let mut buckets = HashSet::new();
        let mut blobs = HashSet::new();
        for root in self.journal.roots() {
            for (key, child) in self.root(root)?.tree {
                // A valid bucket reused in a different slot must be rejected.
                if buckets.insert((key.clone(), child.clone())) {
                    for id in read_bucket(&self.read(&child)?, &key)?.into_values() {
                        if blobs.insert(id.clone()) {
                            read_blob(&self.read(&id)?)?;
                        }
                    }
                }
            }
        }
        Ok(&self.journal.refs)
    }

    pub(crate) fn expect(&self, name: &str, expected: &str) -> Check<()> {
        if !codec::id(expected) {
            return Err("invalid expected ID");
        }
        if decide(self.journal.head(name) == Ok(expected), true, true) != Verdict::Accept {
            return Err("conflict");
        }
        Ok(())
    }

    // Defer JSON parsing until after CAS, while still reading stdin before locking.
    pub fn patch(
        mut self,
        name: &str,
        expected: &str,
        parse: impl FnOnce() -> Check<Patch>,
    ) -> Check<String> {
        self.expect(name, expected)?;
        let mut changes = Changes::new();
        for (key, value) in parse()? {
            changes.insert(
                key,
                value.map(|bytes| self.stage(blob(&bytes))).transpose()?,
            );
        }
        self.edit(name, expected, "", None, changes)
    }

    pub(crate) fn edit(
        mut self,
        name: &str,
        expected: &str,
        incoming: &str,
        required: Option<&str>,
        changes: Changes,
    ) -> Check<String> {
        let mut tree = self.root(expected)?.tree;
        // Match Tig's error precedence: fetch in path order, validate keys,
        // authenticate old buckets in slot order, then apply the entire patch.
        let mut inputs = BTreeMap::new();
        let mut groups = BTreeMap::<String, Changes>::new();
        for (key, value) in changes {
            let tag = slot(&key);
            if let Some(id) = tree.get(&tag) {
                if !inputs.contains_key(id) {
                    inputs.insert(id.clone(), self.fetch(id)?);
                }
            }
            groups.entry(tag).or_default().insert(key, value);
        }
        if groups.values().any(|g| g.keys().any(|k| !path(k))) {
            return Err("invalid key");
        }
        let mut dirty = BTreeMap::new();
        for tag in groups.keys() {
            let entries = match tree.get(tag) {
                Some(id) => {
                    let bytes = &inputs[id];
                    Self::verified(id, bytes)?;
                    read_bucket(bytes, tag)?
                }
                None => Map::new(),
            };
            dirty.insert(tag.clone(), entries);
        }
        for (tag, edits) in groups {
            let entries = dirty.get_mut(&tag).unwrap();
            for (key, value) in edits {
                match value {
                    Some(id) => {
                        entries.insert(key, id);
                    }
                    None => {
                        entries.remove(&key).ok_or("unknown key")?;
                    }
                }
            }
        }
        for (tag, entries) in dirty {
            if entries.is_empty() {
                tree.remove(&tag);
            } else {
                self.check_blobs(&entries)?;
                tree.insert(tag, self.stage(bucket(&entries))?);
            }
        }
        for (tag, id) in &tree {
            read_bucket(&self.read(id)?, tag)?;
        }
        let next = Snapshot {
            first: expected.into(),
            second: incoming.into(),
            tree,
        };
        let key = self.stage(next.encode())?;
        if required.is_some_and(|id| id != key) {
            return Err("conflict");
        }
        self.publish(name, expected, &key, required)
    }
}

#[test]
fn edits_are_atomic_and_recovery_checks_superseded_data() {
    use std::fs;
    let repo = std::env::temp_dir().join(format!("tig-tree-{}", std::process::id()));
    let path = repo.to_str().unwrap();
    let open = || Store::open(path, false).unwrap();
    let root = Store::open(path, true).unwrap().init().unwrap();
    let old = open()
        .patch("main", &root, || {
            Ok(Patch::from([
                ("a/b".into(), Some(vec![0, 255])),
                ("k157".into(), Some(vec![])),
            ]))
        })
        .unwrap();
    assert_eq!(open().cat(&old, "a/b").unwrap(), [0, 255]);
    assert_eq!(open().patch("main", &root, || panic!()), Err("conflict"));
    assert_eq!(
        open().patch("main", &old, || Ok(Patch::from([
            ("a/b".into(), None),
            ("missing".into(), None)
        ]))),
        Err("unknown key")
    );
    let new = open()
        .patch("main", &old, || Ok(Patch::from([("a/b".into(), None)])))
        .unwrap();
    assert_eq!(open().recover().unwrap()["main"], new);
    let id = open().entries(&old).unwrap()["a/b"].clone();
    fs::remove_file(repo.join(id)).unwrap();
    assert_eq!(open().entries(&new).unwrap().len(), 1);
    assert_eq!(open().recover(), Err("missing object"));
    fs::remove_dir_all(repo).unwrap();
}
