use crate::codec::{id, Check, Map};
use crate::journal::Journal;
use crate::kernel::{resolve, Choice};
use crate::store::Store;
use crate::tree::Changes;
use std::collections::BTreeSet;

impl Journal {
    fn ancestors<'a>(&'a self, tip: &'a str) -> Check<BTreeSet<&'a str>> {
        let mut todo = vec![tip];
        let mut reached = BTreeSet::new();
        while let Some(node) = todo.pop() {
            if reached.insert(node) {
                let (first, second) = self.parents.get(node).ok_or("conflict")?;
                for parent in [first, second] {
                    if !parent.is_empty() {
                        todo.push(parent);
                    }
                }
            }
        }
        Ok(reached)
    }

    fn base<'a>(&'a self, ours: &'a str, theirs: &'a str) -> Check<&'a str> {
        let left = self.ancestors(ours)?;
        let right = self.ancestors(theirs)?;
        let common = left.intersection(&right);
        let mut maximal: BTreeSet<_> = common.clone().copied().collect();
        // Every intermediate node between common ancestors is itself common.
        for &node in common {
            let (first, second) = &self.parents[node];
            maximal.remove(first.as_str());
            maximal.remove(second.as_str());
        }
        if maximal.len() != 1 {
            return Err("conflict");
        }
        maximal.pop_first().ok_or("conflict")
    }
}

fn plan(base: &Map, ours: &Map, theirs: &Map) -> Check<Changes> {
    let mut changes = Changes::new();
    // Paths only in ours are unchanged on the incoming side.
    for path in base.keys().chain(theirs.keys()) {
        let b = base.get(path);
        let x = ours.get(path);
        let y = theirs.get(path);
        match resolve(x == b, y == b, x == y) {
            Choice::Conflict => return Err("conflict"),
            Choice::Theirs => {
                changes.insert(path.clone(), y.cloned());
            }
            Choice::Ours => {}
        }
    }
    Ok(changes)
}

impl Store {
    pub fn merge(
        self,
        name: &str,
        expected: &str,
        incoming: &str,
        required: Option<&str>,
    ) -> Check<String> {
        self.expect(name, expected)?;
        if required.is_some_and(|r| !id(r)) {
            return Err("invalid required ID");
        }
        let base = self.journal.base(expected, incoming)?;
        let changes = plan(
            &self.entries(base)?,
            &self.entries(expected)?,
            &self.entries(incoming)?,
        )?;
        self.edit(name, expected, incoming, required, changes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree::Patch;

    #[test]
    fn delete_versus_edit() {
        let old = Map::from([("a".into(), "old".into())]);
        let edited = Map::from([("a".into(), "new".into())]);
        assert_eq!(plan(&old, &edited, &Map::new()), Err("conflict"));
        assert_eq!(plan(&old, &old, &Map::new()).unwrap()["a"], None);
        assert!(plan(&old, &Map::new(), &Map::new()).unwrap().is_empty());
    }

    #[test]
    fn guarded_merge_and_criss_cross() {
        let repo = std::env::temp_dir().join(format!("tig-merge-{}", std::process::id()));
        let path = repo.to_str().unwrap();
        let open = || Store::open(path, false).unwrap();
        let base = Store::open(path, true).unwrap().init().unwrap();
        open().branch("side", &base).unwrap();
        let write = |name: &str| {
            open()
                .patch(name, &base, || {
                    Ok(Patch::from([(name.into(), Some(name.as_bytes().into()))]))
                })
                .unwrap()
        };
        let left = write("main");
        let right = write("side");
        open().branch("candidate", &left).unwrap();
        let approved = open().merge("candidate", &left, &right, None).unwrap();
        assert_eq!(
            open().merge("main", &left, &right, Some(&base)),
            Err("conflict")
        );
        assert_eq!(
            open()
                .merge("main", &left, &right, Some(&approved))
                .unwrap(),
            approved
        );
        assert_eq!(open().entries(&approved).unwrap().len(), 2);
        let reverse = open().merge("side", &right, &left, None).unwrap();
        assert_ne!(reverse, approved);
        assert_eq!(
            open().merge("main", &approved, &reverse, None),
            Err("conflict")
        );
        assert_eq!(open().recover().unwrap()["main"], approved);
        std::fs::remove_dir_all(repo).unwrap();
    }
}
