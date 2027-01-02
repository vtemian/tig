pub mod kernel {
    #[derive(Debug, PartialEq, Eq)]
    pub enum Choice {
        Ours,
        Theirs,
        Conflict,
    }

    #[derive(Debug, PartialEq, Eq)]
    pub enum Install {
        Insert,
        Reuse,
        Reject,
    }

    #[derive(Debug, PartialEq, Eq)]
    pub enum Verdict {
        Accept,
        Conflict,
        Invalid,
    }

    include!(concat!(env!("OUT_DIR"), "/kernel.rs"));

    #[test]
    fn bridge() {
        assert_eq!(resolve(true, false, false), Choice::Theirs);
        assert_eq!(resolve(false, true, false), Choice::Ours);
        assert_eq!(resolve(false, false, false), Choice::Conflict);
        assert_eq!(reserve(true, false), Install::Reject);
        assert_eq!(decide(false, true, true), Verdict::Conflict);
        assert_eq!(decide(true, false, true), Verdict::Conflict);
        assert_eq!(decide(true, true, false), Verdict::Invalid);
        assert!(eligible(true, true, true, false, false, false, true));
        assert!(!eligible(false, false, true, true, true, false, true));
    }
}

pub mod codec;
pub mod journal;
mod merge;
pub mod store;
pub mod tree;

#[cfg(test)]
mod test_dir;
