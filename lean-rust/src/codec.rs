//! Tig 1 wire format. All lengths count bytes and every stored object includes its tag.
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

pub type Check<T> = Result<T, &'static str>;
pub type Map = BTreeMap<String, String>;

pub fn address(bytes: &[u8]) -> String {
    const HEX: &[u8] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 15) as usize] as char);
    }
    out
}

pub fn slot(path: &str) -> String {
    format!("{:02x}", Sha256::digest(path.as_bytes())[0])
}

fn hex(s: &str, len: usize) -> bool {
    s.len() == len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn id(s: &str) -> bool {
    hex(s, 64)
}

pub fn reference(s: &str) -> bool {
    (1..=128).contains(&s.len())
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_./-".contains(&b))
}

pub fn path(s: &str) -> bool {
    !s.contains('\0') && s.split('/').all(|c| !matches!(c, "" | "." | ".."))
}

pub fn frame(out: &mut Vec<u8>, s: &str) {
    out.extend((s.len() as u64).to_le_bytes());
    out.extend(s.as_bytes());
}

pub struct Reader<'a>(pub &'a [u8]);

impl Reader<'_> {
    pub fn text(&mut self) -> Check<String> {
        let (size, bytes) = self.0.split_at_checked(8).ok_or("truncated field")?;
        let n = usize::try_from(u64::from_le_bytes(size.try_into().unwrap()))
            .map_err(|_| "truncated field")?;
        let (s, tail) = bytes.split_at_checked(n).ok_or("truncated field")?;
        let value = std::str::from_utf8(s).map_err(|_| "invalid UTF-8")?;
        self.0 = tail;
        Ok(value.to_owned())
    }

    fn entries(mut self, root: bool) -> Check<Map> {
        let mut map = Map::new();
        while !self.0.is_empty() {
            let key = self.text()?;
            let value = self.text()?;
            if !id(&value) || key.is_empty() || map.last_key_value().is_some_and(|(k, _)| k >= &key)
            {
                return Err("invalid or unordered entry");
            }
            if root && !hex(&key, 2) {
                return Err("invalid bucket slot");
            }
            if !root && !path(&key) {
                return Err("invalid key");
            }
            map.insert(key, value);
        }
        Ok(map)
    }
}

fn pairs(mut bytes: Vec<u8>, map: &Map) -> Vec<u8> {
    for (key, value) in map {
        frame(&mut bytes, key);
        frame(&mut bytes, value);
    }
    bytes
}

pub fn blob(data: &[u8]) -> Vec<u8> {
    [b"blob\0", data].concat()
}

pub fn read_blob(bytes: &[u8]) -> Check<&[u8]> {
    bytes.strip_prefix(b"blob\0").ok_or("expected blob")
}

pub fn bucket(map: &Map) -> Vec<u8> {
    pairs(b"bucket\0".to_vec(), map)
}

pub fn read_bucket(bytes: &[u8], key: &str) -> Check<Map> {
    let map = Reader(bytes.strip_prefix(b"bucket\0").ok_or("expected bucket")?).entries(false)?;
    if map.is_empty() {
        return Err("empty bucket");
    }
    if map.keys().any(|k| slot(k) != key) {
        return Err("wrong bucket slot");
    }
    Ok(map)
}

#[derive(Default, Debug, PartialEq, Eq)]
pub struct Snapshot {
    pub first: String,
    pub second: String,
    pub tree: Map,
}

impl Snapshot {
    pub fn encode(&self) -> Vec<u8> {
        let mut bytes = b"snapshot\0".to_vec();
        frame(&mut bytes, &self.first);
        frame(&mut bytes, &self.second);
        pairs(bytes, &self.tree)
    }

    pub fn decode(bytes: &[u8]) -> Check<Self> {
        let mut r = Reader(
            bytes
                .strip_prefix(b"snapshot\0")
                .ok_or("expected snapshot")?,
        );
        let first = r.text()?;
        let second = r.text()?;
        if (!first.is_empty() && !id(&first))
            || (!second.is_empty() && (!id(&second) || first.is_empty()))
        {
            return Err("invalid snapshot parent");
        }
        Ok(Self {
            first,
            second,
            tree: r.entries(true)?,
        })
    }
}

pub fn check_codec() -> Check<()> {
    let bytes = blob(&[0, 255, 17]);
    let key = slot("src/λ");
    let child = bucket(&Map::from([("src/λ".into(), address(&bytes))]));
    let root = Snapshot {
        first: address(&Snapshot::default().encode()),
        tree: Map::from([(key.clone(), address(&child))]),
        ..Snapshot::default()
    };
    if read_blob(&bytes)? != [0, 255, 17]
        || bucket(&read_bucket(&child, &key)?) != child
        || Snapshot::decode(&root.encode())? != root
        || path("x/../y")
        || id(&"A".repeat(64))
        || (0..child.len()).any(|n| read_bucket(&child[..n], &key).is_ok())
    {
        return Err("codec self-test failed");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_genesis_and_binary_round_trip() {
        check_codec().unwrap();
        let genesis = Snapshot::default().encode();
        assert_eq!(
            address(&genesis),
            "38c742f4b63413e7d809f3896ca1a97c150cf67129a70e18696d67a943d55d52"
        );
        assert!(Snapshot::decode(&[genesis.as_slice(), &[1]].concat()).is_err());
    }

    #[test]
    fn refuse_overflow_duplicate_and_wrong_slot() {
        assert_eq!(Reader(&[255; 8]).text(), Err("truncated field"));
        let mut b = bucket(&Map::from([("x".into(), address(b""))]));
        assert_eq!(read_bucket(&b, "00"), Err("wrong bucket slot"));
        b.extend_from_within(7..);
        assert_eq!(
            read_bucket(&b, &slot("x")),
            Err("invalid or unordered entry")
        );
    }
}
