use serde::de::{Deserializer, Error, MapAccess, Visitor};
use std::fmt::{self, Write as _};
use std::io::{self, Read, Write};
use std::process::ExitCode;
use tig::codec::{address, check_codec, Check, Map};
use tig::store::Store;
use tig::tree::Patch;

const HELP: &[u8] = b"tig [-d DIR] COMMAND
  init | recover | head REF | log REF | branch REF ID
  put REF EXPECTED PATH < bytes | rm REF EXPECTED PATH
  snapshot REF EXPECTED < patch.json
  merge REF EXPECTED INCOMING [--require RESULT]
  cat ID PATH | ls ID\n";

struct Edits<'a>(&'a mut bool);

impl<'de> Visitor<'de> for Edits<'_> {
    type Value = Patch;

    fn expecting(&self, out: &mut fmt::Formatter) -> fmt::Result {
        out.write_str("a map of paths to strings or null")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Patch, A::Error> {
        let mut patch = Patch::new();
        while let Some(key) = map.next_key::<String>()? {
            // Report the duplicate even if its second value is missing.
            if patch.contains_key(&key) {
                *self.0 = true;
                return Err(A::Error::custom("duplicate patch key"));
            }
            let value = map.next_value::<Option<String>>()?;
            patch.insert(key, value.map(String::into_bytes));
        }
        Ok(patch)
    }
}

fn parse(data: &[u8]) -> Check<Patch> {
    let mut json = serde_json::Deserializer::from_slice(data);
    let mut duplicate = false;
    let patch = json.deserialize_map(Edits(&mut duplicate)).map_err(|_| {
        if duplicate {
            "duplicate patch key"
        } else {
            "invalid JSON patch"
        }
    })?;
    json.end().map_err(|_| "invalid JSON patch")?;
    Ok(patch)
}

fn json(map: &Map) -> String {
    // Tig uses lowercase \u00xx for every control character.
    let mut out = String::from("{");
    for (i, (key, id)) in map.iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        out.push('"');
        for ch in key.chars() {
            match ch {
                '"' | '\\' => {
                    out.push('\\');
                    out.push(ch);
                }
                '\0'..='\x1f' => write!(out, "\\u{:04x}", ch as u32).unwrap(),
                _ => out.push(ch),
            }
        }
        write!(out, "\":\"{id}\"").unwrap();
    }
    out.push('}');
    out
}

fn input() -> Check<Vec<u8>> {
    let mut data = Vec::new();
    io::stdin()
        .lock()
        .read_to_end(&mut data)
        .map_err(|_| "input error")?;
    Ok(data)
}

fn line(s: String) -> Vec<u8> {
    let mut bytes = s.into_bytes();
    bytes.push(b'\n');
    bytes
}

fn run(words: &[&str]) -> Check<Vec<u8>> {
    let (path, cmd) = match words {
        [] | ["-h" | "--help"] => return Ok(HELP.to_vec()),
        ["sha256"] => return Ok(line(address(&input()?))),
        ["check-codec"] => return check_codec().map(|_| vec![]),
        ["-d" | "--database", dir, tail @ ..] => (*dir, tail),
        _ => ("tig.db", words),
    };
    let open = || Store::open(path, false);
    let reply = match cmd {
        ["init"] => Store::open(path, true)?.init()?,
        ["head", name] => open()?.history().head(name)?.into(),
        ["log", name] => serde_json::to_string(&open()?.history().log(name)?).unwrap(),
        ["ls", id] => json(&open()?.entries(id)?),
        ["recover"] => json(open()?.recover()?),
        ["cat", id, key] => return open()?.cat(id, key),
        ["branch", name, id] => open()?.branch(name, id)?,
        ["snapshot", name, expected] => {
            let bytes = input()?;
            open()?.patch(name, expected, || parse(&bytes))?
        }
        [op @ ("put" | "rm"), name, expected, key] => {
            let value = (*op == "put").then(input).transpose()?;
            open()?.patch(name, expected, || Ok(Patch::from([((*key).into(), value)])))?
        }
        ["merge", name, expected, other] => open()?.merge(name, expected, other, None)?,
        ["merge", name, expected, other, "--require", id] => {
            open()?.merge(name, expected, other, Some(id))?
        }
        _ => return Err("usage"),
    };
    Ok(line(reply))
}

fn main() -> ExitCode {
    let Ok(args) = std::env::args_os()
        .map(|s| s.into_string())
        .collect::<Result<Vec<_>, _>>()
    else {
        return 2.into();
    };
    let words: Vec<_> = args.iter().skip(1).map(String::as_str).collect();
    // run has dropped the lock before either stream can block.
    match run(&words) {
        Ok(bytes) => {
            let mut out = io::stdout().lock();
            if out.write_all(&bytes).and_then(|_| out.flush()).is_ok() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(reason) => {
            if !matches!(&words[..], ["check-codec" | "sha256"]) {
                let _ = io::stderr().lock().write_all(&line(reason.into()));
            }
            match reason {
                "usage" => 2.into(),
                "conflict" => 3.into(),
                _ => ExitCode::FAILURE,
            }
        }
    }
}

#[test]
fn patch_diagnostics_and_escaping() {
    assert_eq!(parse(br#"{"a":null,"\u0061""#), Err("duplicate patch key"));
    for bad in ["[]", "{}!", r#"{"a":false}"#, r#"{"a":"\udfff"}"#] {
        assert_eq!(parse(bad.as_bytes()), Err("invalid JSON patch"));
    }
    assert_eq!(
        json(&Map::from([("a\nλ".into(), "id".into())])),
        r#"{"a\u000aλ":"id"}"#
    );
}
