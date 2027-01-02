"""Negative controls for the statement index. Run beside reference.py."""

import unittest

from reference import SIGNATURE, compare, dependencies, require_complete


class IndexTests(unittest.TestCase):
    def test_signatures(self):
        self.assertEqual(SIGNATURE.findall("""
pub mod A
pub data Wrap : Type 0
abbrev pub Hidden : Type 0
  pub returns :
    needs.returns-goal {𝓁}
pub checked {𝓁} : (inputs : Inputs) → main-guarantee inputs ≡ tig inputs.arguments
"""), [("returns", "needs.returns-goal"), ("checked", "(inputs")])

    def test_omissions_are_open(self):
        rows = compare("A | x | analogue | T | scope", {"A.x", "B.x"}, {"T"})
        self.assertEqual(rows["A.x"][0], "analogue")
        self.assertEqual(rows["B.x"][0], "open")

    def test_complete_comparison(self):
        full = "A | x y | analogue | T | scope"
        sources = {"A.x", "A.y"}
        require_complete(compare(full, sources, {"T"}))
        for line in (full.replace("x y", "x"), full.replace("analogue", "partial")):
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, "A[.]y"):
                require_complete(compare(line, sources, {"T"}))

    def test_invalid_claims(self):
        valid = "A | x | partial | T | scope"
        for invalid in (
            valid + "\n" + valid,
            valid.replace("x", "z"),
            valid.replace("T", "Missing"),
            valid.replace("partial", "proved"),
            valid.replace("scope", ""),
        ):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                compare(invalid, {"A.x"}, {"T"})

    def test_untrusted_axiom(self):
        with self.assertRaisesRegex(ValueError, "unexpected dependencies"):
            dependencies("'Tig.T' depends on axioms: [sorryAx]")


if __name__ == "__main__":
    unittest.main()
