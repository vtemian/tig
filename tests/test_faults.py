import unittest

from bench.faults import matrix


class FaultMatrix(unittest.TestCase):
    def test_all_boundaries(self):
        rows = {(row["engine"], row["fault"]): row for row in matrix()}
        self.assertEqual(len(rows), 10)
        for key in [("tig", "before"), ("tig", "after"), ("git", "after")]:
            self.assertEqual(rows[key]["resume"], "published")
