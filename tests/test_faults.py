import unittest

from bench.faults import matrix


class FaultMatrix(unittest.TestCase):
    def test_all_boundaries(self):
        self.assertEqual(len(list(matrix())), 10)
