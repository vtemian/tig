"""Black-box checks against the actual verdict executable."""
from itertools import product
import os
import struct
import subprocess
import unittest


def run(batch):
    runner = [os.environ["TIG_RUNNER"]] if os.getenv("TIG_RUNNER") else []
    kernel = os.getenv("TIG_KERNEL", "bazel-bin/kernel")
    return subprocess.run([*runner, kernel], input=batch, capture_output=True, timeout=60)


def pack(*words):
    return struct.pack(f"<{len(words)}Q", *words)


class Native(unittest.TestCase):
    def test_preflight(self):
        requests = bytearray()
        expected = bytearray()
        for seq, seal, count, witness, current, expected_id in product(range(2), repeat=6):
            requests.extend(pack(5, seq, seal, count, witness, current, expected_id))
            anchored = seq and seq == count and seal == witness
            expected.append((1 if current == expected_id else 2) if anchored else 0)
        result = run(requests)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, expected)

    def test_graph(self):
        requests = bytearray()
        expected = bytearray()
        for kind, prior, digest, body in product(range(5), (0, 3, 5), (1, 2), (0, 3)):
            for edges in ([], [(7, 1, 0)], [(7, 2, 7)], [(7, 2, 6)],
                          [(7, 1, 0), (7, 0, 0)], [(7, 1, 0), (8, 1, 0)]):
                requests.extend(pack(1, 1, digest, prior, body, kind, 7, len(edges)))
                for e in edges:
                    requests.extend(pack(*e))
                valid = ((kind == 1 and not edges) or
                         (kind == 2 and edges and all(k == 7 and c == 1 for k, c, _ in edges)) or
                         (kind == 3 and all(c == 2 and k == s for k, c, s in edges)))
                ok = valid and digest == 1 and body != 0 and prior in (0, body)
                expected.append((1 if prior else 2) if ok else 0)
        result = run(requests)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, expected)

    def test_publication(self):
        requests, expected = bytearray(), bytearray()

        def case(result, *words):
            requests.extend(pack(2, *words))
            expected.append(result)

        case(1, 0, 0, 1, 0, 7, 3, 0, 0, 0, 1, 0, 21, 21, 0, 0, 0, 0)
        case(0, 0, 0, 2, 0, 7, 3, 0, 0, 0, 1, 0, 21, 21, 0, 0, 0, 0)
        for known in (0, 7):
            case(int(known == 7), 1, 21, 2, 0, 7, 3, 0, 0, 0, 2, 21, 22, 22,
                 0, known, 0, 0)
        # A merge may reuse a target published on another branch.
        good = [2, 22, 1, 7, 9, 3, 7, 8, 1, 3, 22, 23, 23, 7, 9, 8, 9]
        case(1, *good)
        for i in range(len(good)):
            changed = good.copy()
            changed[i] = 0
            case({3: 2, 4: 3, 8: 1, 13: 2, 14: 1, 16: 1}.get(i, 0), *changed)
        case(3, *good[:-1], 10)
        case(0, 2**64 - 1, *good[1:])
        result = run(requests)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, expected)

    def test_replay(self):
        root = (1, 0, 7, 3, 0, 0, 0, 1, 0, 21, 21)
        fork = (2, 0, 7, 3, 0, 0, 0, 2, 21, 22, 22)
        edit = (2, 7, 8, 3, 7, 0, 1, 3, 22, 23, 23)
        join = (1, 7, 9, 3, 7, 8, 2, 4, 23, 24, 24)
        rows = [join, edit, fork, root]
        requests, expected = bytearray(), bytearray()

        def case(log, ids=(7, 8, 9), tail=(4, 24), tips=None):
            requests.extend(pack(3, *tail, len(log)))
            for entry in log:
                requests.extend(pack(*entry))
            requests.extend(pack(len(ids), *ids, 3, 1, 2, 3))
            expected.append(int(tips is not None))
            expected.extend(pack(*(tips or (0, 0, 0))))

        case(rows, tips=(9, 8, 0))
        case(rows[1:], (7, 8), (3, 23), (7, 8, 0))
        case([], (), (0, 0))
        case(rows, tail=(4, 23))
        case(rows, ids=(7, 8, 9, 10))
        case([join, fork, root])
        for index, value in [(0, 3), (1, 8), (3, 2), (4, 8), (5, 9), (8, 22), (10, 23)]:
            broken = list(join)
            broken[index] = value
            case([broken, edit, fork, root])
        result = run(requests)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, expected)

    def test_no_partial_output(self):
        for suffix in (b"\x00", pack(90), pack(1, 0)):
            p = run(pack(1, 1, 1, 0, 1, 1, 0, 0) + suffix)
            self.assertNotEqual(p.returncode, 0)
            self.assertEqual(p.stdout, b"")


if __name__ == "__main__":
    unittest.main()
