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

    def test_no_partial_output(self):
        for suffix in (b"\x00", pack(90), pack(1, 0)):
            p = run(pack(1, 1, 1, 0, 1, 1, 0, 0) + suffix)
            self.assertNotEqual(p.returncode, 0)
            self.assertEqual(p.stdout, b"")


if __name__ == "__main__":
    unittest.main()
