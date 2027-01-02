"""Exercise the actual sha256 command across block and padding boundaries."""

import hashlib
from pathlib import Path
import random
import subprocess
import sys


def main():
    binary = Path(sys.argv[1]).resolve()
    rng = random.Random(20261231)
    lengths = [blocks * 64 + tail
               for blocks in (0, 1, 2, 63, 64, 255, 511, 512)
               for tail in (0, 1, 54, 55, 56, 57, 63)]
    lengths += [20_753, 1_048_576]
    for length in lengths:
        message = rng.randbytes(length)
        expected = hashlib.sha256(message).hexdigest().encode() + b"\n"
        run = subprocess.run([binary, "sha256"], input=message, capture_output=True,
                             check=True, timeout=30)
        if run.stdout != expected or run.stderr:
            raise SystemExit(f"sha256 mismatch at length {length}")
    print(f"sha256 checked {len(lengths)} messages")


if __name__ == "__main__":
    main()
