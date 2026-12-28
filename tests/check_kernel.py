"""Exhaustively check the emitted rows, including their order."""
from itertools import product
import sys


def reference():
    yield "".join(
        "2" if left == 0 else "1" if right in (0, left) else "0"
        for left, right in product(range(3), repeat=2)
    )
    yield "".join(
        "2" if not exists else str(equal)
        for exists, equal in product(range(2), repeat=2)
    )
    yield "".join(
        str(int(current == 0 and clean))
        for current, clean in product(range(2), repeat=2)
    )


if __name__ == "__main__":
    if sys.stdin.read() != "".join(row + "\n" for row in reference()):
        sys.exit("incorrect or incomplete Rattle output")
