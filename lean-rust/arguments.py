"""Check raw argv boundaries of the Linux entry point, including argv[0]."""
import subprocess
import sys


def expect(binary, words, err):
    p = subprocess.run(words, executable=binary, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=30)
    actual = p.returncode, p.stdout, p.stderr
    if actual != (2, b"", err):
        raise AssertionError(actual)


if __name__ == "__main__":
    binary = sys.argv[1]
    expect(binary, [b"\xff", "--help"], b"")
    # Keep total argument + pointer space below Linux's typical execve limit.
    args = ["tig"] + ["x"] * 30000
    expect(binary, args, b"usage\n")
    expect(binary, args + [b"\xed\xa0\x80"], b"")
    print("argv[0], 30000 words and invalid final UTF-8 checked")
