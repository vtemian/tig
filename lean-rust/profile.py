"""Validate diagnostic receipts and split process CPU by non-overlapping phases."""
import sys
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
PHASES = "other address readLog encodeLog replay readSnapshot readBucket host".split()


def counters(fields):
    unit, total, *columns = fields
    assert unit == "cpu_ns" and len(columns) == len(PHASES)
    times = {}
    calls = {}
    for expected, column in zip(PHASES, columns):
        name, values = column.split("=")
        assert name == expected
        count, ns = map(int, values.split("/"))
        calls[name], times[name] = count, ns
    assert sum(times.values()) == int(total)
    assert calls["replay"] == calls["readLog"] == 1
    return calls, times


def summarize(path):
    if not __debug__:
        raise RuntimeError("run without -O")
    bursts = (HERE / "evidence/lean-native-burst.txt").read_text().splitlines()
    reference = {}
    for line in bursts:
        if line.startswith("worker tig 100 "):
            fields = line.split()
            index, receipt = int(fields[3]), fields[9]
            assert reference.setdefault(index, receipt) == receipt
    assert len(reference) == 100
    lines = Path(path).read_text().splitlines()
    assert "all 100 edits verified" in lines
    states = {}
    writes = []
    for line in lines:
        if line.startswith("head "):
            _, n, *fields = line.split()
            calls, times = counters(fields)
            assert calls["encodeLog"] == 0
            states[int(n)] = (calls, times)
        if line.startswith("put "):
            _, n, receipt, *fields = line.split()
            assert int(n) == len(writes) + 1 and reference[int(n)] == receipt
            calls, times = counters(fields)
            assert calls["encodeLog"] == 1
            if writes:
                assert calls["readSnapshot"] == writes[-1][0]["readSnapshot"] + 1
            writes.append((calls, times))
    assert len(writes) == 100 and sorted(states) == list(range(0, 101, 25))
    for n, (calls, _) in states.items():
        assert calls["readSnapshot"] == states[0][0]["readSnapshot"] + n
    print("100 receipts match. Exclusive mean CPU milliseconds per process")
    print("range total", *PHASES)
    for name, rows in [("all", writes)] + [
        (f"{i + 1}-{i + 25}", writes[i:i + 25]) for i in range(0, 100, 25)
    ] + [(f"head+{n}", [row]) for n, row in states.items()]:
        values = [mean(t[k] for _, t in rows) / 1e6 for k in PHASES]
        print(name, *(f"{v:.3f}" for v in [sum(values), *values]))


if __name__ == "__main__":
    summarize(sys.argv[1])
