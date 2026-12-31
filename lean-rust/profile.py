"""Validate diagnostic receipts and split process CPU by non-overlapping phases."""
import sys
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
ORIGINAL = "other address readLog encodeLog replay readSnapshot readBucket host".split()
PACKED = "Packed_addressOf Packed_addressList Packed_slotOf Packed_decode Packed_bucketAt pack unpack hexWord".split()


def counters(fields, phases):
    unit, total, *columns = fields
    assert unit == "cpu_ns" and len(columns) == len(phases)
    times = {}
    calls = {}
    for expected, column in zip(phases, columns):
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
    # Keep the original raw logs usable. The optimized reader dispatches
    # once per distinct root even when the template avoids readSnapshot.
    packed = any(" Packed_decode=" in line for line in lines)
    phases = ORIGINAL + PACKED if packed else ORIGINAL
    roots = "Packed_decode" if packed else "readSnapshot"
    states = {}
    writes = []
    for line in lines:
        if line.startswith("head "):
            _, n, *fields = line.split()
            calls, times = counters(fields, phases)
            assert calls["encodeLog"] == 0
            states[int(n)] = (calls, times)
        if line.startswith("put "):
            _, n, receipt, *fields = line.split()
            assert int(n) == len(writes) + 1 and reference[int(n)] == receipt
            calls, times = counters(fields, phases)
            assert calls["encodeLog"] == 1
            if writes:
                assert calls[roots] == writes[-1][0][roots] + 1
            writes.append((calls, times))
    assert len(writes) == 100 and sorted(states) == list(range(0, 101, 25))
    for n, (calls, _) in states.items():
        assert calls[roots] == states[0][0][roots] + n
    print("100 receipts match. Exclusive mean CPU milliseconds per process")
    print("range total", *phases)
    for name, rows in [("all", writes)] + [
        (f"{i + 1}-{i + 25}", writes[i:i + 25]) for i in range(0, 100, 25)
    ] + [(f"head+{n}", [row]) for n, row in states.items()]:
        values = [mean(t[k] for _, t in rows) / 1e6 for k in phases]
        print(name, *(f"{v:.3f}" for v in [sum(values), *values]))


if __name__ == "__main__":
    summarize(sys.argv[1])
