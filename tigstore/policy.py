"""Portable specialization of the equality-only Rattle kernel."""
from pathlib import Path

RESOLVE, INSERT, PUBLISH = Path(__file__).with_name("decisions.txt").read_text().splitlines()


def resolve(base, ours, theirs):
    # Rename distinct values in order of appearance, with the base always 0.
    labels = {}
    for value in (base, ours, theirs):
        labels.setdefault(value, len(labels))
    return int(RESOLVE[3 * labels[ours] + labels[theirs]])


def insert(existing, proposed):
    return int(INSERT[2 * (existing is not None) + (existing == proposed)])


def publish(current, expected, clean=True):
    return PUBLISH[2 * (current != expected) + clean] == "1"
