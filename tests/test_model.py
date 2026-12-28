"""Seeded differential histories against a path-to-bytes oracle."""
import random
import sqlite3
import unittest

from tigstore.merge import merge
from tigstore.repo import Conflict, Repository


def reconcile(base, left, right):
    result = {}
    conflicts = set()
    for path in base.keys() | left.keys() | right.keys():
        original = base.get(path)
        proposals = {left.get(path), right.get(path)} - {original}
        if len(proposals) > 1:
            conflicts.add(path)
        elif (value := next(iter(proposals), original)) is not None:
            result[path] = value
    return result, conflicts


def delta(before, after):
    return {k: after.get(k) for k in before.keys() | after.keys()
            if before.get(k) != after.get(k)}


class Reference(unittest.TestCase):
    def test_histories(self):
        rng = random.Random(20261228)
        db = sqlite3.connect(":memory:", isolation_level=None)
        self.addCleanup(db.close)
        repo = Repository(db)
        head = repo.initialize()
        expected_refs = {"main": head}
        state, history, outcomes = {}, {}, set()

        def variant():
            changed = state.copy()
            for index in rng.sample(range(12), rng.randrange(1, 7)):
                path = f"dir/{index}"
                value = rng.choice([None, b"", b"a", b"b", b"\0"])
                if value is None:
                    changed.pop(path, None)
                else:
                    changed[path] = value
            return changed

        for i in range(128):
            name = f"fork-{i}"
            repo.branch(name, head)
            ours, theirs = variant(), variant()
            first = repo.commit("main", head, delta(state, ours))
            second = repo.commit(name, head, delta(state, theirs))
            history.update({first: ours, second: theirs})
            expected_refs[name] = second
            with self.assertRaises(Conflict):
                repo.commit("main", head, {"stale": b"lost"})
            combined, conflicts = reconcile(state, ours, theirs)
            outcomes.add(bool(conflicts))
            if conflicts:
                with self.assertRaises(Conflict):
                    merge(repo, "main", first, second)
                head, state = first, ours
            else:
                head, state = merge(repo, "main", first, second), combined
            history[head] = state
            expected_refs["main"] = head
            self.assertEqual(repo.head("main"), head)

        self.assertEqual(outcomes, {False, True})
        self.assertEqual(repo.recover(), expected_refs)
        for tip, values in history.items():
            actual = {k: repo.objects.read("blob", blob)
                      for k, blob in repo.objects.entries(tip).items()}
            self.assertEqual(actual, values)
