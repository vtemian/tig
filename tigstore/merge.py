"""Conservative three-way merge over immutable snapshots."""
from .kernel import Batch, Damage
from .repo import Conflict
from .objects import valid_id


def ancestors(objects, start):
    pending, graph = [start], {}
    while pending:
        tip = pending.pop()
        if tip not in graph:
            graph[tip] = objects.snapshot(tip)[0]
            pending.extend(graph[tip])
    return graph


def merge_base(objects, left, right):
    graph = ancestors(objects, left)
    common = graph.keys() & ancestors(objects, right).keys()
    # Common ancestors are closed under parent links.
    maximal = common.difference(p for oid in common for p in graph[oid])
    if len(maximal) != 1:
        raise Conflict(f"expected a unique merge base, found {len(maximal)}")
    return maximal.pop()


def plan(objects, base, left, right):
    old, ours, theirs = (objects.snapshot(oid)[1] for oid in (base, left, right))
    batch, paths = Batch(), []
    for slot in old.keys() | theirs.keys():
        if old.get(slot) == theirs.get(slot):
            continue
        b, x, y = (objects.bucket(tree, slot) for tree in (old, ours, theirs))
        for path in b.keys() | y.keys():
            batch.words(4, batch.token(b.get(path)), batch.token(x.get(path)),
                        batch.token(y.get(path)))
            paths.append((path, x.get(path), y.get(path)))
    changes, conflicts = {}, []
    if paths:
        for (path, left, right), action in zip(paths, batch.execute(len(paths))):
            if action == 0:
                conflicts.append(path)
            elif action == 2 and left != right:
                changes[path] = right
            elif action not in (1, 2):
                raise Damage("invalid merge decision")
    return changes, sorted(conflicts)


def merge(repo, ref, expected, incoming, *, require=None):
    if not valid_id(expected) or not valid_id(incoming):
        raise ValueError("merge requires two snapshot IDs")
    with repo.transaction(ref, expected):
        base = merge_base(repo.objects, expected, incoming)
        changes, conflicts = plan(repo.objects, base, expected, incoming)
        if conflicts:
            raise Conflict(f"overlapping edits {conflicts!r}")
        for blob in set(changes.values()) - {None}:
            repo.objects.read("blob", blob)
        with repo.objects.batch():
            tip = repo.objects.edit([expected, incoming], changes)
        if require is not None and tip != require:
            raise Conflict(f"merge result {tip} differs from required snapshot {require}")
        repo.append(ref, expected, tip)
    return tip
