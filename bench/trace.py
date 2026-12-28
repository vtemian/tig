"""One instrumented CLI invocation. Used exclusively by bench.profile."""
from time import perf_counter_ns as clock

entered = clock()

import json
from pathlib import Path
import resource
import runpy
import sqlite3
import sys

from tigstore import objects
from tigstore.kernel import Batch

marks = {"entered": entered}
calls = []
requests = []
cost = {"sql": 0, "links": 0, "queries": 0, "buckets": 0}
connect = sqlite3.connect
execute = Batch.execute
links = objects.links


def timed(method):
    def measure(self, *args, **kwargs):
        start = clock()
        value = method(self, *args, **kwargs)
        cost["sql"] += clock() - start
        return value
    return measure


class Cursor(sqlite3.Cursor):
    fetchone = timed(sqlite3.Cursor.fetchone)
    fetchall = timed(sqlite3.Cursor.fetchall)


class Connection(sqlite3.Connection):
    def execute(self, sql, *args):
        if sql == "BEGIN IMMEDIATE":
            marks["begin"] = clock()
            answer = super().execute(sql, *args)
            marks["acquired"] = clock()
            return answer
        if "acquired" not in marks:
            return super().execute(sql, *args)
        cost["queries"] += 1
        return self.query(sql, *args)

    @timed
    def query(self, *args):
        return self.cursor(factory=Cursor).execute(*args)

    executemany = timed(sqlite3.Connection.executemany)

    def __exit__(self, *args):
        marks["commit"] = clock()
        result = super().__exit__(*args)
        marks["released"] = clock()
        return result


def opening(*args, **kwargs):
    marks["opening"] = clock()
    return connect(*args, factory=Connection, **kwargs)


def project(kind, raw):
    start = clock()
    result = links(kind, raw)
    if "acquired" in marks:
        cost["links"] += clock() - start
    else:
        cost["prefetch"] = cost.get("prefetch", 0) + clock() - start
    cost["buckets"] += kind == "bucket"
    return result


def verdict(self, size):
    start = clock()
    output = execute(self, size)
    calls.append([self.payload[0], len(self.payload), clock() - start])
    requests.append([self.payload.hex(), output.hex()])
    return output


def main():
    sqlite3.connect = opening
    Batch.execute = verdict
    objects.links = project
    sys.argv[0] = str(Path(__file__).resolve().parents[1] / "tig")
    try:
        runpy.run_path(sys.argv[0], run_name="__main__")
    except SystemExit as exc:
        if exc.code:
            raise
    marks["finished"] = clock()
    cpu = [resource.getrusage(who) for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)]
    print(json.dumps(dict(marks=marks, cost=cost, calls=calls, requests=requests,
                          cpu_ns=[round((r.ru_utime + r.ru_stime) * 1e9) for r in cpu])),
          file=sys.stderr)


if __name__ == "__main__":
    main()
