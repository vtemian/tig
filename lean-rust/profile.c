// Diagnostic executable only. Account for nested calls exclusively, so
// address() inside a journal operation is charged once. This CLI is synchronous.
#include <lean/lean.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum phase { other, address, readLog, encodeLog, replay, readSnapshot, readBucket, host,
             Packed_addressOf, Packed_addressList, Packed_slotOf, Packed_decode, Packed_bucketAt, pack, unpack, hexWord, phases };
static const char *names[] = {"other", "address", "readLog", "encodeLog", "replay",
                              "readSnapshot", "readBucket", "host",
                              "Packed_addressOf", "Packed_addressList", "Packed_slotOf", "Packed_decode", "Packed_bucketAt", "pack", "unpack", "hexWord"};
static uint64_t counts[phases], elapsed[phases], last;
static enum phase current;

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static enum phase change(enum phase next) {
    uint64_t t = now();
    enum phase old = current;
    elapsed[old] += t - last;
    current = next;
    last = t;
    return old;
}

#define MEASURE(key, call) do { \
    enum phase previous = change(key); \
    counts[key]++; \
    __typeof__(call) value = (call); \
    change(previous); \
    return value; \
} while (0)

typedef lean_object *obj;
#define WRAP_ONE(key, type) \
    extern type __real_l_Tig_##key(obj); \
    type __wrap_l_Tig_##key(obj a) { MEASURE(key, __real_l_Tig_##key(a)); }

WRAP_ONE(address, obj)
WRAP_ONE(readLog, obj)
WRAP_ONE(encodeLog, obj)
WRAP_ONE(replay, uint8_t)
WRAP_ONE(readSnapshot, obj)
WRAP_ONE(Packed_addressOf, obj)
WRAP_ONE(Packed_addressList, obj)
WRAP_ONE(Packed_slotOf, obj)
WRAP_ONE(pack, obj)
WRAP_ONE(unpack, obj)

extern obj __real_l_Tig_packBytes(obj);
obj __wrap_l_Tig_packBytes(obj data) {
    MEASURE(pack, __real_l_Tig_packBytes(data));
}

extern obj __real_l_Tig_unpackBytes(obj);
obj __wrap_l_Tig_unpackBytes(obj data) {
    MEASURE(unpack, __real_l_Tig_unpackBytes(data));
}

#define WRAP_TWO(key, type) \
    extern type __real_l_Tig_##key(obj, obj); \
    type __wrap_l_Tig_##key(obj a, obj b) { MEASURE(key, __real_l_Tig_##key(a, b)); }

WRAP_TWO(Packed_decode, obj)
WRAP_TWO(Packed_bucketAt, obj)
WRAP_TWO(hexWord, uint8_t)

extern obj __real_l_Tig_Packed_cachedAddress(obj, obj);
obj __wrap_l_Tig_Packed_cachedAddress(obj data, obj cache) {
    MEASURE(Packed_addressOf, __real_l_Tig_Packed_cachedAddress(data, cache));
}

// Attribute compiler substitutions to the same phase as the source
// definition. Calls inside one compilation unit need not be wrapped.
extern obj __real_l_Tig_Packed_logAt(obj);
obj __wrap_l_Tig_Packed_logAt(obj data) {
    MEASURE(readLog, __real_l_Tig_Packed_logAt(data));
}

extern obj __real_l_Tig_Packed_logBytes(obj);
obj __wrap_l_Tig_Packed_logBytes(obj rows) {
    MEASURE(encodeLog, __real_l_Tig_Packed_logBytes(rows));
}

extern obj __real_l_Tig_Packed_appendLog(obj, obj, obj);
obj __wrap_l_Tig_Packed_appendLog(obj a, obj stamp, obj row) {
    MEASURE(encodeLog, __real_l_Tig_Packed_appendLog(a, stamp, row));
}

extern uint8_t __real_l_Tig_Packed_hex(obj, obj);
uint8_t __wrap_l_Tig_Packed_hex(obj n, obj s) {
    MEASURE(hexWord, __real_l_Tig_Packed_hex(n, s));
}

extern obj __real_l_Tig_readBucket(obj, obj);
obj __wrap_l_Tig_readBucket(obj data, obj tag) {
    MEASURE(readBucket, __real_l_Tig_readBucket(data, tag));
}

extern obj __real_tig_call(uint32_t, uint32_t, obj, obj);
obj __wrap_tig_call(uint32_t op, uint32_t fd, obj data, obj world) {
    MEASURE(host, __real_tig_call(op, fd, data, world));
}

__attribute__((destructor)) static void report_cpu(void) {
    change(other);
    fprintf(stderr, "cpu_ns %" PRIu64, last);
    for (int i = 0; i < phases; i++)
        fprintf(stderr, " %s=%" PRIu64 "/%" PRIu64, names[i], counts[i], elapsed[i]);
    fputc('\n', stderr);
}
