// Adapt borrowed Lean bytes to the Rust syscall shim. No pointer escapes the call.
#include <lean/lean.h>
#include <string.h>

extern void *tig_linux(uint32_t, uint32_t, const uint8_t *, size_t);

static lean_object *pair(lean_object *a, lean_object *b) {
    lean_object *p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, a);
    lean_ctor_set(p, 1, b);
    return p;
}

void *tig_reply(uint32_t error, uint32_t value, const uint8_t *bytes, size_t n) {
    lean_object *out = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(out), bytes, n);
    return lean_io_result_mk_ok(pair(lean_box_uint32(error), pair(lean_box_uint32(value), out)));
}

lean_obj_res tig_call(uint32_t op, uint32_t fd, b_lean_obj_arg data, lean_obj_arg world) {
    (void)world;
    return tig_linux(op, fd, lean_sarray_cptr(data), lean_sarray_size(data));
}

// This synchronous CLI never requests libuv I/O. Starting the optional
// event loop would create a thread and write to a pipe before our first
// request, making the syscall trace diverge from the CLI contract.
// Only the statically linked Lean runtime in this binary uses this symbol.
void __wrap_initialize_libuv(void) {}
