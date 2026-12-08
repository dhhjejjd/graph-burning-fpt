#!/usr/bin/env python3
"""Optional untrusted solver adapter for the Lean CLI's sparse JSON.

Usage: python3 compact_z3_demo.py MATRICES.json MODEL.json
Only positive models are emitted. Always check them with CompactCli.lean.
Requires system libz3; it is not part of the trusted proof or the core replay.
"""
import ctypes as C
import ctypes.util
import json
import sys
from pathlib import Path


def numeral(n):
    if type(n) is not int:
        raise ValueError("integer expected")
    return str(n) if n >= 0 else f"(- {-n})"


def program(matrix):
    width = matrix["width"]
    if type(width) is not int or width < 0:
        raise ValueError("invalid width")
    out = [f"(declare-const z{i} Int)" for i in range(width)]
    for row in matrix["rows"]:
        terms = []
        for i, a in row["terms"]:
            if type(i) is not int or not 0 <= i < width:
                raise ValueError("bad column")
            terms.append(f"(* {numeral(a)} z{i})")
        lhs = "(+ 0 " + " ".join(terms) + ")" if terms else "0"
        out.append(f"(assert (<= {lhs} {numeral(row['rhs'])}))")
    return "\n".join(out).encode()


def solve(matrices):
    name = ctypes.util.find_library("z3")
    if not name:
        raise RuntimeError("system libz3 is unavailable")
    z3 = C.CDLL(name)
    p, i, s, b = C.c_void_p, C.c_int, C.c_char_p, C.c_bool

    def api(name, result, *args):
        fn = getattr(z3, "Z3_" + name)
        fn.restype, fn.argtypes = result, args
        return fn

    mk_config = api("mk_config", p)
    del_config = api("del_config", None, p)
    mk_context = api("mk_context", p, p)
    del_context = api("del_context", None, p)
    mk_solver = api("mk_solver", p, p)
    ref = api("solver_inc_ref", None, p, p)
    unref = api("solver_dec_ref", None, p, p)
    load = api("solver_from_string", None, p, p, s)
    sat = api("solver_check", i, p, p)
    get_model = api("solver_get_model", p, p, p)
    mk_sort = api("mk_int_sort", p, p)
    mk_sym = api("mk_string_symbol", p, p, s)
    mk_const = api("mk_const", p, p, p, p)
    eval_ = api("model_eval", b, p, p, p, b, C.POINTER(p))
    to_int = api("get_numeral_string", s, p, p)
    for j, mat in enumerate(matrices):
        code = program(mat)
        cfg = mk_config()
        ctx = mk_context(cfg)
        del_config(cfg)
        solver = mk_solver(ctx)
        ref(ctx, solver)
        try:
            load(ctx, solver, code)
            if sat(ctx, solver) != 1:
                continue
            model = get_model(ctx, solver)
            sort = mk_sort(ctx)
            vals = []
            for k in range(mat["width"]):
                term = mk_const(ctx, mk_sym(ctx, f"z{k}".encode()), sort)
                result = p()
                if not eval_(ctx, model, term, True, C.byref(result)):
                    raise RuntimeError(f"cannot read column {k}")
                vals.append(int(to_int(ctx, result)))
            return {"branch": j, "values": vals}
        finally:
            unref(ctx, solver)
            del_context(ctx)
    return None


def main():
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    data = json.loads(Path(sys.argv[1]).read_text())
    model = solve(data)
    if model is None:
        raise SystemExit("No positive model returned; this is not an infeasibility certificate.")
    Path(sys.argv[2]).write_text(json.dumps(model, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
