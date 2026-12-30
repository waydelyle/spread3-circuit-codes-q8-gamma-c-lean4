#!/usr/bin/env python3
"""
Standalone exact verifier for spread-3 circuit codes K(d, s) in Q_d and
connected dominating sets (CDS) / max-leaf spanning trees in Q_n and FQ_n.

Pure Python standard library only. Uses relative paths to ../canonical_witnesses/
by default so the repository is 100% self-contained.
"""

import argparse
import collections
import json
import sys
from pathlib import Path

DEFAULT_WITNESS_DIR = Path(__file__).resolve().parent.parent / "canonical_witnesses"


def hamming(u: int, v: int, bits: int) -> int:
    """Explicit bit-by-bit Hamming distance on bitstrings of length `bits`."""
    dist = 0
    for b in range(bits):
        if ((u >> b) & 1) != ((v >> b) & 1):
            dist += 1
    return dist


def extract_cycle_from_cds(n: int, vertices: list[int]) -> list[int]:
    """Order a 2-regular induced cycle vertex set in Q_n into cyclic traversal order."""
    vset = set(vertices)
    adj = {}
    for v in vertices:
        nbrs = [v ^ (1 << b) for b in range(n) if (v ^ (1 << b)) in vset]
        if len(nbrs) != 2:
            raise ValueError(f"Vertex {v} has induced degree {len(nbrs)} != 2")
        adj[v] = sorted(nbrs)
    cyc = [vertices[0], adj[vertices[0]][0]]
    while len(cyc) < len(vertices):
        cur, prev = cyc[-1], cyc[-2]
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        cyc.append(nxt)
    if cyc[0] not in adj[cyc[-1]]:
        raise ValueError("Cycle does not close")
    if len(set(cyc)) != len(vertices):
        raise ValueError("Cycle is disconnected (multiple components)")
    return cyc


def vertices_from_transitions(d: int, start: int, transitions: list[int]) -> list[int]:
    """Build cycle vertex list from start vertex and coordinate transition list."""
    if not isinstance(start, int) or not (0 <= start < (1 << d)):
        raise ValueError(f"Invalid start vertex {start}")
    verts = []
    cur = start
    for step, t in enumerate(transitions):
        if not isinstance(t, int) or not (0 <= t < d):
            raise ValueError(f"Invalid transition coordinate {t} at step {step}")
        verts.append(cur)
        cur = cur ^ (1 << t)
    if cur != start:
        raise ValueError(f"Transition sequence does not close: end={cur} != start={start}")
    return verts


def verify_circuit_code(d: int, s: int, vertices: list[int]) -> tuple[bool, str]:
    """
    Exact verification of a (d, s) circuit code of length L = len(vertices):
      - d >= 1, s >= 1, L >= 2*s, L even
      - All vertices are distinct integers in [0, 2^d)
      - Every cyclic step has exact Hamming distance 1
      - For every pair (i, j) with 0 <= i < j < L:
            d_H(c_i, c_j) >= min(d_C(i, j), s)
        where d_C(i, j) = min(j - i, L - (j - i)).
    """
    if not isinstance(d, int) or d < 1:
        return False, f"Invalid dimension d={d}"
    if not isinstance(s, int) or s < 1:
        return False, f"Invalid spread s={s}"
    L = len(vertices)
    if L < 2 * s:
        return False, f"Length L={L} < 2*s={2*s}"
    if L % 2 != 0:
        return False, f"Length L={L} is odd (hypercube is bipartite)"

    limit = 1 << d
    seen = set()
    for idx, v in enumerate(vertices):
        if not isinstance(v, int) or isinstance(v, bool) or not (0 <= v < limit):
            return False, f"Vertex out of range at index {idx}: {v}"
        if v in seen:
            return False, f"Duplicate vertex {v} at index {idx}"
        seen.add(v)

    for i in range(L):
        u = vertices[i]
        w = vertices[(i + 1) % L]
        dh = hamming(u, w, d)
        if dh != 1:
            return False, f"Step {i} -> {(i+1)%L} has Hamming distance {dh} != 1"

    for i in range(L):
        vi = vertices[i]
        for j in range(i + 1, L):
            dc = j - i
            if L - dc < dc:
                dc = L - dc
            req = dc if dc < s else s
            diff = vi ^ vertices[j]
            dh = diff.bit_count() if hasattr(int, "bit_count") else bin(diff).count("1")
            if dh < req:
                dh_exact = hamming(vi, vertices[j], d)
                return (
                    False,
                    f"Spread violation at pair ({i},{j}): d_C={dc}, d_H={dh_exact} < required {req}",
                )

    for i in range(L):
        for step in range(1, min(s + 1, L)):
            j = (i + step) % L
            dc = min(step, L - step)
            req = min(dc, s)
            dh = hamming(vertices[i], vertices[j], d)
            if dh < req:
                return False, f"Bit-by-bit local spread violation at ({i},{j}): d_H={dh} < {req}"

    return True, f"PASS: ({d}, {s}) circuit code of length L={L} verified exact"


def graph_neighbors(graph_type: str, n: int, v: int) -> list[int]:
    """Return exact neighbor list of vertex v in Q_n or FQ_n."""
    if graph_type == "Q":
        return [v ^ (1 << b) for b in range(n)]
    if graph_type == "FQ":
        m = n - 1
        mask = (1 << m) - 1
        return [v ^ (1 << b) for b in range(m)] + [v ^ mask]
    raise ValueError(f"Unknown graph_type: {graph_type}")


def verify_cds(graph_type: str, n: int, vertices: list[int]) -> tuple[bool, str]:
    """
    Exact verification of a connected dominating set S in Q_n (N=2^n) or FQ_n (N=2^(n-1)):
      - S non-empty, all vertices distinct ints in [0, N)
      - Domination: every u in [0, N) is in S or adjacent to some v in S
      - Connectivity: induced subgraph G[S] is connected (BFS)
      - Explicit spanning tree of G with N - |S| leaves built and verified.
    """
    if graph_type == "Q":
        if n < 1:
            return False, f"Invalid Q_n dimension n={n}"
        N = 1 << n
    elif graph_type == "FQ":
        if n < 2:
            return False, f"Invalid FQ_n dimension n={n}"
        N = 1 << (n - 1)
    else:
        return False, f"Invalid graph_type={graph_type}"

    if not vertices:
        return False, "Empty vertex set"

    seen = set()
    for idx, v in enumerate(vertices):
        if not isinstance(v, int) or isinstance(v, bool) or not (0 <= v < N):
            return False, f"Vertex out of range at index {idx}: {v} (N={N})"
        if v in seen:
            return False, f"Duplicate vertex {v} at index {idx}"
        seen.add(v)

    start = vertices[0]
    visited = {start}
    q = collections.deque([start])
    tree_edges = []
    while q:
        u = q.popleft()
        for w in graph_neighbors(graph_type, n, u):
            if w in seen and w not in visited:
                visited.add(w)
                q.append(w)
                tree_edges.append((min(u, w), max(u, w)))

    if len(visited) != len(seen):
        return False, f"Disconnected induced subgraph: BFS reached {len(visited)}/{len(seen)} vertices"

    uncovered = []
    for u in range(N):
        if u in seen:
            continue
        dom = None
        for w in graph_neighbors(graph_type, n, u):
            if w in seen:
                dom = w
                break
        if dom is None:
            uncovered.append(u)
        else:
            tree_edges.append((min(u, dom), max(u, dom)))

    if uncovered:
        return False, f"Not dominating: {len(uncovered)} uncovered vertices (first: {uncovered[0]})"

    if len(tree_edges) != N - 1 or len(set(tree_edges)) != N - 1:
        return False, f"Spanning tree edge count mismatch: {len(tree_edges)} != {N - 1}"

    t_adj = collections.defaultdict(list)
    for u, w in tree_edges:
        if w not in graph_neighbors(graph_type, n, u):
            return False, f"Invalid graph edge ({u}, {w}) in spanning tree"
        t_adj[u].append(w)
        t_adj[w].append(u)

    t_vis = {0}
    tq = collections.deque([0])
    while tq:
        u = tq.popleft()
        for w in t_adj[u]:
            if w not in t_vis:
                t_vis.add(w)
                tq.append(w)
    if len(t_vis) != N:
        return False, f"Spanning tree disconnected: reached {len(t_vis)}/{N}"

    leaves = sum(1 for u in range(N) if len(t_adj[u]) == 1)
    expected_min_leaves = N - len(seen)
    if leaves < expected_min_leaves:
        return False, f"Leaf count {leaves} < N - |S| = {expected_min_leaves}"

    return (
        True,
        f"PASS: {graph_type}_{n} valid CDS of size {len(seen)} (N={N}, deg={n}, leaves={leaves})",
    )


def verify_file(path: Path, mode: str) -> tuple[bool, str]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if mode == "circuit":
        d = data["d"]
        s = data["s"]
        if "vertices" in data:
            verts = data["vertices"]
            if "transitions" in data:
                rebuilt = vertices_from_transitions(d, data.get("start", verts[0]), data["transitions"])
                if rebuilt != verts:
                    return False, "Stored vertices do not match transition sequence"
        elif "transitions" in data:
            verts = vertices_from_transitions(d, data.get("start", 0), data["transitions"])
        else:
            return False, "Circuit JSON must contain 'vertices' or 'transitions'"
        return verify_circuit_code(d, s, verts)
    elif mode == "cds":
        return verify_cds(data["graph_type"], data["n"], data["vertices"])
    else:
        return False, f"Unknown mode {mode}"


def run_all_canonical(witness_dir: Path) -> bool:
    circuit_files = [
        "k10_3_128_exact.json",
        "k11_3_192_alg.json",
        "k11_3_192_sym.json",
        "k12_3_312.json",
        "k13_3_512.json",
        "k14_3_960.json",
        "k15_3_2048.json",
        "k16_3_4008.json",
        "k17_3_8160.json",
        "k18_3_15824.json",
    ]
    cds_files = [
        "cds_q8_46.json",
        "cds_q9_79.json",
        "cds_q10_128.json",
        "cds_fq9_40.json",
        "cds_fq10_72.json",
    ]
    all_ok = True
    print("=== CANONICAL CIRCUIT CODES (10) ===")
    for fname in circuit_files:
        ok, msg = verify_file(witness_dir / fname, "circuit")
        print(f"[{'OK' if ok else 'FAIL'}] {fname}: {msg}")
        if not ok:
            all_ok = False
    print("\n=== CANONICAL CONNECTED DOMINATING SETS (5) ===")
    for fname in cds_files:
        ok, msg = verify_file(witness_dir / fname, "cds")
        print(f"[{'OK' if ok else 'FAIL'}] {fname}: {msg}")
        if not ok:
            all_ok = False
    print(f"\nALL CANONICAL SUMMARY: {'ALL 15 PASSED' if all_ok else 'FAILED'}")
    return all_ok


def run_self_test(witness_dir: Path) -> bool:
    all_ok = True

    def expect(label: str, cond: bool, expected: bool, msg: str):
        nonlocal all_ok
        status = "OK" if cond == expected else "FAIL"
        if cond != expected:
            all_ok = False
        print(f"[{status}] {label}: expected={expected}, got={cond} | {msg}")

    print("=== POSITIVE CONTROLS ===")
    c4_2 = vertices_from_transitions(4, 0, [0, 1, 2, 3, 0, 1, 2, 3])
    ok, msg = verify_circuit_code(4, 2, c4_2)
    expect("POS K(4,2)=8", ok, True, msg)

    t6 = [x - 1 for x in [1, 5, 2, 6, 3, 5, 4, 6, 1, 5, 2, 6, 3, 5, 4, 6]]
    c6_3 = vertices_from_transitions(6, 0, t6)
    ok, msg = verify_circuit_code(6, 3, c6_3)
    expect("POS K(6,3)=16", ok, True, msg)

    t7 = [x - 1 for x in [5, 2, 6, 1, 7, 2, 5, 3, 6, 2, 7, 4, 5, 2, 6, 1, 7, 2, 5, 3, 6, 2, 7, 4]]
    c7_3 = vertices_from_transitions(7, 0, t7)
    ok, msg = verify_circuit_code(7, 3, c7_3)
    expect("POS K(7,3)=24", ok, True, msg)

    q10_data = json.loads((witness_dir / "cds_q10_128.json").read_text(encoding="utf-8"))
    ok, msg = verify_cds("Q", 10, q10_data["vertices"])
    expect("POS Q_10 CDS=128", ok, True, msg)
    c10_3 = extract_cycle_from_cds(10, q10_data["vertices"])
    ok, msg = verify_circuit_code(10, 3, c10_3)
    expect("POS K(10,3)=128", ok, True, msg)

    for fname, label in [
        ("cds_q8_46.json", "POS Q_8 CDS=46"),
        ("cds_q9_79.json", "POS Q_9 CDS=79"),
        ("cds_fq9_40.json", "POS FQ_9 CDS=40"),
        ("cds_fq10_72.json", "POS FQ_10 CDS=72"),
    ]:
        ok, msg = verify_file(witness_dir / fname, "cds")
        expect(label, ok, True, msg)

    print("\n=== HOSTILE NEGATIVE CONTROLS (ALL MUST BE REJECTED) ===")
    ok, msg = verify_circuit_code(10, 4, c10_3)
    expect("NEG C_128 fails spread-4", ok, False, msg)

    chord_cycle = [0, 1, 3, 2, 6, 7, 5, 4]
    ok, msg = verify_circuit_code(4, 2, chord_cycle)
    expect("NEG chord violation in Q_4", ok, False, msg)

    c5_spread2_only = [0, 1, 3, 7, 6, 14, 12, 13, 29, 31, 27, 26, 24, 16]
    ok2, msg2 = verify_circuit_code(5, 2, c5_spread2_only)
    expect("POS Q_5 14-coil is valid spread-2", ok2, True, msg2)
    ok3, msg3 = verify_circuit_code(5, 3, c5_spread2_only)
    expect("NEG Q_5 14-coil fails spread-3", ok3, False, msg3)

    dup_cycle = c4_2[:7] + [c4_2[0]]
    ok, msg = verify_circuit_code(4, 2, dup_cycle)
    expect("NEG duplicate vertex in cycle", ok, False, msg)

    bad_step = list(c4_2)
    bad_step[3] = bad_step[3] ^ 3
    ok, msg = verify_circuit_code(4, 2, bad_step)
    expect("NEG non-unit step in cycle", ok, False, msg)

    unclosed = c6_3[:-2]
    ok, msg = verify_circuit_code(6, 3, unclosed)
    expect("NEG unclosed cycle", ok, False, msg)

    ok, msg = verify_cds("Q", 10, q10_data["vertices"][1:])
    expect("NEG Q_10 CDS minus 1 vertex", ok, False, msg)

    fq9_data = json.loads((witness_dir / "cds_fq9_40.json").read_text(encoding="utf-8"))
    ok, msg = verify_cds("FQ", 9, fq9_data["vertices"][1:])
    expect("NEG FQ_9 CDS minus 1 vertex", ok, False, msg)

    ok, msg = verify_cds("Q", 3, [0, 7])
    expect("NEG disconnected dominating set in Q_3", ok, False, msg)

    ok, msg = verify_cds("Q", 4, [0, 8, 7, 15])
    expect("NEG disconnected dominating set in Q_4", ok, False, msg)

    ok, msg = verify_cds("FQ", 9, fq9_data["vertices"] + [fq9_data["vertices"][0]])
    expect("NEG duplicate vertex in FQ_9 CDS", ok, False, msg)

    print(f"\nSELF-TEST SUMMARY: {'ALL PASSED' if all_ok else 'FAILED'}")
    return all_ok


def main():
    ap = argparse.ArgumentParser(description="Standalone exact verifier for circuit codes and CDS.")
    ap.add_argument("--witness-dir", type=Path, default=DEFAULT_WITNESS_DIR, help="Path to canonical_witnesses/.")
    ap.add_argument("--all", action="store_true", help="Verify all 15 canonical JSON witnesses.")
    ap.add_argument("--self-test", action="store_true", help="Run built-in positive and negative controls.")
    ap.add_argument("--circuit", type=Path, help="Verify a circuit-code JSON file.")
    ap.add_argument("--cds", type=Path, help="Verify a CDS JSON file.")
    args = ap.parse_args()

    if args.self_test:
        sys.exit(0 if run_self_test(args.witness_dir) else 1)
    if args.all:
        sys.exit(0 if run_all_canonical(args.witness_dir) else 1)
    if args.circuit:
        ok, msg = verify_file(args.circuit, "circuit")
        print(msg)
        sys.exit(0 if ok else 1)
    if args.cds:
        ok, msg = verify_file(args.cds, "cds")
        print(msg)
        sys.exit(0 if ok else 1)
    ap.print_help()
    sys.exit(2)


if __name__ == "__main__":
    main()
