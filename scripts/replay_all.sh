#!/usr/bin/env bash
# End-to-end portable replay script for:
#   Spread-3 Circuit Codes (d = 10..18), gamma_c(Q_8) >= 43,
#   and FQ_10 Dominating 64-Cycle Exclusion.
#
# Usage:
#   ./scripts/replay_all.sh              # SHA-256 + Python + C++20 verifiers & LRAT replay
#   ./scripts/replay_all.sh --with-lean  # Also run clean Lean 4.37.1 build + axiom audit
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TMPBIN="$(mktemp -d)"
trap 'rm -rf "$TMPBIN"' EXIT

CXX="${CXX:-c++}"

echo "=== [1/5] SHA-256 Checksum Verification ==="
if command -v shasum >/dev/null 2>&1; then
    (cd "$ROOT/canonical_witnesses" && shasum -a 256 -c SHA256SUMS)
    if [ -f "$ROOT/SHA256SUMS.txt" ]; then
        (cd "$ROOT" && shasum -a 256 -c SHA256SUMS.txt >/dev/null && echo "PASS: SHA256SUMS.txt (all repository files)")
    fi
else
    (cd "$ROOT/canonical_witnesses" && sha256sum -c SHA256SUMS)
    if [ -f "$ROOT/SHA256SUMS.txt" ]; then
        (cd "$ROOT" && sha256sum -c SHA256SUMS.txt >/dev/null && echo "PASS: SHA256SUMS.txt (all repository files)")
    fi
fi

echo ""
echo "=== [2/5] Standalone Python Verifier (Positive/Negative Controls + 15 Witnesses) ==="
python3 "$ROOT/scripts/verify_witnesses.py" --self-test
python3 "$ROOT/scripts/verify_witnesses.py" --all

echo ""
echo "=== [3/5] C++20 Exact All-Pairs Circuit Verifier (169,290,904 pairs) ==="
"$CXX" -std=c++20 -O3 "$ROOT/scripts/check_circuits.cpp" -o "$TMPBIN/check_circuits"
"$TMPBIN/check_circuits" \
    "$ROOT/canonical_witnesses/k10_3_128_exact.json" \
    "$ROOT/canonical_witnesses/k11_3_192_alg.json" \
    "$ROOT/canonical_witnesses/k11_3_192_sym.json" \
    "$ROOT/canonical_witnesses/k12_3_312.json" \
    "$ROOT/canonical_witnesses/k13_3_512.json" \
    "$ROOT/canonical_witnesses/k14_3_960.json" \
    "$ROOT/canonical_witnesses/k15_3_2048.json" \
    "$ROOT/canonical_witnesses/k16_3_4008.json" \
    "$ROOT/canonical_witnesses/k17_3_8160.json" \
    "$ROOT/canonical_witnesses/k18_3_15824.json"

echo ""
echo "=== [4/5] C++20 Strict Pure-RUP LRAT Replay (Q_8 compact, Q_8 full, FQ_10 anti) ==="
"$CXX" -std=c++20 -O3 "$ROOT/scripts/check_lrat.cpp" -o "$TMPBIN/check_lrat"
"$TMPBIN/check_lrat" "$ROOT/canonical_witnesses/q8_compact.cnf" "$ROOT/canonical_witnesses/q8_compact.lrat"
"$TMPBIN/check_lrat" "$ROOT/canonical_witnesses/q8.cnf" "$ROOT/canonical_witnesses/q8.lrat"
"$TMPBIN/check_lrat" "$ROOT/canonical_witnesses/anti.cnf" "$ROOT/canonical_witnesses/anti.lrat"

echo ""
echo "=== [5/5] C++20 Exhaustive Q_8 Tight-Path Prefix Search ==="
"$CXX" -std=c++20 -O3 "$ROOT/scripts/q8_prefix_search.cpp" -o "$TMPBIN/q8_prefix_search"
"$TMPBIN/q8_prefix_search"

if [ "${1:-}" = "--with-lean" ]; then
    echo ""
    echo "=== [EXTRA] Pure Init-Only Lean 4.37.1 Build and Axiom Audit ==="
    export PATH="$HOME/.elan/bin:$PATH"
    (cd "$ROOT/lean4_project" && lake build && lake env lean CircuitCodes/AxiomCheck.lean)
fi

echo ""
echo "ALL VERIFICATION CHECKS PASSED."
