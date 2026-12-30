# Spread-3 Circuit Codes (`d = 11..18`), `gamma_c(Q_8) >= 43`, `FQ_10` Dominating 64-Cycle Exclusion, and Pure-Kernel Lean 4 Proofs

**Author:** Wayde Lyle, Independent (Isle of Man), ORCID [0009-0002-3379-4540](https://orcid.org/0009-0002-3379-4540)  
**License:** MIT ([LICENSE](LICENSE))  
**Companion Dataset:** Wayde Lyle, *"Exact Connected Domination Number of Q_10 (gamma_c = 128, L = 896), New Upper Bounds for Hypercubes and Folded Cubes, and Verified Domatic Partitions"* (December 30, 2026), [github.com/waydelyle/hypercube-connected-domination-records](https://github.com/waydelyle/hypercube-connected-domination-records), DOI [10.5281/zenodo.25790523](https://doi.org/10.5281/zenodo.25790523).

Full proofs, provenance tables, literature attributions, and theorem statements are in [REPORT.md](REPORT.md).

---

## Summary of New Results

1. **Spread-3 Circuit Codes `K(d, 3)` for `d = 11..18`:** Verified constructive lower bounds of lengths `192, 312, 512, 960, 2048, 4008, 8160, 15824`, each exceeding Byrnes's compiled Table 3 baselines (`160, 288, 494, 812, 1380, 2240, 3910, 5212`), reaching `93.39%` of the sphere-packing ceiling at `d = 17` and `96.58%` at `d = 18` (`+203.6%` over Byrnes's compiled `d = 18` baseline `5212`, which equals Singleton's generic one-dimension extension of the `d = 17` entry `3910`). Includes two non-isomorphic length-192 realizations in `Q_11` (`k11_3_192_sym.json` and `k11_3_192_alg.json`) and a conditional `Q_11` CDS bound of `256` for connected supersets of `k11_3_192_alg.json`.
2. **Affine-Layer Parity Obstruction & Nonlinear Coset Switching:** Proof that affine `[n, n-5, 4]` layers (`n = 11..16`) with perfect unit-edge matchings always induce an even return permutation (forbidding full `2^(n-5)`-orbits), plus a `<= 512/1024` stabilizer cap for the four-support affine family at `n = 15`, bypassed via paired-label nonlinear coset switching extending classical perfect-code component switching.
3. **Strict Lower Bound `gamma_c(Q_8) >= 43`:** Narrows `gamma_c(Q_8)` from `[42, 46]` to `[43, 46]`, implying `L(Q_8) <= 213` and OEIS `A052185(8) >= 43` (with `A052184(8) >= 44` already known from Blass et al. 2001, Corollary 1). Proved end-to-end inside the Lean 4.37.1 kernel (`gamma_c_Q8_lower_43`) via parity-interval reduction and a 578-clause, 229-step pure-RUP LRAT proof, cross-checked by exhaustive C++20 prefix search (`172,854` prefixes, max depth 20, 0 solutions).
4. **Exclusion of Dominating 64-Cycles in `FQ_10`:** Parity-interval reduction paired with a 177,077-step pure-RUP LRAT proof (`canonical_witnesses/anti.lrat`, 3,236,104 hints) ruling out all dominating 64-cycles in `FQ_10` and all ambient-antipodal spread-3 128-cycles in `Q_10` (unrestricted non-cycle size-64 CDSs in `FQ_10` remain open).
5. **Pure `Init`-Only Lean 4.37.1 Library (`lean4_project/`):** Zero Mathlib, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]` across all 48 audited declarations, certifying the finite `K(10..18, 3)` witnesses, exact `K(10, 3) = gamma_c(Q_10) = 128` (using the `C_128` witness from Lyle 2026), the five previously published CDS upper-bound witnesses from Lyle (2026), Singleton's doubling step on the `d = 10, 11` seeds, and end-to-end `gamma_c(Q_8) >= 43`.

*Previously published companion results reused and Lean-certified here:* `C_128` in `Q_10`, `gamma_c(Q_10) = 128` (`L = 896`), and the five CDS upper bounds `Q_8 <= 46`, `Q_9 <= 79`, `Q_11 <= 256`, `FQ_9 <= 40`, `FQ_10 <= 72` were previously published in Lyle (2026, DOI `10.5281/zenodo.25790523`). See Section 1.1 of [REPORT.md](REPORT.md) for the complete provenance table.

---

## Repository Structure

| Path | Contents |
|---|---|
| [REPORT.md](REPORT.md) | Complete mathematical report, provenance table, theorems, axiom audit, and bibliography |
| [canonical_witnesses/](canonical_witnesses/) | 10 circuit-code JSONs (`d = 10..18`), 5 CDS JSONs, 3 CNF/LRAT pairs (`q8_compact`, `q8`, `anti`), `SHA256SUMS` |
| [lean4_project/](lean4_project/) | Pure `Init`-only Lean 4.37.1 formalization (`CircuitCodes/*.lean`), `scripts/gen_lean_witnesses.py`, `lean4_axiom_audit.log` |
| [scripts/verify_witnesses.py](scripts/verify_witnesses.py) | Standalone Python exact verifier for all 15 JSON witnesses plus positive and hostile negative controls |
| [scripts/check_circuits.cpp](scripts/check_circuits.cpp) | Fast C++20 exact all-pairs circuit-code and Gray-4 base verifier (`169,290,904` pairs) |
| [scripts/check_lrat.cpp](scripts/check_lrat.cpp) | Strict C++20 pure-RUP LRAT proof verifier (`q8_compact`, `q8`, `anti`) |
| [scripts/q8_prefix_search.cpp](scripts/q8_prefix_search.cpp) | Exhaustive C++20 depth-first prefix search for tight 42-vertex dominating paths in `Q_8` |
| [scripts/replay_all.sh](scripts/replay_all.sh) | Portable end-to-end replay script |
| [figures/](figures/) | Publication figures (`fig1_spread3_records.png`, `fig2_cds_and_switching.png`) and generator `make_figures.py` |
| [SHA256SUMS.txt](SHA256SUMS.txt) | Sorted SHA-256 checksums for every tracked file in the repository |

---

## Quick Replay

```sh
# Verify checksums, all 15 witnesses, negative controls, all 3 LRAT proofs, and Q_8 prefix search:
./scripts/replay_all.sh

# Also rebuild the Lean 4.37.1 formalization from scratch and run the 48-theorem axiom audit:
./scripts/replay_all.sh --with-lean
```
