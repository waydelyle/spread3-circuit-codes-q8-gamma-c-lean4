-- CircuitCodes/Algebraic.lean
-- Pure Init-only formalization of the 2-Bit Gray-Code Interleaving Theorem,
-- Singleton's (1966) Spread-3 Doubling step applied to the d = 10 and d = 11 seeds,
-- and the O(M * d) open-ball bitmask soundness theorem for IsGray4Base
-- certifying K(14, 3) >= 960 through K(18, 3) >= 15824 in pure-kernel rfl.

import CircuitCodes.Defs
import CircuitCodes.Bounds
import CircuitCodes.WitnessData
import CircuitCodes.Certificates

namespace CircuitCodes

/-! ### 2-Bit Gray Code and Coordinate-Splitting Hamming Distance -/

/-- 2-bit Gray code periodic mod 4: 00 -> 01 -> 11 -> 10. -/
def gray2 (k : Nat) : Nat :=
  match k % 4 with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 2

theorem gray2_lt_four (k : Nat) : gray2 k < 4 := by
  unfold gray2
  split <;> omega

theorem gray2_mod4 (k : Nat) : gray2 (k % 4) = gray2 k := by
  unfold gray2; simp

theorem gray2_mod_of_dvd4 {k M : Nat} (h4 : M % 4 = 0) : gray2 (k % M) = gray2 k := by
  unfold gray2
  have h : (k % M) % 4 = k % 4 := by
    have hdvd : 4 ∣ M := Nat.dvd_of_mod_eq_zero h4
    exact Nat.mod_mod_of_dvd k hdvd
  rw [h]

theorem gray2_step_dist (k : Nat) : hammingDist 2 (gray2 k) (gray2 (k + 1)) = 1 := by
  have hmod : (k + 1) % 4 = (k % 4 + 1) % 4 := by simp [Nat.add_mod]
  unfold gray2
  rw [hmod]
  have h : k % 4 < 4 := Nat.mod_lt k (by omega)
  match k % 4, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem gray2_dist_mod4 (a b : Nat) :
    ((a % 4 = b % 4) -> hammingDist 2 (gray2 a) (gray2 b) = 0) ∧
    (((a + 1) % 4 = b % 4 ∨ (b + 1) % 4 = a % 4) -> hammingDist 2 (gray2 a) (gray2 b) = 1) ∧
    (((a + 2) % 4 = b % 4) -> hammingDist 2 (gray2 a) (gray2 b) = 2) := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by omega)
  have hb : b % 4 < 4 := Nat.mod_lt b (by omega)
  have ha1 : (a + 1) % 4 = (a % 4 + 1) % 4 := by simp [Nat.add_mod]
  have hb1 : (b + 1) % 4 = (b % 4 + 1) % 4 := by simp [Nat.add_mod]
  have ha2 : (a + 2) % 4 = (a % 4 + 2) % 4 := by simp [Nat.add_mod]
  unfold gray2
  rw [ha1, hb1, ha2]
  match a % 4, ha, b % 4, hb with
  | 0, _, 0, _ => decide
  | 0, _, 1, _ => decide
  | 0, _, 2, _ => decide
  | 0, _, 3, _ => decide
  | 1, _, 0, _ => decide
  | 1, _, 1, _ => decide
  | 1, _, 2, _ => decide
  | 1, _, 3, _ => decide
  | 2, _, 0, _ => decide
  | 2, _, 1, _ => decide
  | 2, _, 2, _ => decide
  | 2, _, 3, _ => decide
  | 3, _, 0, _ => decide
  | 3, _, 1, _ => decide
  | 3, _, 2, _ => decide
  | 3, _, 3, _ => decide

/-- Combine 2 high bits `g < 4` with `d` low bits `y < 2^d`. -/
def gray2Vertex (d g y : Nat) : Nat := (g <<< d) ||| y

theorem testBit_gray2Vertex_lt {d g y i : Nat} (hi : i < d) :
    (gray2Vertex d g y).testBit i = y.testBit i := by
  unfold gray2Vertex
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hnot : ¬ (d ≤ i) := by omega
  simp [hnot]

theorem testBit_gray2Vertex_ge {d g y r : Nat} (hy : y < 2 ^ d) :
    (gray2Vertex d g y).testBit (d + r) = g.testBit r := by
  unfold gray2Vertex
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hy_bit : y.testBit (d + r) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
  have hge : d ≤ d + r := by omega
  have hsub : d + r - d = r := by omega
  simp [hge, hsub, hy_bit]

theorem gray2Vertex_lt {d g y : Nat} (hg : g < 4) (hy : y < 2 ^ d) :
    gray2Vertex d g y < 2 ^ (d + 2) := by
  -- Use `Nat.lt_pow_two_of_testBit`? Simpler: `(g <<< d) ||| y = g * 2^d + y` or `lor_lt_two_pow`!
  have hsh : g <<< d < 2 ^ (d + 2) := by
    rw [Nat.shiftLeft_eq]
    have hp : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [Nat.pow_add]; omega
    rw [hp]
    exact Nat.mul_lt_mul_of_pos_right hg (Nat.two_pow_pos d)
  have hy2 : y < 2 ^ (d + 2) :=
    Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.or_lt_two_pow hsh hy2

theorem popcount_eq_of_testBit_eq {d x y : Nat} (h : ∀ i, i < d -> x.testBit i = y.testBit i) :
    popcount d x = popcount d y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [popcount, h d (by omega), ih (fun i hi => h i (by omega))]

theorem hammingDist_gray2Vertex {d g1 g2 y1 y2 : Nat} (hy1 : y1 < 2 ^ d) (hy2 : y2 < 2 ^ d) :
    hammingDist (d + 2) (gray2Vertex d g1 y1) (gray2Vertex d g2 y2) =
    hammingDist 2 g1 g2 + hammingDist d y1 y2 := by
  unfold hammingDist
  simp only [popcount, Nat.testBit_xor]
  have hb1 : (gray2Vertex d g1 y1).testBit (d + 1) = g1.testBit 1 := testBit_gray2Vertex_ge hy1
  have hb2 : (gray2Vertex d g2 y2).testBit (d + 1) = g2.testBit 1 := testBit_gray2Vertex_ge hy2
  have ha1 : (gray2Vertex d g1 y1).testBit d = g1.testBit 0 := by
    simpa using testBit_gray2Vertex_ge (r := 0) hy1
  have ha2 : (gray2Vertex d g2 y2).testBit d = g2.testBit 0 := by
    simpa using testBit_gray2Vertex_ge (r := 0) hy2
  have hlow : popcount d (gray2Vertex d g1 y1 ^^^ gray2Vertex d g2 y2) = popcount d (y1 ^^^ y2) := by
    apply popcount_eq_of_testBit_eq
    intro i hi
    simp only [Nat.testBit_xor, testBit_gray2Vertex_lt hi]
  rw [hb1, hb2, ha1, ha2, hlow]
  omega

/-! ### 4-Color Distance-4 Base Cycles and the 2-Bit Gray Interleaving Theorem -/

/-- A 4-color distance-4 base cycle `Y` in `Q_d`:
    - length `M >= 8` divisible by `4`,
    - all vertices in `[0, 2^d)` and pairwise distinct,
    - consecutive cyclic vertices are adjacent in `Q_d`,
    - vertices in the same mod-4 residue class have Hamming distance `>= 4`. -/
structure IsGray4Base (d : Nat) (Y : List Nat) : Prop where
  len_ge : 8 ≤ Y.length
  len_mod4 : Y.length % 4 = 0
  in_bounds : ∀ i (hi : i < Y.length), Y[i] < 2 ^ d
  nodup : ∀ i j (hi : i < Y.length) (hj : j < Y.length), i ≠ j -> Y[i] ≠ Y[j]
  step_adj : ∀ i (hi : i < Y.length),
    adjQ d Y[i] (Y[(i + 1) % Y.length]'(Nat.mod_lt _ (by omega)))
  mod4_dist : ∀ i j (hi : i < Y.length) (hj : j < Y.length),
    i ≠ j -> i % 4 = j % 4 -> 4 ≤ hammingDist d Y[i] Y[j]

/-- The 2-bit Gray-interleaved cycle in `Q_{d+2}` of length `2 * Y.length`. -/
def gray2Interleave (d : Nat) (Y : List Nat) : List Nat :=
  (List.range (2 * Y.length)).map (fun idx =>
    gray2Vertex d (gray2 (idx / 2 + idx % 2)) (Y.getD (idx / 2) 0))

theorem gray2Interleave_length (d : Nat) (Y : List Nat) :
    (gray2Interleave d Y).length = 2 * Y.length := by
  simp [gray2Interleave]

theorem gray2Interleave_getElem {d : Nat} {Y : List Nat} {idx : Nat}
    (hidx : idx < (gray2Interleave d Y).length) :
    (gray2Interleave d Y)[idx]'hidx =
      gray2Vertex d (gray2 (idx / 2 + idx % 2)) (Y[idx / 2]'(by
        have hlen := gray2Interleave_length d Y; omega)) := by
  have hlen : idx < 2 * Y.length := by simpa [gray2Interleave] using hidx
  have hlt : idx / 2 < Y.length := by omega
  simp [gray2Interleave, List.getD_eq_getElem?_getD, hlt]

/-- Main Algebraic Theorem: 2-Bit Gray Interleaving of ANY 4-color distance-4 base cycle `Y`
    in `Q_d` produces a valid spread-3 circuit code of length `2 * Y.length` in `Q_{d+2}`! -/
theorem gray2Interleave_isCircuitCode {d : Nat} {Y : List Nat} (hY : IsGray4Base d Y) :
    IsCircuitCode (d + 2) 3 (gray2Interleave d Y) := by
  let M := Y.length
  have hM8 : 8 ≤ M := hY.len_ge
  have hM4 : M % 4 = 0 := hY.len_mod4
  have hMpos : 0 < M := by omega
  have hlenC : (gray2Interleave d Y).length = 2 * M := gray2Interleave_length d Y

  -- Parity along Y: popcount d Y[k] % 2 = (popcount d Y[0] + k) % 2
  have hY_par : ∀ k (hk : k < M),
      popcount d (Y[k]'hk) % 2 = (popcount d (Y[0]'hMpos) + k) % 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < M := by omega
      have hadj := hY.step_adj k hk_lt
      unfold adjQ at hadj
      have hmod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk
      have hadj' : hammingDist d (Y[k]'hk_lt) (Y[k + 1]'hk) = 1 := by
        simpa [M, hmod] using hadj
      have hp := hammingDist_parity d (Y[k]'hk_lt) (Y[k + 1]'hk)
      rw [hadj'] at hp
      have ih' := ih hk_lt
      omega

  -- Helper: Hamming distance parity of Y[i], Y[j] equals (i + j) % 2
  have hY_dh_par : ∀ i j (hi : i < M) (hj : j < M),
      hammingDist d (Y[i]'hi) (Y[j]'hj) % 2 = (i + j) % 2 := by
    intro i j hi hj
    have hp := hammingDist_parity d (Y[i]'hi) (Y[j]'hj)
    have hpi := hY_par i hi
    have hpj := hY_par j hj
    omega

  -- Helper: for odd (j - i) with cyclicDist M i j >= 2, hammingDist d Y[i] Y[j] >= 3!
  have hY_odd_dist3 : ∀ i j (hi : i < M) (hj : j < M),
      i % 2 ≠ j % 2 ->
      j ≠ (i + 1) % M ->
      i ≠ (j + 1) % M ->
      3 ≤ hammingDist d (Y[i]'hi) (Y[j]'hj) := by
    intro i j hi hj hpar hne1 hne2
    have hodd : hammingDist d (Y[i]'hi) (Y[j]'hj) % 2 = 1 := by
      rw [hY_dh_par i j hi hj]; omega
    -- Show hammingDist != 1 (otherwise triangle inequality with Y[(i+1)%M] or Y[(i+M-1)%M] gives <= 2 < 4!)
    have hne_one : hammingDist d (Y[i]'hi) (Y[j]'hj) ≠ 1 := by
      intro h1
      by_cases hmod_next : (i + 1) % 4 = j % 4
      · -- Compare Y[(i+1)%M] and Y[j]: same mod 4 and distinct!
        have hlt1 : (i + 1) % M < M := Nat.mod_lt _ hMpos
        have hne_idx : (i + 1) % M ≠ j := fun heq => hne1 heq.symm
        have hsame4 : ((i + 1) % M) % 4 = j % 4 := by
          rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hM4)]; exact hmod_next
        have h4 := hY.mod4_dist ((i + 1) % M) j hlt1 hj hne_idx hsame4
        have hstep := hY.step_adj i hi
        have htri := hammingDist_triangle d (Y[(i + 1) % M]'hlt1) (Y[i]'hi) (Y[j]'hj)
        have hs1 : hammingDist d (Y[(i + 1) % M]'hlt1) (Y[i]'hi) = 1 := adjQ_symm hstep
        omega
      · -- Then (j + 1) % 4 = i % 4! Compare Y[(j+1)%M] and Y[i]!
        have hmod_prev : (j + 1) % 4 = i % 4 := by omega
        have hlt1 : (j + 1) % M < M := Nat.mod_lt _ hMpos
        have hne_idx : (j + 1) % M ≠ i := fun heq => hne2 heq.symm
        have hsame4 : ((j + 1) % M) % 4 = i % 4 := by
          rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hM4)]; exact hmod_prev
        have h4 := hY.mod4_dist ((j + 1) % M) i hlt1 hi hne_idx hsame4
        have hstep := hY.step_adj j hj
        have htri := hammingDist_triangle d (Y[(j + 1) % M]'hlt1) (Y[j]'hj) (Y[i]'hi)
        have hs1 : hammingDist d (Y[(j + 1) % M]'hlt1) (Y[j]'hj) = 1 := adjQ_symm hstep
        have hcomm : hammingDist d (Y[j]'hj) (Y[i]'hi) = 1 := by rw [hammingDist_comm]; exact h1
        omega
    omega

  -- Helper: for even (j - i) with i != j, hammingDist d Y[i] Y[j] >= 2!
  have hY_even_dist2 : ∀ i j (hi : i < M) (hj : j < M),
      i ≠ j -> i % 2 = j % 2 -> 2 ≤ hammingDist d (Y[i]'hi) (Y[j]'hj) := by
    intro i j hi hj hne hpar
    have hev : hammingDist d (Y[i]'hi) (Y[j]'hj) % 2 = 0 := by
      rw [hY_dh_par i j hi hj]; omega
    have hnz : hammingDist d (Y[i]'hi) (Y[j]'hj) ≠ 0 := by
      intro h0
      exact hY.nodup i j hi hj hne ((hammingDist_eq_zero_iff (hY.in_bounds i hi) (hY.in_bounds j hj)).mp h0)
    omega

  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · -- in_bounds
    intro idx hidx
    rw [gray2Interleave_getElem hidx]
    exact gray2Vertex_lt (gray2_lt_four _) (hY.in_bounds (idx / 2) (by omega))
  · -- nodup
    intro idx1 idx2 h1 h2 hne heq
    rw [gray2Interleave_getElem h1, gray2Interleave_getElem h2] at heq
    have hdh0 : hammingDist (d + 2)
        (gray2Vertex d (gray2 (idx1 / 2 + idx1 % 2)) (Y[idx1 / 2]'(by omega)))
        (gray2Vertex d (gray2 (idx2 / 2 + idx2 % 2)) (Y[idx2 / 2]'(by omega))) = 0 := by
      rw [heq, hammingDist_self]
    rw [hammingDist_gray2Vertex (hY.in_bounds _ (by omega)) (hY.in_bounds _ (by omega))] at hdh0
    by_cases hdiv : idx1 / 2 = idx2 / 2
    · have hmod_ne : idx1 % 2 ≠ idx2 % 2 := by omega
      have hstep : hammingDist 2 (gray2 (idx1 / 2 + idx1 % 2)) (gray2 (idx2 / 2 + idx2 % 2)) = 1 := by
        rw [hdiv]
        by_cases hp1 : idx1 % 2 = 0
        · have hp2 : idx2 % 2 = 1 := by omega
          rw [hp1, hp2, Nat.add_zero]; exact gray2_step_dist (idx2 / 2)
        · have hp1' : idx1 % 2 = 1 := by omega
          have hp2 : idx2 % 2 = 0 := by omega
          rw [hp1', hp2, Nat.add_zero, hammingDist_comm]; exact gray2_step_dist (idx2 / 2)
      omega
    · have hyeq : Y[idx1 / 2]'(by omega) = Y[idx2 / 2]'(by omega) :=
        (hammingDist_eq_zero_iff (hY.in_bounds _ (by omega)) (hY.in_bounds _ (by omega))).mp (by omega)
      exact hY.nodup (idx1 / 2) (idx2 / 2) (by omega) (by omega) hdiv hyeq
  · -- step_adj
    intro idx hidx
    have hnext_lt : (idx + 1) % (gray2Interleave d Y).length < (gray2Interleave d Y).length :=
      Nat.mod_lt _ (by omega)
    rw [gray2Interleave_getElem hidx, gray2Interleave_getElem hnext_lt]
    unfold adjQ
    rw [hammingDist_gray2Vertex (hY.in_bounds _ (by omega)) (hY.in_bounds _ (by omega))]
    by_cases hev : idx % 2 = 0
    · -- Even step: idx = 2k, idx + 1 = 2k + 1 (same Y[k], Gray step!)
      have hlt_next : idx + 1 < (gray2Interleave d Y).length := by omega
      have hmod_next : (idx + 1) % (gray2Interleave d Y).length = idx + 1 := Nat.mod_eq_of_lt hlt_next
      have hdiv_eq : ((idx + 1) % (gray2Interleave d Y).length) / 2 = idx / 2 := by rw [hmod_next]; omega
      have hrem_eq : ((idx + 1) % (gray2Interleave d Y).length) % 2 = 1 := by rw [hmod_next]; omega
      have hY_eq : Y[((idx + 1) % (gray2Interleave d Y).length) / 2]'(by omega) = Y[idx / 2]'(by omega) := by
        congr 1
      rw [hY_eq, hdiv_eq, hrem_eq, hev, Nat.add_zero, hammingDist_self, gray2_step_dist, Nat.add_zero]
    · -- Odd step: idx = 2k + 1, (idx + 1) % (2M) = 2 * ((k + 1) % M) (same Gray, Y step!)
      have hodd : idx % 2 = 1 := by omega
      have hmod_next : (idx + 1) % (gray2Interleave d Y).length = 2 * ((idx / 2 + 1) % M) := by
        rw [hlenC]
        by_cases hlt : idx + 1 < 2 * M
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : idx + 1 = 2 * M := by omega
          have heq2 : idx / 2 + 1 = M := by omega
          rw [heq, heq2, Nat.mod_self, Nat.mod_self, Nat.mul_zero]
      have hdiv_eq : ((idx + 1) % (gray2Interleave d Y).length) / 2 = (idx / 2 + 1) % M := by
        rw [hmod_next]; omega
      have hrem_eq : ((idx + 1) % (gray2Interleave d Y).length) % 2 = 0 := by
        rw [hmod_next]; omega
      have hY_eq : Y[((idx + 1) % (gray2Interleave d Y).length) / 2]'(by omega) =
                   Y[(idx / 2 + 1) % M]'(Nat.mod_lt _ hMpos) := by
        congr 1
      rw [hY_eq, hdiv_eq, hrem_eq, hodd]
      simp only [Nat.add_zero]
      rw [gray2_mod_of_dvd4 hM4, hammingDist_self, Nat.zero_add]
      exact hY.step_adj (idx / 2) (by omega)
  · -- spread_cond: for all idx1, idx2, min(cyclicDist (2M) idx1 idx2, 3) <= hammingDist (d+2) c[idx1] c[idx2]
    intro idx1 idx2 h1 h2
    rw [gray2Interleave_getElem h1, gray2Interleave_getElem h2]
    rw [hammingDist_gray2Vertex (hY.in_bounds _ (by omega)) (hY.in_bounds _ (by omega))]
    let i := idx1 / 2
    let p := idx1 % 2
    let j := idx2 / 2
    let q := idx2 % 2
    have hi : i < M := by omega
    have hj : j < M := by omega
    have hp : p < 2 := Nat.mod_lt _ (by omega)
    have hq : q < 2 := Nat.mod_lt _ (by omega)
    show Nat.min (cyclicDist (gray2Interleave d Y).length idx1 idx2) 3 ≤
      hammingDist 2 (gray2 (i + p)) (gray2 (j + q)) + hammingDist d (Y[i]'hi) (Y[j]'hj)
    rw [hlenC]
    -- Case split on relation between i and j!
    by_cases hij : i = j
    · -- Same Y vertex: cyclicDist (2M) idx1 idx2 = |p - q| <= 1
      have hcd : cyclicDist (2 * M) idx1 idx2 = if p = q then 0 else 1 := by
        unfold cyclicDist; simp only [Nat.min_def]; split <;> split <;> split <;> omega
      rw [hcd]
      by_cases hpq : p = q
      · simp [hpq]
      · simp only [hpq, ↓reduceIte]
        have hstep : hammingDist 2 (gray2 (i + p)) (gray2 (j + q)) = 1 := by
          rw [hij]
          by_cases hp0 : p = 0
          · have hq1 : q = 1 := by omega
            rw [hp0, hq1, Nat.add_zero]; exact gray2_step_dist j
          · have hp1 : p = 1 := by omega
            have hq0 : q = 0 := by omega
            rw [hp1, hq0, Nat.add_zero, hammingDist_comm]; exact gray2_step_dist j
        simp only [Nat.min_def]; split <;> omega
    · -- Distinct Y vertices: i != j
      by_cases hnext : j = (i + 1) % M
      · -- Adjacent in Y (j = (i+1)%M): d_H(Y[i], Y[j]) = 1!
        have hY1 : hammingDist d (Y[i]'hi) (Y[j]'hj) = 1 := by
          have hst := hY.step_adj i hi
          unfold adjQ at hst
          simpa [M, hnext] using hst
        have hgd := gray2_dist_mod4 (i + p) (j + q)
        have hjmod : j % 4 = (i + 1) % 4 := by
          rw [hnext, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hM4)]
        -- Subcases on (p, q):
        -- (1, 0): cyclicDist = 1, d_H = 0 + 1 = 1
        -- (0, 0) or (1, 1): cyclicDist = 2, d_H = 1 + 1 = 2
        -- (0, 1): cyclicDist = 3, d_H = 2 + 1 = 3!
        have hdiff_cases : (p = 1 ∧ q = 0) ∨ (p = q) ∨ (p = 0 ∧ q = 1) := by omega
        rcases hdiff_cases with ⟨hp1, hq0⟩ | hpq | ⟨hp0, hq1⟩
        · have hcd1 : cyclicDist (2 * M) idx1 idx2 ≤ 1 := by
            unfold cyclicDist; simp only [Nat.min_def]
            by_cases hiM : i + 1 < M
            · rw [Nat.mod_eq_of_lt hiM] at hnext
              split <;> split <;> omega
            · have hi_last : i = M - 1 := by omega
              have hj0 : j = 0 := by rw [hnext, hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
              split <;> split <;> omega
          simp only [Nat.min_def]; split <;> omega
        · have hcd2 : cyclicDist (2 * M) idx1 idx2 ≤ 2 := by
            unfold cyclicDist; simp only [Nat.min_def]
            by_cases hiM : i + 1 < M
            · rw [Nat.mod_eq_of_lt hiM] at hnext
              split <;> split <;> omega
            · have hi_last : i = M - 1 := by omega
              have hj0 : j = 0 := by rw [hnext, hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
              split <;> split <;> omega
          have hdg1 : hammingDist 2 (gray2 (i + p)) (gray2 (j + q)) = 1 :=
            hgd.2.1 (Or.inl (by omega))
          simp only [Nat.min_def]; split <;> omega
        · have hdg2 : hammingDist 2 (gray2 (i + p)) (gray2 (j + q)) = 2 :=
            hgd.2.2 (by omega)
          simp only [Nat.min_def]; split <;> omega
      · by_cases hprev : i = (j + 1) % M
        · -- Symmetric: i = (j+1)%M
          have hY1 : hammingDist d (Y[i]'hi) (Y[j]'hj) = 1 := by
            have hst := hY.step_adj j hj
            unfold adjQ at hst
            rw [hammingDist_comm]
            simpa [M, hprev] using hst
          have hgd := gray2_dist_mod4 (i + p) (j + q)
          have himod : i % 4 = (j + 1) % 4 := by
            rw [hprev, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hM4)]
          have hdiff_cases : (q = 1 ∧ p = 0) ∨ (p = q) ∨ (q = 0 ∧ p = 1) := by omega
          rcases hdiff_cases with ⟨hq1, hp0⟩ | hpq | ⟨hq0, hp1⟩
          · have hcd1 : cyclicDist (2 * M) idx1 idx2 ≤ 1 := by
              unfold cyclicDist; simp only [Nat.min_def]
              by_cases hjM : j + 1 < M
              · rw [Nat.mod_eq_of_lt hjM] at hprev
                split <;> split <;> omega
              · have hj_last : j = M - 1 := by omega
                have hi0 : i = 0 := by rw [hprev, hj_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
                split <;> split <;> omega
            simp only [Nat.min_def]; split <;> omega
          · have hcd2 : cyclicDist (2 * M) idx1 idx2 ≤ 2 := by
              unfold cyclicDist; simp only [Nat.min_def]
              by_cases hjM : j + 1 < M
              · rw [Nat.mod_eq_of_lt hjM] at hprev
                split <;> split <;> omega
              · have hj_last : j = M - 1 := by omega
                have hi0 : i = 0 := by rw [hprev, hj_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
                split <;> split <;> omega
            have hdg1 : hammingDist 2 (gray2 (i + p)) (gray2 (j + q)) = 1 :=
              hgd.2.1 (Or.inr (by omega))
            simp only [Nat.min_def]; split <;> omega
          · have hdg2 : hammingDist 2 (gray2 (i + p)) (gray2 (j + q)) = 2 := by
              have hgd2 := gray2_dist_mod4 (j + q) (i + p)
              rw [hammingDist_comm]
              exact hgd2.2.2 (by omega)
            simp only [Nat.min_def]; split <;> omega
        · -- Non-adjacent in Y: show hammingDist >= 3!
          have hmin3 : Nat.min (cyclicDist (2 * M) idx1 idx2) 3 ≤ 3 := Nat.min_le_right _ _
          by_cases hpar : i % 2 ≠ j % 2
          · -- Odd cyclic diff: hammingDist d Y[i] Y[j] >= 3!
            have h3 := hY_odd_dist3 i j hi hj hpar hnext hprev
            omega
          · -- Even cyclic diff: either i % 4 = j % 4 (d_H(Y) >= 4) or (i+2)%4 = j%4 (d_H(g) >= 1 and d_H(Y) >= 2)!
            have hpar_eq : i % 2 = j % 2 := by omega
            by_cases hmod4 : i % 4 = j % 4
            · have h4 := hY.mod4_dist i j hi hj hij hmod4
              omega
            · have h2Y := hY_even_dist2 i j hi hj hij hpar_eq
              have hgd := gray2_dist_mod4 (i + p) (j + q)
              have hdg_ge1 : 1 ≤ hammingDist 2 (gray2 (i + p)) (gray2 (j + q)) := by
                by_cases hpq : p = q
                · have h2g := hgd.2.2 (by omega)
                  omega
                · by_cases h1 : (i + p + 1) % 4 = (j + q) % 4
                  · have := hgd.2.1 (Or.inl h1); omega
                  · have h2 : (j + q + 1) % 4 = (i + p) % 4 := by omega
                    have := hgd.2.1 (Or.inr h2); omega
              omega

/-! ### Spread-3 Doubling Theorem and Formal Infinite Families -/

/-- Every spread-3 circuit code `c` in `Q_d` of length `>= 8` divisible by `4` is a `Gray4Base`. -/
theorem spread3_to_gray4Base {d : Nat} {c : List Nat} (hc : IsCircuitCode d 3 c)
    (h8 : 8 ≤ c.length) (h4 : c.length % 4 = 0) : IsGray4Base d c := by
  have hLpos : 0 < c.length := by omega
  have hpar : ∀ k (hk : k < c.length),
      popcount d (c[k]'hk) % 2 = (popcount d (c[0]'hLpos) + k) % 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < c.length := by omega
      have hadj := hc.step_adj k hk_lt
      unfold adjQ at hadj
      have hmod : (k + 1) % c.length = k + 1 := Nat.mod_eq_of_lt hk
      have hadj' : hammingDist d (c[k]'hk_lt) (c[k + 1]'hk) = 1 := by simpa [hmod] using hadj
      have hp := hammingDist_parity d (c[k]'hk_lt) (c[k + 1]'hk)
      rw [hadj'] at hp
      have ih' := ih hk_lt
      omega
  refine ⟨h8, h4, hc.in_bounds, hc.nodup, hc.step_adj, ?_⟩
  intro i j hi hj hne hmod4
  have hcd4 : 4 ≤ cyclicDist c.length i j := by
    unfold cyclicDist; simp only [Nat.min_def]
    split <;> split <;> omega
  have hsp := hc.spread_cond i j hi hj
  simp only [Nat.min_def] at hsp
  have hge3 : 3 ≤ hammingDist d c[i] c[j] := by split at hsp <;> omega
  have hev : hammingDist d c[i] c[j] % 2 = 0 := by
    have hp := hammingDist_parity d c[i] c[j]
    have hpi := hpar i hi
    have hpj := hpar j hj
    omega
  omega

/-- Spread-3 Doubling Theorem: any spread-3 circuit code of length `L >= 8` (with `4 | L`) in `Q_d`
    lifts via 2-bit Gray interleaving to a spread-3 circuit code of length `2 * L` in `Q_{d+2}`. -/
theorem spread3_doubling {d : Nat} {c : List Nat} (hc : IsCircuitCode d 3 c)
    (h8 : 8 ≤ c.length) (h4 : c.length % 4 = 0) :
    ∃ c' : List Nat, IsCircuitCode (d + 2) 3 c' ∧ c'.length = 2 * c.length :=
  ⟨gray2Interleave d c,
   gray2Interleave_isCircuitCode (spread3_to_gray4Base hc h8 h4),
   gray2Interleave_length d c⟩

/-- Formal Infinite Family 1 (Even Dimensions): `K(10 + 2*k, 3) >= 128 * 2^k` for all `k : Nat`. -/
theorem K_even_infinite_family (k : Nat) :
    ∃ c : List Nat, IsCircuitCode (10 + 2 * k) 3 c ∧ c.length = 128 * 2 ^ k := by
  induction k with
  | zero => exact K_10_3_witness
  | succ k ih =>
    obtain ⟨c, hc, hlen⟩ := ih
    have hpow_pos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have h8 : 8 ≤ c.length := by omega
    have h4 : c.length % 4 = 0 := by omega
    obtain ⟨c', hc', hlen'⟩ := spread3_doubling hc h8 h4
    refine ⟨c', ?_, ?_⟩
    · have hd : 10 + 2 * (k + 1) = (10 + 2 * k) + 2 := by omega
      rw [hd]; exact hc'
    · rw [hlen', hlen, Nat.pow_succ]; omega

/-- Formal Infinite Family 2 (Odd Dimensions): `K(11 + 2*k, 3) >= 192 * 2^k` for all `k : Nat`. -/
theorem K_odd_infinite_family (k : Nat) :
    ∃ c : List Nat, IsCircuitCode (11 + 2 * k) 3 c ∧ c.length = 192 * 2 ^ k := by
  induction k with
  | zero => exact K_11_3_witness
  | succ k ih =>
    obtain ⟨c, hc, hlen⟩ := ih
    have hpow_pos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have h8 : 8 ≤ c.length := by omega
    have h4 : c.length % 4 = 0 := by omega
    obtain ⟨c', hc', hlen'⟩ := spread3_doubling hc h8 h4
    refine ⟨c', ?_, ?_⟩
    · have hd : 11 + 2 * (k + 1) = (11 + 2 * k) + 2 := by omega
      rw [hd]; exact hc'
    · rw [hlen', hlen, Nat.pow_succ]; omega

/-! ### Fast O(M^2 / 4) Pure-Kernel Checker for `IsGray4Base` -> Certifies `K(14, 3) >= 896`! -/

/-- Single-pass bitmask checker verifying all elements `< bound` and pairwise distinct. -/
def checkDistinctLt (bound : Nat) : Nat -> List Nat -> Bool
  | _, [] => true
  | mask, v :: vs =>
    decide (v < bound) && !(mask.testBit v) && checkDistinctLt bound (mask ||| (1 <<< v)) vs

theorem checkDistinctLt_sound {bound : Nat} :
    ∀ (l pref : List Nat) (mask : Nat),
      checkDistinctLt bound mask l = true ->
      (∀ x, mask.testBit x = true <-> x ∈ pref) ->
      pref.Nodup ->
      (∀ x ∈ l, x < bound) ∧ (pref ++ l).Nodup := by
  intro l
  induction l with
  | nil =>
    intro pref mask _ _ hnd
    exact ⟨fun _ hx => by simp at hx, by simpa using hnd⟩
  | cons v vs ih =>
    intro pref mask h hmask hnd
    simp only [checkDistinctLt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hv_lt, hv_ns⟩, hrest⟩
    have hv_np : v ∉ pref := fun hm => by
      have := (hmask v).mpr hm; rw [hv_ns] at this; exact Bool.noConfusion this
    let pref' := pref ++ [v]
    have hmask' : ∀ x, (mask ||| (1 <<< v)).testBit x = true <-> x ∈ pref' := by
      intro x
      rw [testBit_or_shiftLeft_one]
      simp only [Bool.or_eq_true, decide_eq_true_eq, hmask, pref', List.mem_append, List.mem_singleton]
      constructor
      · rintro (h1 | rfl); exact Or.inl h1; exact Or.inr rfl
      · rintro (h1 | rfl); exact Or.inl h1; exact Or.inr rfl
    have hnd' : pref'.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb heq
      simp only [List.mem_singleton] at hb
      subst hb; subst heq; exact hv_np ha
    obtain ⟨hlt_vs, hnd_all⟩ := ih pref' (mask ||| (1 <<< v)) hrest hmask' hnd'
    refine ⟨?_, by simpa [pref', List.append_assoc] using hnd_all⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hv_lt
    · exact hlt_vs x hx'

/-- Tail-recursive checker verifying every pair in `l` has Hamming distance `>= 4`. -/
def checkDist4From (d v : Nat) : List Nat -> Bool
  | [] => true
  | w :: ws => decide (4 ≤ fastPopcount d (v ^^^ w)) && checkDist4From d v ws

theorem checkDist4From_sound {d v : Nat} {l : List Nat} (h : checkDist4From d v l = true) :
    ∀ w ∈ l, 4 ≤ hammingDist d v w := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons w ws ih =>
    simp only [checkDist4From, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxs
    · unfold hammingDist; rw [← fastPopcount_eq_popcount]; exact h.1
    · exact ih h.2 x hxs

def checkAllDist4 (d : Nat) : List Nat -> Bool
  | [] => true
  | v :: vs => checkDist4From d v vs && checkAllDist4 d vs

theorem checkAllDist4_sound {d : Nat} {l : List Nat} (h : checkAllDist4 d l = true) :
    ∀ a b (ha : a < l.length) (hb : b < l.length), a < b ->
      4 ≤ hammingDist d (l[a]'ha) (l[b]'hb) := by
  induction l with
  | nil => intro a _ ha; simp at ha
  | cons v vs ih =>
    simp only [checkAllDist4, Bool.and_eq_true] at h
    intro a b ha hb hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact checkDist4From_sound h.1 _ (List.getElem_mem (by simpa using hb))
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.getElem_cons_succ]
        exact ih h.2 a b (by simpa using ha) (by simpa using hb) (by omega)

/-- Extract the subsequence of elements at indices `r, r + 4, r + 8, ...` -/
def takeEvery4 : List Nat -> List Nat
  | [] => []
  | [a] => [a]
  | [a, _] => [a]
  | [a, _, _] => [a]
  | a :: _ :: _ :: _ :: rest => a :: takeEvery4 rest

theorem takeEvery4_length (l : List Nat) : (takeEvery4 l).length = (l.length + 3) / 4 := by
  match l with
  | [] => rfl
  | [_] => simp [takeEvery4]
  | [_, _] => simp [takeEvery4]
  | [_, _, _] => simp [takeEvery4]
  | _ :: _ :: _ :: _ :: rest =>
    simp only [takeEvery4, List.length_cons]
    have ih := takeEvery4_length rest
    omega

theorem takeEvery4_getElem : ∀ (l : List Nat) (m : Nat) (hm : 4 * m < l.length),
    (takeEvery4 l)[m]'(by rw [takeEvery4_length]; omega) = l[4 * m]'hm
  | [], m, hm => by simp at hm
  | [a], m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; rfl
  | [a, b], m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; rfl
  | [a, b, c], m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; rfl
  | a :: b :: c :: e :: rest, m, hm => by
    cases m with
    | zero => rfl
    | succ m =>
      simp only [takeEvery4, List.getElem_cons_succ]
      have hm' : 4 * m < rest.length := by simp at hm; omega
      have ih := takeEvery4_getElem rest m hm'
      have hidx : 4 * (m + 1) = 4 * m + 4 := by omega
      simpa [hidx] using ih

/-- Pure-kernel O(M^2 / 4) checker for `IsGray4Base d Y`. -/
def checkGray4Base (d : Nat) (Y : List Nat) : Bool :=
  decide (8 ≤ Y.length) &&
  (Y.length % 4 == 0) &&
  checkDistinctLt (2 ^ d) 0 Y &&
  checkStepAdj d Y &&
  checkAllDist4 d (takeEvery4 Y) &&
  checkAllDist4 d (takeEvery4 (Y.drop 1)) &&
  checkAllDist4 d (takeEvery4 (Y.drop 2)) &&
  checkAllDist4 d (takeEvery4 (Y.drop 3))

theorem checkGray4Base_sound {d : Nat} {Y : List Nat} (h : checkGray4Base d Y = true) :
    IsGray4Base d Y := by
  simp only [checkGray4Base, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h8, hmod4⟩, hdist⟩, hadj⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩
  have hmask0 : ∀ x, (0 : Nat).testBit x = true <-> x ∈ ([] : List Nat) := by
    intro x; simp
  obtain ⟨hlt_all, hnd_all⟩ := checkDistinctLt_sound Y [] 0 hdist hmask0 (by simp)
  simp only [List.nil_append] at hnd_all
  refine ⟨h8, hmod4, ?_, ?_, checkStepAdj_sound hadj, ?_⟩
  · intro i hi; exact hlt_all Y[i] (List.getElem_mem hi)
  · intro i j hi hj hne heq
    exact hne (nodup_getElem_inj hnd_all hi hj heq)
  · intro i j hi hj hne hsame4
    -- Helper for any residue r ∈ {0,1,2,3}
    have hslice : ∀ (r : Nat), r < 4 -> i % 4 = r -> checkAllDist4 d (takeEvery4 (Y.drop r)) = true ->
        4 ≤ hammingDist d Y[i] Y[j] := by
      intro r hr hir hchk
      have hjr : j % 4 = r := hsame4.symm.trans hir
      have hmi : 4 * (i / 4) < (Y.drop r).length := by simp [List.length_drop]; omega
      have hmj : 4 * (j / 4) < (Y.drop r).length := by simp [List.length_drop]; omega
      have hgi : (takeEvery4 (Y.drop r))[i / 4]'(by rw [takeEvery4_length]; omega) = Y[i]'hi := by
        rw [takeEvery4_getElem (Y.drop r) (i / 4) hmi, List.getElem_drop]
        congr 1; omega
      have hgj : (takeEvery4 (Y.drop r))[j / 4]'(by rw [takeEvery4_length]; omega) = Y[j]'hj := by
        rw [takeEvery4_getElem (Y.drop r) (j / 4) hmj, List.getElem_drop]
        congr 1; omega
      have hdiv_ne : i / 4 ≠ j / 4 := by omega
      rw [← hgi, ← hgj]
      by_cases hlt : i / 4 < j / 4
      · exact checkAllDist4_sound hchk (i / 4) (j / 4) (by rw [takeEvery4_length]; omega)
          (by rw [takeEvery4_length]; omega) hlt
      · rw [hammingDist_comm]
        exact checkAllDist4_sound hchk (j / 4) (i / 4) (by rw [takeEvery4_length]; omega)
          (by rw [takeEvery4_length]; omega) (by omega)
    have hr_lt : i % 4 < 4 := Nat.mod_lt i (by omega)
    match hrm : i % 4, hr_lt with
    | 0, _ => exact hslice 0 (by omega) hrm (by simpa using hr0)
    | 1, _ => exact hslice 1 (by omega) hrm hr1
    | 2, _ => exact hslice 2 (by omega) hrm hr2
    | 3, _ => exact hslice 3 (by omega) hrm hr3

/-! ### Fast O(M * d) Open-Ball Bitmask Checker for `IsGray4Base` -/

/-- Insert all `k` open 1-neighbors `x ^^^ (1 <<< b)` (`b < k`) into `mask`,
    returning `none` if any neighbor is already present in `mask`. -/
def addDisjointOpenBall (x : Nat) : Nat -> Nat -> Option Nat
  | 0, mask => some mask
  | b + 1, mask =>
    let w := x ^^^ (1 <<< b)
    if mask.testBit w then none
    else addDisjointOpenBall x b (mask ||| (1 <<< w))

theorem addDisjointOpenBall_sound {x : Nat} :
    ∀ (k mask maskOut : Nat),
      addDisjointOpenBall x k mask = some maskOut ->
      (∀ b, b < k -> mask.testBit (x ^^^ (1 <<< b)) = false) ∧
      (∀ u, maskOut.testBit u = true <-> mask.testBit u = true ∨ ∃ b, b < k ∧ u = x ^^^ (1 <<< b)) := by
  intro k
  induction k with
  | zero =>
    intro mask maskOut h
    simp only [addDisjointOpenBall, Option.some.injEq] at h
    subst h
    refine ⟨fun _ hb => by omega, ?_⟩
    intro u; simp
  | succ k ih =>
    intro mask maskOut h
    simp only [addDisjointOpenBall] at h
    cases htb : mask.testBit (x ^^^ (1 <<< k))
    · rw [htb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hdisj, hiff⟩ := ih (mask ||| (1 <<< (x ^^^ (1 <<< k)))) maskOut h
      refine ⟨?_, ?_⟩
      · intro b hb
        by_cases hbk : b = k
        · subst hbk; exact htb
        · have h1 := hdisj b (by omega)
          rw [testBit_or_shiftLeft_one] at h1
          cases hm : mask.testBit (x ^^^ (1 <<< b))
          · rfl
          · simp [hm] at h1
      · intro u
        rw [hiff u, testBit_or_shiftLeft_one]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((hm | heq) | ⟨b, hbk, hu⟩)
          · exact Or.inl hm
          · exact Or.inr ⟨k, by omega, heq.symm⟩
          · exact Or.inr ⟨b, by omega, hu⟩
        · rintro (hm | ⟨b, hbk, hu⟩)
          · exact Or.inl (Or.inl hm)
          · by_cases hbe : b = k
            · subst hbe; exact Or.inl (Or.inr hu.symm)
            · exact Or.inr ⟨b, by omega, hu⟩
    · rw [htb] at h
      simp at h

/-- Verify in O(|R| * d) bitmask operations that all vertices in `R` have pairwise disjoint
    open 1-balls in `Q_d` (hence no two distinct elements of `R` have Hamming distance 2). -/
def checkOpenBallsDisjoint (d : Nat) : Nat -> List Nat -> Bool
  | _, [] => true
  | mask, x :: xs =>
    match addDisjointOpenBall x d mask with
    | none => false
    | some mask' => checkOpenBallsDisjoint d mask' xs

theorem checkOpenBallsDisjoint_sound {d : Nat} :
    ∀ (l pref : List Nat) (mask : Nat),
      checkOpenBallsDisjoint d mask l = true ->
      (∀ u, mask.testBit u = true <-> ∃ p ∈ pref, ∃ b, b < d ∧ u = p ^^^ (1 <<< b)) ->
      ∀ a b (ha : a < l.length) (hb : b < l.length), a < b ->
        ∀ b1 b2, b1 < d -> b2 < d ->
          (l[a]'ha) ^^^ (1 <<< b1) ≠ (l[b]'hb) ^^^ (1 <<< b2) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ a _ ha; simp at ha
  | cons x xs ih =>
    intro pref mask h hmask a b ha hb hab b1 b2 hb1 hb2 heq
    simp only [checkOpenBallsDisjoint] at h
    cases hadd : addDisjointOpenBall x d mask with
    | none => rw [hadd] at h; exact Bool.noConfusion h
    | some mask' =>
      rw [hadd] at h
      obtain ⟨_, hiff⟩ := addDisjointOpenBall_sound d mask mask' hadd
      have hmask' : ∀ u, mask'.testBit u = true <-> ∃ p ∈ x :: pref, ∃ bit, bit < d ∧ u = p ^^^ (1 <<< bit) := by
        intro u
        rw [hiff u, hmask u]
        constructor
        · rintro (⟨p, hp, bit, hbit, hu⟩ | ⟨bit, hbit, hu⟩)
          · exact ⟨p, List.mem_cons_of_mem x hp, bit, hbit, hu⟩
          · exact ⟨x, List.mem_cons_self, bit, hbit, hu⟩
        · rintro ⟨p, hp, bit, hbit, hu⟩
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact Or.inr ⟨bit, hbit, hu⟩
          · exact Or.inl ⟨p, hp', bit, hbit, hu⟩
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          -- Need to show mask' contains x ^^^ (1 <<< b1), contradicting addDisjointOpenBall at xs[b]
          -- Prove general lemma: every element in xs avoids all bits set in mask'!
          have havoid : ∀ (zs : List Nat) (m : Nat),
              checkOpenBallsDisjoint d m zs = true ->
              ∀ z ∈ zs, ∀ bit, bit < d -> m.testBit (z ^^^ (1 <<< bit)) = false := by
            intro zs
            induction zs with
            | nil => intro _ _ z hz; cases hz
            | cons y ys ihy =>
              intro m hm z hz bit hbit
              simp only [checkOpenBallsDisjoint] at hm
              cases hy : addDisjointOpenBall y d m with
              | none => rw [hy] at hm; exact Bool.noConfusion hm
              | some m' =>
                rw [hy] at hm
                obtain ⟨hdy, hiffy⟩ := addDisjointOpenBall_sound d m m' hy
                simp only [List.mem_cons] at hz
                rcases hz with rfl | hzy
                · exact hdy bit hbit
                · have hmf := ihy m' hm z hzy bit hbit
                  cases hmt : m.testBit (z ^^^ (1 <<< bit))
                  · rfl
                  · have := (hiffy (z ^^^ (1 <<< bit))).mpr (Or.inl hmt)
                    rw [hmf] at this; exact Bool.noConfusion this
          have hfalse := havoid xs mask' h (xs[b]'(by simpa using hb)) (List.getElem_mem _) b2 hb2
          have htrue : mask'.testBit (x ^^^ (1 <<< b1)) = true :=
            (hmask' _).mpr ⟨x, List.mem_cons_self, b1, hb1, rfl⟩
          rw [heq] at htrue
          rw [hfalse] at htrue
          exact Bool.noConfusion htrue
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          simp only [List.getElem_cons_succ] at heq
          exact ih (x :: pref) mask' h hmask' a b (by simpa using ha) (by simpa using hb) (by omega) b1 b2 hb1 hb2 heq

/-- Modular O(M * d) soundness theorem for `IsGray4Base`: each of the 4 residue classes
    can be checked independently via `checkOpenBallsDisjoint` in pure-kernel `rfl`. -/
theorem isGray4Base_of_openBalls {d : Nat} {Y : List Nat}
    (h8 : 8 ≤ Y.length)
    (hmod4 : Y.length % 4 = 0)
    (hdist : checkDistinctLt (2 ^ d) 0 Y = true)
    (hadj : checkStepAdj d Y = true)
    (hp0 : checkOpenBallsDisjoint d 0 (takeEvery4 Y) = true)
    (hp1 : checkOpenBallsDisjoint d 0 (takeEvery4 (Y.drop 1)) = true)
    (hp2 : checkOpenBallsDisjoint d 0 (takeEvery4 (Y.drop 2)) = true)
    (hp3 : checkOpenBallsDisjoint d 0 (takeEvery4 (Y.drop 3)) = true) :
    IsGray4Base d Y := by
  have hmask0 : ∀ x, (0 : Nat).testBit x = true <-> x ∈ ([] : List Nat) := by intro x; simp
  obtain ⟨hlt_all, hnd_all⟩ := checkDistinctLt_sound Y [] 0 hdist hmask0 (by simp)
  simp only [List.nil_append] at hnd_all
  have hstep := checkStepAdj_sound hadj
  have hLpos : 0 < Y.length := by omega
  have hpar : ∀ k (hk : k < Y.length),
      popcount d (Y[k]'hk) % 2 = (popcount d (Y[0]'hLpos) + k) % 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < Y.length := by omega
      have hst := hstep k hk_lt
      unfold adjQ at hst
      have hmod : (k + 1) % Y.length = k + 1 := Nat.mod_eq_of_lt hk
      have hst' : hammingDist d (Y[k]'hk_lt) (Y[k + 1]'hk) = 1 := by simpa [hmod] using hst
      have hp := hammingDist_parity d (Y[k]'hk_lt) (Y[k + 1]'hk)
      rw [hst'] at hp
      have ih' := ih hk_lt
      omega
  refine ⟨h8, hmod4, ?_, ?_, hstep, ?_⟩
  · intro i hi; exact hlt_all Y[i] (List.getElem_mem hi)
  · intro i j hi hj hne heq
    exact hne (nodup_getElem_inj hnd_all hi hj heq)
  · intro i j hi hj hne hsame4
    have hev : hammingDist d Y[i] Y[j] % 2 = 0 := by
      have hp := hammingDist_parity d Y[i] Y[j]
      have hpi := hpar i hi
      have hpj := hpar j hj
      omega
    have hne0 : hammingDist d Y[i] Y[j] ≠ 0 := by
      intro h0
      have := (hammingDist_eq_zero_iff (hlt_all _ (List.getElem_mem hi))
        (hlt_all _ (List.getElem_mem hj))).mp h0
      exact hne (nodup_getElem_inj hnd_all hi hj this)
    have hne2 : hammingDist d Y[i] Y[j] ≠ 2 := by
      intro h2
      obtain ⟨b1, b2, hb1, hb2, _, hxor⟩ := popcount_eq_two_imp
        (Nat.xor_lt_two_pow (hlt_all _ (List.getElem_mem hi)) (hlt_all _ (List.getElem_mem hj))) h2
      have hcommon : (Y[i]'hi) ^^^ (1 <<< b1) = (Y[j]'hj) ^^^ (1 <<< b2) := by
        have hs1 : 1 <<< b1 = 2 ^ b1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hs2 : 1 <<< b2 = 2 ^ b2 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [hs1, hs2]
        have hstep1 := congrArg (fun z => (Y[i]'hi) ^^^ z ^^^ 2 ^ b2) hxor
        have hlhs : (Y[i]'hi) ^^^ ((Y[i]'hi) ^^^ (Y[j]'hj)) ^^^ 2 ^ b2 = (Y[j]'hj) ^^^ 2 ^ b2 := by
          rw [← Nat.xor_assoc (Y[i]'hi), Nat.xor_self, Nat.zero_xor]
        have hrhs : (Y[i]'hi) ^^^ (2 ^ b1 ^^^ 2 ^ b2) ^^^ 2 ^ b2 = (Y[i]'hi) ^^^ 2 ^ b1 := by
          rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hlhs, hrhs] at hstep1
        exact hstep1.symm
      have hslice : ∀ (r : Nat), r < 4 -> i % 4 = r ->
          checkOpenBallsDisjoint d 0 (takeEvery4 (Y.drop r)) = true -> False := by
        intro r hr hir hchk
        have hjr : j % 4 = r := hsame4.symm.trans hir
        have hmi : 4 * (i / 4) < (Y.drop r).length := by simp [List.length_drop]; omega
        have hmj : 4 * (j / 4) < (Y.drop r).length := by simp [List.length_drop]; omega
        have hgi : (takeEvery4 (Y.drop r))[i / 4]'(by rw [takeEvery4_length]; omega) = Y[i]'hi := by
          rw [takeEvery4_getElem (Y.drop r) (i / 4) hmi, List.getElem_drop]; congr 1; omega
        have hgj : (takeEvery4 (Y.drop r))[j / 4]'(by rw [takeEvery4_length]; omega) = Y[j]'hj := by
          rw [takeEvery4_getElem (Y.drop r) (j / 4) hmj, List.getElem_drop]; congr 1; omega
        have hdiv_ne : i / 4 ≠ j / 4 := by omega
        have hdisj := checkOpenBallsDisjoint_sound (takeEvery4 (Y.drop r)) [] 0 hchk (by intro u; simp)
        by_cases hlt : i / 4 < j / 4
        · exact hdisj (i / 4) (j / 4) (by rw [takeEvery4_length]; omega)
            (by rw [takeEvery4_length]; omega) hlt b1 b2 hb1 hb2 (by rw [hgi, hgj]; exact hcommon)
        · exact hdisj (j / 4) (i / 4) (by rw [takeEvery4_length]; omega)
            (by rw [takeEvery4_length]; omega) (by omega) b2 b1 hb2 hb1 (by rw [hgi, hgj]; exact hcommon.symm)
      have hr_lt : i % 4 < 4 := Nat.mod_lt i (by omega)
      match hrm : i % 4, hr_lt with
      | 0, _ => exact hslice 0 (by omega) hrm (by simpa using hp0)
      | 1, _ => exact hslice 1 (by omega) hrm hp1
      | 2, _ => exact hslice 2 (by omega) hrm hp2
      | 3, _ => exact hslice 3 (by omega) hrm hp3
    omega

end CircuitCodes
