-- CircuitCodes/Bounds.lean
-- Pure Init-only formal proofs of:
--   1. circuitCode_even_length: every circuit code (s >= 1) has even length.
--   2. spread3_upper_bound: for d >= 4, every spread-3 circuit code c in Q_d satisfies
--      c.length * (d - 2) <= 2^d (Blass, Honkala, Karpovsky, and Litsyn 2001),
--      with exact parity-sharpened corollaries for d = 9..18.
--   3. cds_Q_lower_bound & cds_FQ_lower_bound: unified Cayley square-growth lower bound
--      2^d <= (d - 2) * S.length + 4 (for Q_d, d >= 3) and
--      2^(d-1) <= (d - 2) * S.length + 4 (for FQ_d, d >= 4),
--      generalizing Blass et al. (2001) and formalizing the bound from Lyle (2026,
--      doi:10.5281/zenodo.25790523), with corollaries for Q_8, Q_9, Q_10, FQ_9, FQ_10.

import CircuitCodes.Defs

namespace CircuitCodes

/-! ### Elementary List, Modular Arithmetic, and XOR Helpers -/

theorem xor_eq_zero_imp {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have h2 := congrArg (· ^^^ b) h
  simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h2

theorem two_pow_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt; omega
  · by_cases hgt : b < a
    · have := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
    · omega

theorem mod_sub_of_ge {a L : Nat} (h1 : L ≤ a) (h2 : a < 2 * L) : a % L = a - L := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem nodup_map_of_inj {α β : Type} {f : α -> β} (hinj : ∀ a b, f a = f b -> a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    have hnd_a := List.nodup_cons.mp hnd
    refine ⟨?_, ih hnd_a.2⟩
    rintro ⟨b, hbt, hfab⟩
    have hab : b = a := hinj b a hfab
    exact hnd_a.1 (hab ▸ hbt)

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    have hnd_c := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hj_lt : j < t.length := by simpa using hj
        exact absurd (heq ▸ List.getElem_mem hj_lt) hnd_c.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hi_lt : i < t.length := by simpa using hi
        exact absurd (heq.symm ▸ List.getElem_mem hi_lt) hnd_c.1
      | succ j =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd_c.2 (by simpa using hi) (by simpa using hj) heq
        omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ha : a ∈ l₂ := hsub a (by simp)
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_nt : a ∉ t := (List.nodup_cons.mp hnd).1
    have hlen_erase : (l₂.erase a).length + 1 = l₂.length := by
      have h1 := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    have hsub_t : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_nt (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := ih hnd_t hsub_t
    simp only [List.length_cons]
    omega

theorem list_nodup_lt_length_le {L : List Nat} {N : Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) : L.length ≤ N := by
  have h := nodup_length_le_of_subset hnd (l₂ := List.range N)
    (fun x hx => List.mem_range.mpr (hlt x hx))
  simpa using h

theorem length_filter_le_add {α : Type} (p q : α -> Bool) (l : List α) :
    (l.filter (fun x => p x || q x)).length ≤
    (l.filter p).length + (l.filter (fun x => !p x && q x)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

theorem length_filter_range_eq_of_forall {N : Nat} (p : Nat -> Bool)
    (h : ∀ x < N, p x = true) : ((List.range N).filter p).length = N := by
  have hEq : (List.range N).filter p = List.range N := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact h x (List.mem_range.mp hx)
  rw [hEq, List.length_range]

/-! ### Part 1: Parity and Spread-3 Sphere-Packing Upper Bound -/

theorem circuitCode_even_length {d s : Nat} {c : List Nat} (hs : 1 ≤ s) (hc : IsCircuitCode d s c) :
    c.length % 2 = 0 := by
  have hLpos : 0 < c.length := by have := hc.len_ge; omega
  have hpar : ∀ k, k ≤ c.length ->
      popcount d (c[k % c.length]'(Nat.mod_lt _ hLpos)) % 2 =
      (popcount d (c[0]'hLpos) + k) % 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < c.length := by omega
      have hmod_k : k % c.length = k := Nat.mod_eq_of_lt hk_lt
      have hadj := hc.step_adj k hk_lt
      unfold adjQ at hadj
      have hp := hammingDist_parity d (c[k]'hk_lt) (c[(k + 1) % c.length]'(Nat.mod_lt _ hLpos))
      rw [hadj] at hp
      have ih' := ih (by omega)
      simp only [hmod_k] at ih'
      omega
  have hfull := hpar c.length (Nat.le_refl _)
  simp only [Nat.mod_self] at hfull
  omega

/-- Unique 4-cycle corner lemma in Q_d:
    If u, v, w < 2^d with adjQ d u v and adjQ d v w and u != w,
    and z < 2^d satisfies adjQ d u z and adjQ d w z, then z = v or z = u ^^^ v ^^^ w. -/
theorem quad_common_nbr_unique {d u v w z : Nat}
    (hu : u < 2 ^ d) (hv : v < 2 ^ d) (hw : w < 2 ^ d) (hz : z < 2 ^ d)
    (huv : adjQ d u v) (hvw : adjQ d v w) (huw : u ≠ w)
    (huz : adjQ d u z) (hwz : adjQ d w z) :
    z = v ∨ z = u ^^^ v ^^^ w := by
  unfold adjQ hammingDist at huv hvw huz hwz
  obtain ⟨a, _, h_uv⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow hu hv) huv
  obtain ⟨b, _, h_vw⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow hv hw) hvw
  obtain ⟨p, _, h_uz⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow hu hz) huz
  obtain ⟨q, _, h_wz⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow hw hz) hwz
  have heq : 2 ^ a ^^^ 2 ^ b = 2 ^ p ^^^ 2 ^ q := by
    rw [← h_uv, ← h_vw, ← h_uz, ← h_wz]
    have h1 : (u ^^^ v) ^^^ (v ^^^ w) = u ^^^ w := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc v v w, Nat.xor_self, Nat.zero_xor]
    have h2 : (u ^^^ z) ^^^ (w ^^^ z) = u ^^^ w := by
      rw [Nat.xor_comm w z, Nat.xor_assoc, ← Nat.xor_assoc z z w, Nat.xor_self, Nat.zero_xor]
    rw [h1, h2]
  have hab : a ≠ b := by
    intro h
    subst h
    have h0 : u ^^^ w = 0 := by
      have h1 : (u ^^^ v) ^^^ (v ^^^ w) = u ^^^ w := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc v v w, Nat.xor_self, Nat.zero_xor]
      rw [← h1, h_uv, h_vw, Nat.xor_self]
    exact huw (xor_eq_zero_imp h0)
  have hp_in : p = a ∨ p = b := by
    have ht := congrArg (fun x => x.testBit p) heq
    simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true] at ht
    by_cases hpa : a = p
    · left; exact hpa.symm
    · by_cases hpb : b = p
      · right; exact hpb.symm
      · simp [hpa, hpb] at ht
        have hqp : q = p := by
          by_cases h : q = p
          · exact h
          · simp [h] at ht
        subst hqp
        rw [Nat.xor_self] at heq
        have ht2 := congrArg (fun x => x.testBit a) heq
        simp [Nat.testBit_xor, hab.symm] at ht2
  rcases hp_in with rfl | rfl
  · left
    exact xor_cancel_left (h_uz.trans h_uv.symm)
  · right
    have h1 : u ^^^ z = v ^^^ w := h_uz.trans h_vw.symm
    have h2 := congrArg (u ^^^ ·) h1
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
    rw [h2, ← Nat.xor_assoc]

private theorem six_mul_sub_two_le_two_pow {d : Nat} (hd : 4 ≤ d) : 6 * (d - 2) ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h4 : d = 3
    · subst h4; decide
    · have hd4 : 4 ≤ d := by omega
      have hih := ih hd4
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      omega

private theorem cyclicDist_eq_one_iff {L i j : Nat} (hL : 3 ≤ L) (hi : i < L) (hj : j < L) :
    cyclicDist L i j = 1 <-> j = (i + 1) % L ∨ j = (i + L - 1) % L := by
  have hplus1 : (i + 1) % L = if i + 1 < L then i + 1 else 0 := by
    by_cases h : i + 1 < L
    · simp [h, Nat.mod_eq_of_lt h]
    · have heq : i + 1 = L := by omega
      simp [heq]
  have hminus1 : (i + L - 1) % L = if i = 0 then L - 1 else i - 1 := by
    by_cases h : i = 0
    · subst h; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    · simp only [h, ↓reduceIte]
      have := mod_sub_of_ge (a := i + L - 1) (L := L) (by omega) (by omega)
      omega
  unfold cyclicDist
  rw [hplus1, hminus1]
  simp only [Nat.min_def]
  split <;> split <;> split <;> split <;> omega

private theorem cyclicDist_eq_two_iff {L i j : Nat} (hL : 6 ≤ L) (hi : i < L) (hj : j < L) :
    cyclicDist L i j = 2 <-> j = (i + 2) % L ∨ j = (i + L - 2) % L := by
  have hplus2 : (i + 2) % L = if i + 2 < L then i + 2 else i + 2 - L := by
    by_cases h : i + 2 < L
    · simp [h, Nat.mod_eq_of_lt h]
    · simp only [h, ↓reduceIte]
      exact mod_sub_of_ge (by omega) (by omega)
  have hminus2 : (i + L - 2) % L = if i < 2 then i + L - 2 else i - 2 := by
    by_cases h : i < 2
    · simp only [h, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, ↓reduceIte]
      have := mod_sub_of_ge (a := i + L - 2) (L := L) (by omega) (by omega)
      omega
  unfold cyclicDist
  rw [hplus2, hminus2]
  simp only [Nat.min_def]
  split <;> split <;> split <;> split <;> omega

private theorem cyclicDist_add_four_ge_three {L i : Nat} (hL : 8 ≤ L) (hi : i < L) :
    3 ≤ cyclicDist L i ((i + 4) % L) := by
  have h : (i + 4) % L = if i + 4 < L then i + 4 else i + 4 - L := by
    by_cases hlt : i + 4 < L
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      exact mod_sub_of_ge (by omega) (by omega)
  unfold cyclicDist
  rw [h]
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

private theorem cyclicDist_add_three_ge_three {L i : Nat} (hL : 6 ≤ L) (hi : i < L) :
    3 ≤ cyclicDist L i ((i + 3) % L) := by
  have h : (i + 3) % L = if i + 3 < L then i + 3 else i + 3 - L := by
    by_cases hlt : i + 3 < L
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      exact mod_sub_of_ge (by omega) (by omega)
  unfold cyclicDist
  rw [h]
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

/-- Exact sphere-packing upper bound for spread-3 circuit codes in Q_d (d >= 4):
    `c.length * (d - 2) <= 2 ^ d`. -/
theorem spread3_upper_bound {d : Nat} {c : List Nat} (hd : 4 ≤ d) (hc : IsCircuitCode d 3 c) :
    c.length * (d - 2) ≤ 2 ^ d := by
  have hL6 : 6 ≤ c.length := by have := hc.len_ge; omega
  have heven : c.length % 2 = 0 := circuitCode_even_length (by omega) hc
  by_cases hL_eq6 : c.length = 6
  · rw [hL_eq6]; exact six_mul_sub_two_le_two_pow hd
  have hL8 : 8 ≤ c.length := by omega
  let L := c.length
  have hLpos : 0 < L := by omega

  let V : Nat -> Nat := fun i => c[i % L]'(Nat.mod_lt _ hLpos)
  let U : Nat -> Nat := fun i => V i ^^^ V (i + 1) ^^^ V (i + 2)

  have hV_mod : ∀ i, V (i % L) = V i := by
    intro i; simp [V]
  have hV_congr : ∀ a b, a % L = b % L -> V a = V b := by
    intro a b h; simp [V, h]
  have hU_congr : ∀ a b, a % L = b % L -> U a = U b := by
    intro a b h
    change V a ^^^ V (a + 1) ^^^ V (a + 2) = V b ^^^ V (b + 1) ^^^ V (b + 2)
    have h0 : V a = V b := hV_congr a b h
    have h1 : V (a + 1) = V (b + 1) := hV_congr (a + 1) (b + 1) (by rw [Nat.add_mod, h, ← Nat.add_mod])
    have h2 : V (a + 2) = V (b + 2) := hV_congr (a + 2) (b + 2) (by rw [Nat.add_mod, h, ← Nat.add_mod])
    rw [h0, h1, h2]

  have hV_lt : ∀ i, V i < 2 ^ d := fun i => hc.in_bounds (i % L) (Nat.mod_lt _ hLpos)
  have hU_lt : ∀ i, U i < 2 ^ d := fun i =>
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hV_lt i) (hV_lt (i + 1))) (hV_lt (i + 2))

  have hV_step : ∀ i, adjQ d (V i) (V (i + 1)) := by
    intro i
    have h1 := hc.step_adj (i % L) (Nat.mod_lt _ hLpos)
    have hmod : (i % L + 1) % L = (i + 1) % L := by simp [Nat.add_mod]
    simpa [V, L, hmod] using h1

  have hU_adj_left : ∀ i, adjQ d (V i) (U i) := by
    intro i
    unfold adjQ hammingDist
    change popcount d (V i ^^^ (V i ^^^ V (i + 1) ^^^ V (i + 2))) = 1
    have h : V i ^^^ (V i ^^^ V (i + 1) ^^^ V (i + 2)) = V (i + 1) ^^^ V (i + 2) := by
      rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [h]
    exact hV_step (i + 1)

  have hU_adj_right : ∀ i, adjQ d (V (i + 2)) (U i) := by
    intro i
    unfold adjQ hammingDist
    change popcount d (V (i + 2) ^^^ (V i ^^^ V (i + 1) ^^^ V (i + 2))) = 1
    have h : V (i + 2) ^^^ (V i ^^^ V (i + 1) ^^^ V (i + 2)) = V i ^^^ V (i + 1) := by
      rw [Nat.xor_comm (V (i + 2)), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [h]
    exact hV_step i

  have hV_nodup : ∀ i j, i < L -> j < L -> i ≠ j -> V i ≠ V j := by
    intro i j hi hj hne
    simpa [V, L, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hc.nodup i j hi hj hne

  have hV_spread : ∀ i j, i < L -> j < L ->
      Nat.min (cyclicDist L i j) 3 ≤ hammingDist d (V i) (V j) := by
    intro i j hi hj
    simpa [V, L, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hc.spread_cond i j hi hj

  have no_tri : ∀ a b w, adjQ d a w -> adjQ d b w -> ¬ adjQ d a b := by
    intro a b w haw hbw hab
    unfold adjQ at haw hbw hab
    have h1 := hammingDist_parity d a w
    have h2 := hammingDist_parity d b w
    have h3 := hammingDist_parity d a b
    rw [haw] at h1; rw [hbw] at h2; rw [hab] at h3
    omega

  have common_nbr_cd : ∀ i j w, i < L -> j < L -> adjQ d (V i) w -> adjQ d (V j) w ->
      i = j ∨ j = (i + 2) % L ∨ j = (i + L - 2) % L := by
    intro i j w hi hj hiw hjw
    have htri : hammingDist d (V i) (V j) ≤ 2 := by
      have := hammingDist_triangle d (V i) w (V j)
      have h1 : hammingDist d (V i) w = 1 := hiw
      have h2 : hammingDist d w (V j) = 1 := adjQ_symm hjw
      omega
    have hsp := hV_spread i j hi hj
    simp only [Nat.min_def] at hsp
    have hcd_le2 : cyclicDist L i j ≤ 2 := by split at hsp <;> omega
    by_cases hij : i = j
    · left; exact hij
    · have hcd_ne0 : cyclicDist L i j ≠ 0 := by
        unfold cyclicDist; simp only [Nat.min_def]; split <;> split <;> omega
      have hcd_ne1 : cyclicDist L i j ≠ 1 := by
        intro h1
        rw [cyclicDist_eq_one_iff (by omega) hi hj] at h1
        rcases h1 with rfl | rfl
        · have hadj : adjQ d (V i) (V ((i + 1) % L)) := by
            rw [hV_mod]; exact hV_step i
          exact no_tri _ _ w hiw hjw hadj
        · have hadj : adjQ d (V ((i + L - 1) % L)) (V i) := by
            rw [hV_mod]
            have := hV_step (i + L - 1)
            have hm : (i + L - 1 + 1) % L = i % L := by
              have : i + L - 1 + 1 = i + L := by omega
              rw [this, Nat.add_mod_right]
            rwa [hV_congr (i + L - 1 + 1) i hm] at this
          exact no_tri _ _ w hjw hiw hadj
      have hcd_eq2 : cyclicDist L i j = 2 := by omega
      right
      exact (cyclicDist_eq_two_iff (by omega) hi hj).mp hcd_eq2

  have nbr_on_cycle : ∀ i j, i < L -> j < L -> adjQ d (V i) (V j) ->
      j = (i + 1) % L ∨ j = (i + L - 1) % L := by
    intro i j hi hj hadj
    have hsp := hV_spread i j hi hj
    unfold adjQ at hadj
    rw [hadj] at hsp
    simp only [Nat.min_def] at hsp
    have hcd_le1 : cyclicDist L i j ≤ 1 := by split at hsp <;> omega
    have hne : i ≠ j := by
      intro h; subst h; rw [hammingDist_self] at hadj; omega
    have hcd_ne0 : cyclicDist L i j ≠ 0 := by
      unfold cyclicDist; simp only [Nat.min_def]; split <;> split <;> omega
    have hcd_eq1 : cyclicDist L i j = 1 := by omega
    exact (cyclicDist_eq_one_iff (by omega) hi hj).mp hcd_eq1

  have hU_not_V : ∀ i j, i < L -> j < L -> U i ≠ V j := by
    intro i j hi hj heq
    have hadj1 : adjQ d (V i) (V j) := heq ▸ hU_adj_left i
    have hadj2 : adjQ d (V ((i + 2) % L)) (V j) := by
      rw [hV_mod, ← heq]; exact hU_adj_right i
    rcases nbr_on_cycle i j hi hj hadj1 with h1 | h1
    · have hVi : V i = V (i + 2) := by
        have hEq' : V i ^^^ V (i + 1) ^^^ V (i + 2) = V (i + 1) := by
          have : V j = V (i + 1) := by rw [h1, hV_mod]
          exact heq.trans this
        have hstep1 := congrArg (· ^^^ V (i + 1)) hEq'
        have hsimp : (V i ^^^ V (i + 1) ^^^ V (i + 2)) ^^^ V (i + 1) = V i ^^^ V (i + 2) := by
          rw [Nat.xor_comm (V i ^^^ V (i + 1)), ← Nat.xor_assoc, Nat.xor_comm (V (i + 2)),
              Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hsimp, Nat.xor_self] at hstep1
        exact xor_eq_zero_imp hstep1
      have hne : i ≠ (i + 2) % L := by
        by_cases hlt : i + 2 < L
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [mod_sub_of_ge (by omega) (by omega)]; omega
      exact hV_nodup i ((i + 2) % L) hi (Nat.mod_lt _ hLpos) hne (by rw [hV_mod]; exact hVi)
    · have hj_eq : (j + 3) % L = (i + 2) % L := by
        rw [h1]
        have hm1 : ((i + L - 1) % L + 3) % L = (i + L - 1 + 3) % L := by simp [Nat.add_mod]
        rw [hm1]
        have hadd : i + L - 1 + 3 = (i + 2) + L := by omega
        rw [hadd, Nat.add_mod_right]
      have hcd3 := cyclicDist_add_three_ge_three (by omega : 6 ≤ L) hj
      rw [hj_eq] at hcd3
      have hsp := hV_spread j ((i + 2) % L) hj (Nat.mod_lt _ hLpos)
      have hadj2' : hammingDist d (V j) (V ((i + 2) % L)) = 1 := adjQ_symm hadj2
      simp only [Nat.min_def] at hsp
      split at hsp <;> omega

  have hU_nodup : ∀ i j, i < L -> j < L -> i ≠ j -> U i ≠ U j := by
    intro i j hi hj hne heq
    have h1 := common_nbr_cd i j (U i) hi hj (hU_adj_left i) (heq ▸ hU_adj_left j)
    rcases h1 with rfl | h2 | h2
    · exact hne rfl
    · have h_adj4 : adjQ d (V ((i + 4) % L)) (U i) := by
        have hmod : (j + 2) % L = (i + 4) % L := by
          rw [h2, Nat.mod_add_mod, Nat.add_assoc]
        have hveq : V ((i + 4) % L) = V (j + 2) := by
          rw [hV_mod]; exact hV_congr (i + 4) (j + 2) hmod.symm
        rw [hveq, heq]
        exact hU_adj_right j
      have htri : hammingDist d (V i) (V ((i + 4) % L)) ≤ 2 := by
        have := hammingDist_triangle d (V i) (U i) (V ((i + 4) % L))
        have ha : hammingDist d (V i) (U i) = 1 := hU_adj_left i
        have hb : hammingDist d (U i) (V ((i + 4) % L)) = 1 := adjQ_symm h_adj4
        omega
      have hsp := hV_spread i ((i + 4) % L) hi (Nat.mod_lt _ hLpos)
      have hcd4 : 3 ≤ cyclicDist L i ((i + 4) % L) := cyclicDist_add_four_ge_three hL8 hi
      simp only [Nat.min_def] at hsp
      split at hsp <;> omega
    · have h_adj4 : adjQ d (V ((j + 4) % L)) (U j) := by
        have hmod : (j + 4) % L = (i + 2) % L := by
          rw [h2]
          have hm1 : ((i + L - 2) % L + 4) % L = (i + L - 2 + 4) % L := by simp [Nat.add_mod]
          rw [hm1]
          have hadd : i + L - 2 + 4 = (i + 2) + L := by omega
          rw [hadd, Nat.add_mod_right]
        have hveq : V ((j + 4) % L) = V (i + 2) := by
          rw [hV_mod]; exact hV_congr (j + 4) (i + 2) hmod
        rw [hveq, ← heq]
        exact hU_adj_right i
      have htri : hammingDist d (V j) (V ((j + 4) % L)) ≤ 2 := by
        have := hammingDist_triangle d (V j) (U j) (V ((j + 4) % L))
        have ha : hammingDist d (V j) (U j) = 1 := hU_adj_left j
        have hb : hammingDist d (U j) (V ((j + 4) % L)) = 1 := adjQ_symm h_adj4
        omega
      have hsp := hV_spread j ((j + 4) % L) hj (Nat.mod_lt _ hLpos)
      have hcd4 : 3 ≤ cyclicDist L j ((j + 4) % L) := cyclicDist_add_four_ge_three hL8 hj
      simp only [Nat.min_def] at hsp
      split at hsp <;> omega

  let excl : Nat -> List Nat := fun i =>
    [V (i + L - 1), V (i + 1), U (i + L - 2), U i]
  let nbrsOf : Nat -> List Nat := fun i =>
    (List.range d).map (fun b => V i ^^^ 2 ^ b)
  let type2 : Nat -> List Nat := fun i =>
    (nbrsOf i).filter (fun v => !decide (v ∈ excl i))
  let block : Nat -> List Nat := fun i =>
    V i :: U i :: type2 i

  have hnbrs_len : ∀ i, (nbrsOf i).length = d := by
    intro i; simp [nbrsOf]
  have hnbrs_nodup : ∀ i, (nbrsOf i).Nodup := by
    intro i
    apply nodup_map_of_inj _ List.nodup_range
    intro a b h
    exact two_pow_inj (xor_cancel_left h)
  have hnbrs_adj : ∀ i v, v ∈ nbrsOf i -> adjQ d (V i) v := by
    intro i v hv
    simp only [nbrsOf, List.mem_map, List.mem_range] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    unfold adjQ hammingDist
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact popcount_two_pow hb
  have hnbrs_lt : ∀ i v, v ∈ nbrsOf i -> v < 2 ^ d := by
    intro i v hv
    simp only [nbrsOf, List.mem_map, List.mem_range] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    exact Nat.xor_lt_two_pow (hV_lt i) (Nat.pow_lt_pow_right (by omega) hb)

  have htype2_len : ∀ i, d - 4 ≤ (type2 i).length := by
    intro i
    have hsplit : (nbrsOf i).length =
        ((nbrsOf i).filter (fun v => decide (v ∈ excl i))).length +
        ((nbrsOf i).filter (fun v => !decide (v ∈ excl i))).length := by
      induction (nbrsOf i) with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.length_cons]
        cases decide (a ∈ excl i) <;> simp <;> omega
    have hle4 : ((nbrsOf i).filter (fun v => decide (v ∈ excl i))).length ≤ 4 := by
      have hnd := (hnbrs_nodup i).filter (fun v => decide (v ∈ excl i))
      have hsub : ∀ x ∈ (nbrsOf i).filter (fun v => decide (v ∈ excl i)), x ∈ excl i := by
        intro x hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      have hle := nodup_length_le_of_subset hnd hsub
      simpa [excl] using hle
    rw [hnbrs_len i] at hsplit
    show d - 4 ≤ ((nbrsOf i).filter (fun v => !decide (v ∈ excl i))).length
    omega

  have hblock_nodup : ∀ i, i < L -> (block i).Nodup := by
    intro i hi
    have hnd_t2 : (type2 i).Nodup := (hnbrs_nodup i).filter _
    have hU_nt2 : U i ∉ type2 i := by
      intro h
      have hf := (List.mem_filter.mp h).2
      have hm : U i ∈ excl i := by simp [excl]
      simp [hm] at hf
    have hV_ne_U : V i ≠ U i := (hU_not_V i i hi hi).symm
    have hV_nt2 : V i ∉ type2 i := by
      intro h
      have hm := (List.mem_filter.mp h).1
      exact adjQ_irrefl (hnbrs_adj i (V i) hm)
    simp only [block, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hV_ne_U, hV_nt2⟩, hU_nt2, hnd_t2⟩

  have hblock_disj : ∀ i j, i < L -> j < L -> i ≠ j -> ∀ x, x ∈ block i -> x ∉ block j := by
    intro i j hi hj hne x hxi hxj
    have ht2_not_V : ∀ k m, k < L -> m < L -> ∀ v ∈ type2 k, v ≠ V m := by
      intro k m hk hm v hv heq
      have hadj : adjQ d (V k) (V m) := heq ▸ hnbrs_adj k v (List.mem_filter.mp hv).1
      have hnf := (List.mem_filter.mp hv).2
      rcases nbr_on_cycle k m hk hm hadj with hm1 | hm1
      · have hveq : v = V (k + 1) := heq.trans (by rw [hm1, hV_mod])
        have hmem : v ∈ excl k := by simp [excl, hveq]
        simp [hmem] at hnf
      · have hveq : v = V (k + L - 1) := heq.trans (by rw [hm1, hV_mod])
        have hmem : v ∈ excl k := by simp [excl, hveq]
        simp [hmem] at hnf
    have ht2_not_U : ∀ k m, k < L -> m < L -> ∀ v ∈ type2 k, v ≠ U m := by
      intro k m hk hm v hv heq
      have hadj_k : adjQ d (V k) v := hnbrs_adj k v (List.mem_filter.mp hv).1
      have hadj_m : adjQ d (V m) v := heq ▸ hU_adj_left m
      have hadj_m2 : adjQ d (V (m + 2)) v := heq ▸ hU_adj_right m
      have hnf := (List.mem_filter.mp hv).2
      rcases common_nbr_cd k m v hk hm hadj_k hadj_m with rfl | hkm | hkm
      · have hmem : v ∈ excl k := by simp [excl, heq]
        simp [hmem] at hnf
      · have hmod : (m + 2) % L = (k + 4) % L := by
          rw [hkm, Nat.mod_add_mod, Nat.add_assoc]
        have hadj4 : adjQ d (V ((k + 4) % L)) v := by
          rw [hV_mod, hV_congr (k + 4) (m + 2) hmod.symm]; exact hadj_m2
        have htri : hammingDist d (V k) (V ((k + 4) % L)) ≤ 2 := by
          have := hammingDist_triangle d (V k) v (V ((k + 4) % L))
          have ha : hammingDist d (V k) v = 1 := hadj_k
          have hb : hammingDist d v (V ((k + 4) % L)) = 1 := adjQ_symm hadj4
          omega
        have hsp := hV_spread k ((k + 4) % L) hk (Nat.mod_lt _ hLpos)
        have hcd4 : 3 ≤ cyclicDist L k ((k + 4) % L) := cyclicDist_add_four_ge_three hL8 hk
        simp only [Nat.min_def] at hsp
        split at hsp <;> omega
      · have hUm : U m = U (k + L - 2) := hU_congr m (k + L - 2) (by rw [hkm, Nat.mod_mod])
        have hmem : v ∈ excl k := by simp [excl, heq, hUm]
        simp [hmem] at hnf

    simp only [block, List.mem_cons] at hxi hxj
    rcases hxi with rfl | rfl | hxi2
    · rcases hxj with h | h | hxj2
      · exact hV_nodup i j hi hj hne h
      · exact hU_not_V j i hj hi h.symm
      · exact ht2_not_V j i hj hi (V i) hxj2 rfl
    · rcases hxj with h | h | hxj2
      · exact hU_not_V i j hi hj h
      · exact hU_nodup i j hi hj hne h
      · exact ht2_not_U j i hj hi (U i) hxj2 rfl
    · rcases hxj with rfl | rfl | hxj2
      · exact ht2_not_V i j hi hj (V j) hxi2 rfl
      · exact ht2_not_U i j hi hj (U j) hxi2 rfl
      · have hadj_i : adjQ d (V i) x := hnbrs_adj i x (List.mem_filter.mp hxi2).1
        have hadj_j : adjQ d (V j) x := hnbrs_adj j x (List.mem_filter.mp hxj2).1
        have hx_lt : x < 2 ^ d := hnbrs_lt i x (List.mem_filter.mp hxi2).1
        have hnf_i := (List.mem_filter.mp hxi2).2
        rcases common_nbr_cd i j x hi hj hadj_i hadj_j with rfl | hij | hij
        · exact hne rfl
        · have hV_ne : V i ≠ V (i + 2) := by
            have hne2 : i ≠ (i + 2) % L := by
              by_cases hlt : i + 2 < L
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · rw [mod_sub_of_ge (by omega) (by omega)]; omega
            rw [← hV_mod (i + 2)]
            exact hV_nodup i ((i + 2) % L) hi (Nat.mod_lt _ hLpos) hne2
          have hadj_i2 : adjQ d (V (i + 2)) x := by
            rw [← hV_mod (i + 2), ← hij]; exact hadj_j
          rcases quad_common_nbr_unique (hV_lt i) (hV_lt (i + 1)) (hV_lt (i + 2)) hx_lt
              (hV_step i) (hV_step (i + 1)) hV_ne hadj_i hadj_i2 with hx1 | hx2
          · have hmem : x ∈ excl i := by simp [excl, hx1]
            simp [hmem] at hnf_i
          · have hmem : x ∈ excl i := by simp [excl, hx2, U]
            simp [hmem] at hnf_i
        · have hm1 : (i + L - 2 + 1) % L = (i + L - 1) % L := by
            have : i + L - 2 + 1 = i + L - 1 := by omega
            rw [this]
          have hm2 : (i + L - 2 + 2) % L = i % L := by
            have : i + L - 2 + 2 = i + L := by omega
            rw [this, Nat.add_mod_right]
          have hV_ne : V (i + L - 2) ≠ V (i + L - 2 + 2) := by
            rw [← hV_mod (i + L - 2), ← hij, hV_congr (i + L - 2 + 2) i hm2]
            exact hV_nodup j i hj hi hne.symm
          have hadj_j' : adjQ d (V (i + L - 2)) x := by
            rw [← hV_mod (i + L - 2), ← hij]; exact hadj_j
          have hadj_i' : adjQ d (V (i + L - 2 + 2)) x := by
            rw [hV_congr (i + L - 2 + 2) i hm2]; exact hadj_i
          rcases quad_common_nbr_unique (hV_lt (i + L - 2)) (hV_lt (i + L - 2 + 1))
              (hV_lt (i + L - 2 + 2)) hx_lt
              (hV_step (i + L - 2)) (hV_step (i + L - 2 + 1)) hV_ne hadj_j' hadj_i' with hx1 | hx2
          · have hx1' : x = V (i + L - 1) := hx1.trans (hV_congr (i + L - 2 + 1) (i + L - 1) hm1)
            have hmem : x ∈ excl i := by simp [excl, hx1']
            simp [hmem] at hnf_i
          · have hmem : x ∈ excl i := by simp [excl, hx2, U]
            simp [hmem] at hnf_i

  let domList : List Nat := (List.range L).flatMap block

  have hdom_lt : ∀ x ∈ domList, x < 2 ^ d := by
    intro x hx
    simp only [domList, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨i, _, hxi⟩ := hx
    simp only [block, List.mem_cons] at hxi
    rcases hxi with rfl | rfl | h2
    · exact hV_lt i
    · exact hU_lt i
    · exact hnbrs_lt i x (List.mem_filter.mp h2).1

  have hflat_nodup : ∀ (idxs : List Nat), idxs.Nodup -> (∀ i ∈ idxs, i < L) ->
      (idxs.flatMap block).Nodup := by
    intro idxs hnd_i hlt_i
    induction idxs with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons]
      have ha_lt : a < L := hlt_i a (by simp)
      have ha_nt : a ∉ t := (List.nodup_cons.mp hnd_i).1
      have ht_nd : t.Nodup := (List.nodup_cons.mp hnd_i).2
      have hnd_a : (block a).Nodup := hblock_nodup a ha_lt
      have hnd_t : (t.flatMap block).Nodup := ih ht_nd (fun i hi => hlt_i i (by simp [hi]))
      apply List.nodup_append.mpr
      refine ⟨hnd_a, hnd_t, ?_⟩
      intro x hxa y hyt
      simp only [List.mem_flatMap] at hyt
      obtain ⟨j, hjt, hyj⟩ := hyt
      intro heq
      subst heq
      have hne : a ≠ j := fun h => ha_nt (h ▸ hjt)
      exact hblock_disj a j ha_lt (hlt_i j (by simp [hjt])) hne x hxa hyj

  have hdom_nodup : domList.Nodup :=
    hflat_nodup (List.range L) List.nodup_range (fun _ hi => List.mem_range.mp hi)

  have hflat_len : ∀ (idxs : List Nat), idxs.length * (d - 2) ≤ (idxs.flatMap block).length := by
    intro idxs
    induction idxs with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hbl : d - 2 ≤ (block a).length := by
        simp only [block, List.length_cons]
        have := htype2_len a
        omega
      rw [Nat.add_mul, Nat.one_mul]
      omega

  have hlen_lb : L * (d - 2) ≤ domList.length := by
    have := hflat_len (List.range L)
    simpa [domList] using this

  have hlen_ub : domList.length ≤ 2 ^ d := list_nodup_lt_length_le hdom_nodup hdom_lt
  exact Nat.le_trans hlen_lb hlen_ub

/-! ### Spread-3 Concrete Dimension Corollaries (d = 9..18) -/

theorem K_9_3_upper {c : List Nat} (hc : IsCircuitCode 9 3 c) : c.length ≤ 72 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 9) hc
  have h2 := circuitCode_even_length (by omega : 1 ≤ 3) hc
  omega

theorem K_10_3_upper {c : List Nat} (hc : IsCircuitCode 10 3 c) : c.length ≤ 128 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 10) hc
  omega

theorem K_11_3_upper {c : List Nat} (hc : IsCircuitCode 11 3 c) : c.length ≤ 226 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 11) hc
  have h2 := circuitCode_even_length (by omega : 1 ≤ 3) hc
  omega

theorem K_12_3_upper {c : List Nat} (hc : IsCircuitCode 12 3 c) : c.length ≤ 408 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 12) hc
  have h2 := circuitCode_even_length (by omega : 1 ≤ 3) hc
  omega

theorem K_13_3_upper {c : List Nat} (hc : IsCircuitCode 13 3 c) : c.length ≤ 744 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 13) hc
  have h2 := circuitCode_even_length (by omega : 1 ≤ 3) hc
  omega

theorem K_14_3_upper {c : List Nat} (hc : IsCircuitCode 14 3 c) : c.length ≤ 1364 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 14) hc
  have h2 := circuitCode_even_length (by omega : 1 ≤ 3) hc
  omega

theorem K_15_3_upper {c : List Nat} (hc : IsCircuitCode 15 3 c) : c.length ≤ 2520 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 15) hc
  have h2 := circuitCode_even_length (by omega : 1 ≤ 3) hc
  omega

theorem K_16_3_upper {c : List Nat} (hc : IsCircuitCode 16 3 c) : c.length ≤ 4680 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 16) hc
  have h2 := circuitCode_even_length (by omega : 1 ≤ 3) hc
  omega

theorem K_17_3_upper {c : List Nat} (hc : IsCircuitCode 17 3 c) : c.length ≤ 8738 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 17) hc
  have h2 := circuitCode_even_length (by omega : 1 ≤ 3) hc
  omega

theorem K_18_3_upper {c : List Nat} (hc : IsCircuitCode 18 3 c) : c.length ≤ 16384 := by
  have h1 := spread3_upper_bound (by omega : 4 ≤ 18) hc
  omega

/-! ### Part 2: Unified Cayley Square-Growth Lower Bound for Connected Domination -/

/-- Cayley adjacency on F_2^m with generator list `gens`. -/
def adjCay (gens : List Nat) (u v : Nat) : Prop :=
  (u ^^^ v) ∈ gens

theorem adjCay_symm {gens : List Nat} {u v : Nat} (h : adjCay gens u v) : adjCay gens v u := by
  unfold adjCay at *; rwa [Nat.xor_comm]

private theorem exists_crossing_edge {adj : Nat -> Nat -> Prop} {S pref : List Nat} {u x : Nat}
    (hu : u ∈ pref) (hx : x ∉ pref) (hreach : ReachableIn adj S u x) :
    ∃ a b, a ∈ pref ∧ b ∈ S ∧ b ∉ pref ∧ adj a b := by
  induction hreach with
  | refl _ => exact absurd hu hx
  | @step a b c _ hab hbc ih =>
    by_cases hb : b ∈ pref
    · exact ih hb hx
    · have hbS : b ∈ S := by
        cases hbc with
        | refl hbS => exact hbS
        | step hbS _ _ => exact hbS
      exact ⟨a, b, hu, hbS, hb, hab⟩

theorem exists_connected_order {adj : Nat -> Nat -> Prop} {S : List Nat}
    (hne : S ≠ []) (hnd : S.Nodup)
    (hconn : ∀ u ∈ S, ∀ v ∈ S, ReachableIn adj S u v) :
    ∃ ord : List Nat,
      ord.Nodup ∧
      ord.length = S.length ∧
      (∀ x, x ∈ ord <-> x ∈ S) ∧
      (∀ t (ht : t < ord.length), 1 ≤ t ->
        ∃ p, ∃ (hp : p < t), adj (ord[p]'(by omega)) (ord[t]'ht)) := by
  have hgrow : ∀ (k : Nat) (pref : List Nat),
      (S.filter (fun x => !decide (x ∈ pref))).length = k ->
      pref ≠ [] ->
      pref.Nodup ->
      (∀ x ∈ pref, x ∈ S) ->
      (∀ t (ht : t < pref.length), 1 ≤ t ->
        ∃ p, ∃ (hp : p < t), adj (pref[p]'(by omega)) (pref[t]'ht)) ->
      ∃ ord : List Nat,
        ord.Nodup ∧
        (∀ x, x ∈ ord <-> x ∈ S) ∧
        (∀ t (ht : t < ord.length), 1 ≤ t ->
          ∃ p, ∃ (hp : p < t), adj (ord[p]'(by omega)) (ord[t]'ht)) := by
    intro k
    induction k with
    | zero =>
      intro pref hrem _ hnd_p hsub_p hord_p
      refine ⟨pref, hnd_p, ?_, hord_p⟩
      intro x
      constructor
      · exact hsub_p x
      · intro hxS
        by_cases hmp : x ∈ pref
        · exact hmp
        · have hmem : x ∈ S.filter (fun y => !decide (y ∈ pref)) := by
            rw [List.mem_filter]
            exact ⟨hxS, by simp [hmp]⟩
          have hpos := List.length_pos_of_mem hmem
          omega
    | succ k ih =>
      intro pref hrem hne_p hnd_p hsub_p hord_p
      have hrem_ne : S.filter (fun y => !decide (y ∈ pref)) ≠ [] := by
        intro heq; rw [heq] at hrem; simp at hrem
      obtain ⟨x, xs, hfx⟩ := List.exists_cons_of_ne_nil hrem_ne
      have hx_mem : x ∈ S.filter (fun y => !decide (y ∈ pref)) := by rw [hfx]; simp
      have hxS : x ∈ S := (List.mem_filter.mp hx_mem).1
      have hx_np : x ∉ pref := by
        have h1 := (List.mem_filter.mp hx_mem).2
        intro hmp
        simp [hmp] at h1
      obtain ⟨v0, _, hv0⟩ := List.exists_cons_of_ne_nil hne_p
      have hv0_p : v0 ∈ pref := by rw [hv0]; simp
      have hv0_S : v0 ∈ S := hsub_p v0 hv0_p
      obtain ⟨a, b, ha_p, hb_S, hb_np, hab⟩ :=
        exists_crossing_edge hv0_p hx_np (hconn v0 hv0_S x hxS)
      let pref' := pref ++ [b]
      have hnd_p' : pref'.Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hnd_p, by simp, ?_⟩
        intro u hu v hv heq
        simp only [List.mem_singleton] at hv
        subst hv; subst heq; exact hb_np hu
      have hsub_p' : ∀ y ∈ pref', y ∈ S := by
        intro y hy
        simp only [pref', List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hsub_p y hy
        · exact hb_S
      have hord_p' : ∀ t (ht : t < pref'.length), 1 ≤ t ->
          ∃ p, ∃ (hp : p < t), adj (pref'[p]'(by omega)) (pref'[t]'ht) := by
        intro t ht ht1
        have hlen' : pref'.length = pref.length + 1 := by simp [pref']
        by_cases hlt : t < pref.length
        · obtain ⟨p, hp, hadj⟩ := hord_p t hlt ht1
          refine ⟨p, hp, ?_⟩
          simpa [pref', List.getElem_append_left (by omega : p < pref.length),
                 List.getElem_append_left hlt] using hadj
        · have hteq : t = pref.length := by omega
          subst hteq
          obtain ⟨p, hp, hap⟩ := List.getElem_of_mem ha_p
          refine ⟨p, hp, ?_⟩
          have h1 : pref'[p]'(by omega) = a := by
            simpa [pref', List.getElem_append_left hp] using hap
          have h2 : pref'[pref.length]'ht = b := by
            simp [pref']
          rw [h1, h2]; exact hab
      have hrem' : (S.filter (fun y => !decide (y ∈ pref'))).length = k := by
        have hfilt_eq : ∀ l : List Nat, l.Nodup ->
            (b ∈ l -> b ∉ pref ->
              (l.filter (fun y => !decide (y ∈ pref'))).length + 1 =
              (l.filter (fun y => !decide (y ∈ pref))).length) ∧
            (b ∉ l ->
              (l.filter (fun y => !decide (y ∈ pref'))).length =
              (l.filter (fun y => !decide (y ∈ pref))).length) := by
          intro l hnd_l
          induction l with
          | nil => simp
          | cons y ys ihl =>
            have hy_nys : y ∉ ys := (List.nodup_cons.mp hnd_l).1
            have hnd_ys : ys.Nodup := (List.nodup_cons.mp hnd_l).2
            obtain ⟨ih_in, ih_out⟩ := ihl hnd_ys
            have hmem_p' : ∀ z, z ∈ pref' <-> z ∈ pref ∨ z = b := by
              intro z; simp [pref']
            constructor
            · intro hbl hbnp
              simp only [List.filter_cons]
              by_cases hyb : y = b
              · subst hyb
                have hy_in' : y ∈ pref' := (hmem_p' y).mpr (Or.inr rfl)
                have hrec := ih_out hy_nys
                simp [hy_in', hbnp]
                omega
              · have hb_ys : b ∈ ys := by
                  simp only [List.mem_cons] at hbl
                  exact hbl.resolve_left (fun h => hyb h.symm)
                have hrec := ih_in hb_ys hbnp
                by_cases hyp : y ∈ pref
                · have hyp' : y ∈ pref' := (hmem_p' y).mpr (Or.inl hyp)
                  simp [hyp, hyp']
                  omega
                · have hyp' : y ∉ pref' := fun h => by
                    rcases (hmem_p' y).mp h with h1 | h2
                    · exact hyp h1
                    · exact hyb h2
                  simp [hyp, hyp']
                  omega
            · intro hbnl
              have hyb : y ≠ b := fun h => hbnl (by simp [h])
              have hbnys : b ∉ ys := fun h => hbnl (by simp [h])
              have hrec := ih_out hbnys
              simp only [List.filter_cons]
              by_cases hyp : y ∈ pref
              · have hyp' : y ∈ pref' := (hmem_p' y).mpr (Or.inl hyp)
                simp [hyp, hyp', hrec]
              · have hyp' : y ∉ pref' := fun h => by
                  rcases (hmem_p' y).mp h with h1 | h2
                  · exact hyp h1
                  · exact hyb h2
                simp [hyp, hyp', hrec]
        have hstep := (hfilt_eq S hnd).1 hb_S hb_np
        omega
      exact ih pref' hrem' (by simp [pref']) hnd_p' hsub_p' hord_p'
  obtain ⟨v0, _, hv0⟩ := List.exists_cons_of_ne_nil hne
  have hv0_S : v0 ∈ S := by rw [hv0]; simp
  obtain ⟨ord, hnd_o, hiff_o, hord_o⟩ :=
    hgrow (S.filter (fun x => !decide (x ∈ [v0]))).length [v0] rfl (by simp)
      (by simp) (by intro x hx; simp at hx; exact hx ▸ hv0_S)
      (by intro t ht ht1; simp at ht; omega)
  have hlen_o : ord.length = S.length := by
    have h1 := nodup_length_le_of_subset hnd_o (fun x hx => (hiff_o x).mp hx)
    have h2 := nodup_length_le_of_subset hnd (fun x hx => (hiff_o x).mpr hx)
    omega
  exact ⟨ord, hnd_o, hlen_o, hiff_o, hord_o⟩

/-- Closed neighborhood list of `v` in `Cay(F_2^m, gens)`. -/
def closedNbrList (gens : List Nat) (v : Nat) : List Nat :=
  v :: gens.map (fun g => v ^^^ g)

theorem mem_closedNbrList_iff {gens : List Nat} {v u : Nat} :
    u ∈ closedNbrList gens v <-> u = v ∨ adjCay gens u v := by
  simp only [closedNbrList, List.mem_cons, List.mem_map, adjCay]
  constructor
  · rintro (rfl | ⟨g, hg, rfl⟩)
    · left; rfl
    · right
      have h : (v ^^^ g) ^^^ v = g := by
        rw [Nat.xor_comm v g, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rwa [h]
  · rintro (rfl | h)
    · left; rfl
    · right
      refine ⟨u ^^^ v, h, ?_⟩
      rw [Nat.xor_comm v (u ^^^ v), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Unified Square-Growth Lower Bound for ANY Cayley graph `Cay(F_2^m, gens)`
    with `d = gens.length >= 3` distinct nonzero generators `< 2^m`:
    every connected dominating set `S` satisfies `2^m <= (d - 2) * S.length + 4`. -/
theorem cayley_cds_lower_bound {m : Nat} {gens S : List Nat}
    (hd : 3 ≤ gens.length)
    (_hgens_nd : gens.Nodup)
    (_hgens_pos : ∀ g ∈ gens, 0 < g ∧ g < 2 ^ m)
    (hne : S ≠ [])
    (hS_lt : ∀ v ∈ S, v < 2 ^ m)
    (hS_nd : S.Nodup)
    (hdom : ∀ u, u < 2 ^ m -> ∃ v ∈ S, u = v ∨ adjCay gens u v)
    (hconn : ∀ u ∈ S, ∀ v ∈ S, ReachableIn (adjCay gens) S u v) :
    2 ^ m ≤ (gens.length - 2) * S.length + 4 := by
  let d := gens.length
  obtain ⟨ord, hord_nd, hord_len, hord_iff, hord_conn⟩ :=
    exists_connected_order hne hS_nd hconn

  let isCov : List Nat -> Nat -> Bool := fun P u =>
    P.any (fun v => (u == v) || decide ((u ^^^ v) ∈ gens))

  have hisCov_iff : ∀ P u, isCov P u = true <-> ∃ v ∈ P, u = v ∨ adjCay gens u v := by
    intro P u
    simp only [isCov, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, adjCay]

  let covCount : List Nat -> Nat := fun P =>
    ((List.range (2 ^ m)).filter (isCov P)).length

  have hstep_add : ∀ (P : List Nat) (v : Nat),
      covCount (P ++ [v]) ≤ covCount P + ((closedNbrList gens v).filter (fun u => !isCov P u)).length := by
    intro P v
    have hcov_eq : ∀ u, isCov (P ++ [v]) u = (isCov P u || decide (u ∈ closedNbrList gens v)) := by
      intro u
      cases h : isCov (P ++ [v]) u
      · symm
        cases h1 : isCov P u
        · simp only [Bool.false_or]
          by_cases h2 : u ∈ closedNbrList gens v
          · have hm := mem_closedNbrList_iff.mp h2
            have ht : isCov (P ++ [v]) u = true := (hisCov_iff _ _).mpr ⟨v, by simp, hm⟩
            rw [h] at ht; exact Bool.noConfusion ht
          · simp [h2]
        · have ⟨w, hwP, hdom_w⟩ := (hisCov_iff _ _).mp h1
          have ht : isCov (P ++ [v]) u = true :=
            (hisCov_iff _ _).mpr ⟨w, List.mem_append_left _ hwP, hdom_w⟩
          rw [h] at ht; exact Bool.noConfusion ht
      · symm
        obtain ⟨w, hw, hdom_w⟩ := (hisCov_iff _ _).mp h
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hwP | hwv
        · have h1 : isCov P u = true := (hisCov_iff _ _).mpr ⟨w, hwP, hdom_w⟩
          simp [h1]
        · subst hwv
          have h2 : u ∈ closedNbrList gens w := mem_closedNbrList_iff.mpr hdom_w
          simp [h2]
    have h1 : covCount (P ++ [v]) ≤
        covCount P + ((List.range (2 ^ m)).filter
          (fun u => !isCov P u && decide (u ∈ closedNbrList gens v))).length := by
      show ((List.range (2 ^ m)).filter (isCov (P ++ [v]))).length ≤ _
      have hfun : (List.range (2 ^ m)).filter (isCov (P ++ [v])) =
          (List.range (2 ^ m)).filter (fun u => isCov P u || decide (u ∈ closedNbrList gens v)) := by
        congr 1; funext u; exact hcov_eq u
      rw [hfun]
      exact length_filter_le_add (isCov P) (fun u => decide (u ∈ closedNbrList gens v)) (List.range (2 ^ m))
    have h2 : ((List.range (2 ^ m)).filter
          (fun u => !isCov P u && decide (u ∈ closedNbrList gens v))).length ≤
        ((closedNbrList gens v).filter (fun u => !isCov P u)).length := by
      apply nodup_length_le_of_subset (List.nodup_range.filter _)
      intro u hu
      rw [List.mem_filter] at hu ⊢
      have hbool := Bool.and_eq_true_iff.mp hu.2
      exact ⟨of_decide_eq_true hbool.2, hbool.1⟩
    omega

  have hcn_len : ∀ v, (closedNbrList gens v).length = d + 1 := by
    intro v; simp [closedNbrList, d]

  have hfilter_drop : ∀ (P L : List Nat) (already : List Nat),
      already.Nodup ->
      (∀ x ∈ already, x ∈ L ∧ isCov P x = true) ->
      (L.filter (fun u => !isCov P u)).length + already.length ≤ L.length := by
    intro P L already hnd_a hsub_a
    have hsplit : L.length = (L.filter (isCov P)).length + (L.filter (fun u => !isCov P u)).length := by
      clear hsub_a
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases isCov P x <;> simp <;> omega
    have hle : already.length ≤ (L.filter (isCov P)).length := by
      apply nodup_length_le_of_subset hnd_a
      intro x hx
      rw [List.mem_filter]
      exact hsub_a x hx
    omega

  have hpref_bound : ∀ k, 1 ≤ k -> k ≤ ord.length ->
      covCount (ord.take k) ≤ (d - 2) * k + 4 := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have htake1 : ord.take 1 = [] ++ [ord[0]'(by omega)] := by
          cases ord with
          | nil => simp at hkle
          | cons a t => simp
        rw [htake1]
        have hstep := hstep_add [] (ord[0]'(by omega))
        have hcov0 : covCount [] = 0 := by simp [covCount, isCov]
        have hflen := List.length_filter_le (fun u => !isCov [] u) (closedNbrList gens (ord[0]'(by omega)))
        rw [hcn_len] at hflen
        omega
      · by_cases hk_eq1 : k = 1
        · subst hk_eq1
          have h0 : 0 < ord.length := by omega
          have h1 : 1 < ord.length := by omega
          obtain ⟨p, hp, hadj01⟩ := hord_conn 1 h1 (by omega)
          have hp0 : p = 0 := by omega
          subst hp0
          have htake2 : ord.take 2 = ord.take 1 ++ [ord[1]'h1] := by
            rw [List.take_succ_eq_append_getElem h1]
          rw [htake2]
          have hstep := hstep_add (ord.take 1) (ord[1]'h1)
          have hcov1 : covCount (ord.take 1) ≤ d + 1 := by
            have ht1 : ord.take 1 = [] ++ [ord[0]'h0] := by
              cases ord with
              | nil => simp at h0
              | cons a t => simp
            rw [ht1]
            have hs := hstep_add [] (ord[0]'h0)
            have hc0 : covCount [] = 0 := by simp [covCount, isCov]
            have hfl := List.length_filter_le (fun u => !isCov [] u) (closedNbrList gens (ord[0]'h0))
            rw [hcn_len] at hfl
            omega
          have hne01 : ord[0]'h0 ≠ ord[1]'h1 := fun heq => by
            have := nodup_getElem_inj hord_nd h0 h1 heq; omega
          have hv0_mem : ord[0]'h0 ∈ ord.take 1 := by
            cases ord with
            | nil => simp at h0
            | cons a t => simp
          have halready : ((closedNbrList gens (ord[1]'h1)).filter (fun u => !isCov (ord.take 1) u)).length + 2 ≤ d + 1 := by
            have h := hfilter_drop (ord.take 1) (closedNbrList gens (ord[1]'h1)) [ord[0]'h0, ord[1]'h1]
              (by simp [hne01])
              (by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact ⟨mem_closedNbrList_iff.mpr (Or.inr hadj01),
                         (hisCov_iff _ _).mpr ⟨ord[0]'h0, hv0_mem, Or.inl rfl⟩⟩
                · exact ⟨mem_closedNbrList_iff.mpr (Or.inl rfl),
                         (hisCov_iff _ _).mpr ⟨ord[0]'h0, hv0_mem, Or.inr (adjCay_symm hadj01)⟩⟩)
            rw [hcn_len] at h
            simpa using h
          omega
        · have hk2 : 2 ≤ k := by omega
          have hih := ih (by omega) (by omega)
          have hk_lt : k < ord.length := by omega
          have htake_succ : ord.take (k + 1) = ord.take k ++ [ord[k]'hk_lt] :=
            List.take_succ_eq_append_getElem hk_lt
          rw [htake_succ]
          have hstep := hstep_add (ord.take k) (ord[k]'hk_lt)
          obtain ⟨p, hp_lt, hadj_py⟩ := hord_conn k hk_lt (by omega)
          have hex_q : ∃ q, ∃ (hq : q < k), q ≠ p ∧ adjCay gens (ord[q]'(by omega)) (ord[p]'(by omega)) := by
            by_cases hp0 : p = 0
            · subst hp0
              obtain ⟨r, hr, hadj_r1⟩ := hord_conn 1 (by omega) (by omega)
              have hr0 : r = 0 := by omega
              subst hr0
              exact ⟨1, by omega, by omega, adjCay_symm hadj_r1⟩
            · obtain ⟨q, hq, hadj_qp⟩ := hord_conn p (by omega) (by omega)
              exact ⟨q, by omega, by omega, hadj_qp⟩
          obtain ⟨q, hq_lt, hqp, hadj_qp⟩ := hex_q
          let x := ord[q]'(by omega)
          let y := ord[p]'(by omega)
          let v := ord[k]'hk_lt
          let w := x ^^^ y ^^^ v
          have hxy : adjCay gens x y := hadj_qp
          have hyv : adjCay gens y v := hadj_py
          have h_get_mem_take : ∀ i (hi : i < k), ord[i]'(by omega) ∈ ord.take k := by
            intro i hi
            have hlt_t : i < (ord.take k).length := by simp [List.length_take]; omega
            have hget : (ord.take k)[i]'hlt_t = ord[i]'(by omega) := List.getElem_take
            rw [← hget]
            exact List.getElem_mem hlt_t
          have hx_in : x ∈ ord.take k := h_get_mem_take q hq_lt
          have hy_in : y ∈ ord.take k := h_get_mem_take p hp_lt
          have hxv : x ≠ v := fun heq => by
            have := nodup_getElem_inj hord_nd (by omega) hk_lt heq; omega
          have hyv_ne : y ≠ v := fun heq => by
            have := nodup_getElem_inj hord_nd (by omega) hk_lt heq; omega
          have hxy_ne : x ≠ y := fun heq => by
            have := nodup_getElem_inj hord_nd (by omega) (by omega) heq; omega
          have hwv : adjCay gens w v := by
            unfold adjCay
            have h : w ^^^ v = x ^^^ y := by
              show (x ^^^ y ^^^ v) ^^^ v = x ^^^ y
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            rw [h]; exact hxy
          have hwx : adjCay gens w x := by
            unfold adjCay
            have h : w ^^^ x = y ^^^ v := by
              show (x ^^^ y ^^^ v) ^^^ x = y ^^^ v
              rw [Nat.xor_assoc, Nat.xor_comm v x, ← Nat.xor_assoc,
                  Nat.xor_comm x y, Nat.xor_assoc y x x, Nat.xor_self, Nat.xor_zero]
            rw [h]; exact hyv
          have hvw_ne : v ≠ w := by
            intro heq
            have h0 : x ^^^ y = 0 := by
              have h1 : w ^^^ v = x ^^^ y := by
                show (x ^^^ y ^^^ v) ^^^ v = x ^^^ y
                rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
              rw [← heq, Nat.xor_self] at h1
              exact h1.symm
            exact hxy_ne (xor_eq_zero_imp h0)
          have hyw_ne : y ≠ w := by
            intro heq
            have h0 : x ^^^ v = 0 := by
              have h1 : w ^^^ y = x ^^^ v := by
                show (x ^^^ y ^^^ v) ^^^ y = x ^^^ v
                rw [Nat.xor_assoc, Nat.xor_comm v y, ← Nat.xor_assoc,
                    Nat.xor_assoc x y y, Nat.xor_self, Nat.xor_zero]
              rw [← heq, Nat.xor_self] at h1
              exact h1.symm
            exact hxv (xor_eq_zero_imp h0)
          have halready : ((closedNbrList gens v).filter (fun u => !isCov (ord.take k) u)).length + 3 ≤ d + 1 := by
            have h := hfilter_drop (ord.take k) (closedNbrList gens v) [v, y, w]
              (by simp [hyv_ne.symm, hvw_ne, hyw_ne])
              (by
                intro u hu
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl | rfl
                · exact ⟨mem_closedNbrList_iff.mpr (Or.inl rfl),
                         (hisCov_iff _ _).mpr ⟨y, hy_in, Or.inr (adjCay_symm hyv)⟩⟩
                · exact ⟨mem_closedNbrList_iff.mpr (Or.inr hyv),
                         (hisCov_iff _ _).mpr ⟨y, hy_in, Or.inl rfl⟩⟩
                · exact ⟨mem_closedNbrList_iff.mpr (Or.inr hwv),
                         (hisCov_iff _ _).mpr ⟨x, hx_in, Or.inr hwx⟩⟩)
            rw [hcn_len] at h
            simpa using h
          have hmul : (d - 2) * (k + 1) = (d - 2) * k + (d - 2) := Nat.mul_succ (d - 2) k
          dsimp only [v] at halready
          omega

  have hord_pos : 1 ≤ ord.length := by
    rw [hord_len]
    cases S with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hfinal := hpref_bound ord.length hord_pos (Nat.le_refl _)
  rw [List.take_length] at hfinal
  have hall_cov : covCount ord = 2 ^ m := by
    show ((List.range (2 ^ m)).filter (isCov ord)).length = 2 ^ m
    apply length_filter_range_eq_of_forall
    intro u hu
    obtain ⟨v, hvS, hdom_v⟩ := hdom u hu
    exact (hisCov_iff ord u).mpr ⟨v, (hord_iff v).mpr hvS, hdom_v⟩
  rw [hall_cov, hord_len] at hfinal
  exact hfinal

/-! ### Instantiation to Q_d and FQ_d -/

/-- Square-growth connected domination lower bound for `Q_d` (`d >= 3`):
    `2 ^ d <= (d - 2) * S.length + 4`. -/
theorem cds_Q_lower_bound {d : Nat} {S : List Nat} (hd : 3 ≤ d) (hS : IsCDS_Q d S) :
    2 ^ d ≤ (d - 2) * S.length + 4 := by
  let gens : List Nat := (List.range d).map (fun b => 2 ^ b)
  have hgens_len : gens.length = d := by simp [gens]
  have hgens_nd : gens.Nodup :=
    nodup_map_of_inj (fun _ _ h => two_pow_inj h) List.nodup_range
  have hgens_pos : ∀ g ∈ gens, 0 < g ∧ g < 2 ^ d := by
    intro g hg
    simp only [gens, List.mem_map, List.mem_range] at hg
    obtain ⟨b, hb, rfl⟩ := hg
    exact ⟨Nat.two_pow_pos b, Nat.pow_lt_pow_right (by omega) hb⟩
  have hadj_iff : ∀ u v, u < 2 ^ d -> v < 2 ^ d -> (adjQ d u v <-> adjCay gens u v) := by
    intro u v hu hv
    unfold adjQ adjCay hammingDist
    rw [popcount_eq_one_iff (Nat.xor_lt_two_pow hu hv)]
    simp only [gens, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨b, hb, h⟩; exact ⟨b, hb, h.symm⟩
    · rintro ⟨b, hb, h⟩; exact ⟨b, hb, h.symm⟩
  have hreach_cay : ∀ u v, ReachableIn (adjQ d) S u v -> ReachableIn (adjCay gens) S u v := by
    intro u v hr
    induction hr with
    | refl hu => exact ReachableIn.refl hu
    | @step a b c ha hab hbc ih =>
      have hb : b ∈ S := by
        cases hbc with
        | refl hb => exact hb
        | step hb _ _ => exact hb
      exact ReachableIn.step ha ((hadj_iff a b (hS.in_bounds a ha) (hS.in_bounds b hb)).mp hab) ih
  have h := cayley_cds_lower_bound (m := d) (gens := gens) (S := S)
    (by omega) hgens_nd hgens_pos hS.nonempty hS.in_bounds hS.nodup
    (fun u hu => by
      obtain ⟨v, hvS, hdom_v⟩ := hS.dominating u hu
      refine ⟨v, hvS, ?_⟩
      rcases hdom_v with rfl | hadj
      · left; rfl
      · right; exact (hadj_iff u v hu (hS.in_bounds v hvS)).mp hadj)
    (fun u hu v hv => hreach_cay u v (hS.connected u hu v hv))
  simpa [hgens_len] using h

/-- Square-growth connected domination lower bound for `FQ_d` (`d >= 4`):
    `2 ^ (d - 1) <= (d - 2) * S.length + 4`. -/
theorem cds_FQ_lower_bound {d : Nat} {S : List Nat} (hd : 4 ≤ d) (hS : IsCDS_FQ d S) :
    2 ^ (d - 1) ≤ (d - 2) * S.length + 4 := by
  let gens : List Nat := (2 ^ (d - 1) - 1) :: (List.range (d - 1)).map (fun b => 2 ^ b)
  have hgens_len : gens.length = d := by simp [gens]; omega
  have hgens_nd : gens.Nodup := by
    simp only [gens, List.nodup_cons]
    constructor
    · intro hm
      simp only [List.mem_map, List.mem_range] at hm
      obtain ⟨b, hb, hEq⟩ := hm
      have hp1 : popcount (d - 1) (2 ^ b) = 1 := popcount_two_pow hb
      have hp2 : popcount (d - 1) (2 ^ (d - 1) - 1) = d - 1 := popcount_two_pow_sub_one (d - 1)
      rw [hEq] at hp1
      omega
    · exact nodup_map_of_inj (fun _ _ h => two_pow_inj h) List.nodup_range
  have hgens_pos : ∀ g ∈ gens, 0 < g ∧ g < 2 ^ (d - 1) := by
    intro g hg
    simp only [gens, List.mem_cons, List.mem_map, List.mem_range] at hg
    rcases hg with rfl | ⟨b, hb, rfl⟩
    · have hpow : 2 ≤ 2 ^ (d - 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ d - 1)
        simpa using this
      omega
    · exact ⟨Nat.two_pow_pos b, Nat.pow_lt_pow_right (by omega) hb⟩
  have hadj_iff : ∀ u v, u < 2 ^ (d - 1) -> v < 2 ^ (d - 1) ->
      (adjFQ d u v <-> adjCay gens u v) := by
    intro u v hu hv
    unfold adjFQ adjCay hammingDist
    rw [popcount_eq_one_iff (Nat.xor_lt_two_pow hu hv),
        popcount_eq_d_iff (Nat.xor_lt_two_pow hu hv)]
    simp only [gens, List.mem_cons, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨b, hb, h⟩ | h)
      · right; exact ⟨b, hb, h.symm⟩
      · left; exact h
    · rintro (h | ⟨b, hb, h⟩)
      · right; exact h
      · left; exact ⟨b, hb, h.symm⟩
  have hreach_cay : ∀ u v, ReachableIn (adjFQ d) S u v -> ReachableIn (adjCay gens) S u v := by
    intro u v hr
    induction hr with
    | refl hu => exact ReachableIn.refl hu
    | @step a b c ha hab hbc ih =>
      have hb : b ∈ S := by
        cases hbc with
        | refl hb => exact hb
        | step hb _ _ => exact hb
      exact ReachableIn.step ha ((hadj_iff a b (hS.in_bounds a ha) (hS.in_bounds b hb)).mp hab) ih
  have h := cayley_cds_lower_bound (m := d - 1) (gens := gens) (S := S)
    (by omega) hgens_nd hgens_pos hS.nonempty hS.in_bounds hS.nodup
    (fun u hu => by
      obtain ⟨v, hvS, hdom_v⟩ := hS.dominating u hu
      refine ⟨v, hvS, ?_⟩
      rcases hdom_v with rfl | hadj
      · left; rfl
      · right; exact (hadj_iff u v hu (hS.in_bounds v hvS)).mp hadj)
    (fun u hu v hv => hreach_cay u v (hS.connected u hu v hv))
  simpa [hgens_len] using h

/-! ### Connected Domination Concrete Corollaries -/

theorem gamma_c_Q8_lower {S : List Nat} (hS : IsCDS_Q 8 S) : 42 ≤ S.length := by
  have h := cds_Q_lower_bound (by omega : 3 ≤ 8) hS
  omega

theorem gamma_c_Q9_lower {S : List Nat} (hS : IsCDS_Q 9 S) : 73 ≤ S.length := by
  have h := cds_Q_lower_bound (by omega : 3 ≤ 9) hS
  omega

theorem gamma_c_Q10_lower {S : List Nat} (hS : IsCDS_Q 10 S) : 128 ≤ S.length := by
  have h := cds_Q_lower_bound (by omega : 3 ≤ 10) hS
  omega

theorem gamma_c_FQ9_lower {S : List Nat} (hS : IsCDS_FQ 9 S) : 36 ≤ S.length := by
  have h := cds_FQ_lower_bound (by omega : 4 ≤ 9) hS
  omega

theorem gamma_c_FQ10_lower {S : List Nat} (hS : IsCDS_FQ 10 S) : 64 ≤ S.length := by
  have h := cds_FQ_lower_bound (by omega : 4 ≤ 10) hS
  omega

end CircuitCodes
