-- CircuitCodes/Certificates.lean
-- Sound pure-kernel certificate checkers (0 sorry, 0 native_decide, standard axioms only)
-- and exact pure-kernel (rfl) instantiations for:
--   - K(10, 3) = 128 exact (K_10_3_witness, K_10_3_exact; C_128 witness from Lyle 2026,
--     doi:10.5281/zenodo.25790523)
--   - K(11, 3) >= 192 (two realizations: K_11_3_witness, K_11_3_witness_alt;
--     non-isomorphism is established separately in REPORT.md)
--   - K(12, 3) >= 312 (K_12_3_witness via O(L * d^2) bitmask spread-3 checker)
--   - K(13, 3) >= 512 (K_13_3_witness via O(L * d^2) bitmask spread-3 checker)
--   - gamma_c(Q_10) = 128 exact (gamma_c_Q10_exact) and five CDS upper-bound witnesses
--     from Lyle (2026, doi:10.5281/zenodo.25790523):
--     gamma_c(Q_8) <= 46, gamma_c(Q_9) <= 79, gamma_c(FQ_9) <= 40, gamma_c(FQ_10) <= 72.

import CircuitCodes.Defs
import CircuitCodes.Bounds
import CircuitCodes.WitnessData

namespace CircuitCodes

/-! ### Fast Bit-Shift Popcount and Equivalence to `popcount` -/

/-- Fast LSB-first popcount of the lowest `d` bits of `x` (fast in the Lean 4 kernel). -/
def fastPopcount : Nat -> Nat -> Nat
  | 0, _ => 0
  | d + 1, x => (x &&& 1) + fastPopcount d (x >>> 1)

theorem land_one_eq_testBit_zero (x : Nat) :
    (x &&& 1) = if x.testBit 0 then 1 else 0 := by
  have hmod : x &&& 1 = x % 2 := by
    rw [Nat.and_one_is_mod]
  rw [hmod, Nat.testBit_zero]
  by_cases h : x % 2 = 1
  · simp [h]
  · have h0 : x % 2 = 0 := by omega
    simp [h0]

theorem fastPopcount_succ_msb (d x : Nat) :
    fastPopcount (d + 1) x = (if x.testBit d then 1 else 0) + fastPopcount d x := by
  induction d generalizing x with
  | zero =>
    show (x &&& 1) + 0 = (if x.testBit 0 then 1 else 0) + 0
    rw [land_one_eq_testBit_zero]
  | succ d ih =>
    show (x &&& 1) + fastPopcount (d + 1) (x >>> 1) =
         (if x.testBit (d + 1) then 1 else 0) + ((x &&& 1) + fastPopcount d (x >>> 1))
    rw [ih (x >>> 1)]
    have htb : (x >>> 1).testBit d = x.testBit (d + 1) := by
      rw [Nat.testBit_shiftRight, Nat.add_comm]
    rw [htb]
    omega

theorem fastPopcount_eq_popcount (d x : Nat) : fastPopcount d x = popcount d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fastPopcount_succ_msb, ih]
    rfl

/-! ### Pure-Kernel Circuit Code Checker and Soundness Proof -/

def checkAllLt (bound : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => decide (x < bound) && checkAllLt bound xs

theorem checkAllLt_sound {bound : Nat} {l : List Nat} (h : checkAllLt bound l = true) :
    ∀ x ∈ l, x < bound := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [checkAllLt, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact h.1
    · exact ih h.2 x hxt

def checkAdjChain (d : Nat) : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (fastPopcount d (a ^^^ b) == 1) && checkAdjChain d (b :: rest)

theorem checkAdjChain_sound {d : Nat} {l : List Nat} (h : checkAdjChain d l = true) :
    ∀ i (hi : i + 1 < l.length), adjQ d (l[i]'(by omega)) (l[i + 1]'hi) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    cases t with
    | nil => intro i hi; simp at hi
    | cons b rest =>
      simp only [checkAdjChain, Bool.and_eq_true, beq_iff_eq] at h
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        unfold adjQ hammingDist
        rw [← fastPopcount_eq_popcount]
        exact h.1
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact ih h.2 i (by simpa using hi)

def checkStepAdj (d : Nat) : List Nat -> Bool
  | [] => false
  | v0 :: rest =>
    checkAdjChain d (v0 :: rest) &&
    (fastPopcount d ((v0 :: rest).getLast (by simp) ^^^ v0) == 1)

theorem checkStepAdj_sound {d : Nat} {c : List Nat} (h : checkStepAdj d c = true) :
    ∀ i (hi : i < c.length),
      adjQ d (c[i]'hi) (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
  cases c with
  | nil => simp [checkStepAdj] at h
  | cons v0 rest =>
    simp only [checkStepAdj, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    by_cases hlast : i + 1 < (v0 :: rest).length
    · have hmod : (i + 1) % (v0 :: rest).length = i + 1 := Nat.mod_eq_of_lt hlast
      have h1 := checkAdjChain_sound h.1 i hlast
      have hget : (v0 :: rest)[(i + 1) % (v0 :: rest).length]'(Nat.mod_lt _ (by omega)) =
                  (v0 :: rest)[i + 1]'hlast := by
        congr 1
      rw [hget]
      exact h1
    · have hieq : i + 1 = (v0 :: rest).length := by omega
      have hmod : (i + 1) % (v0 :: rest).length = 0 := by rw [hieq, Nat.mod_self]
      have hget_last : (v0 :: rest)[i]'hi = (v0 :: rest).getLast (by simp) := by
        rw [List.getLast_eq_getElem]
        congr 1; omega
      have hget0 : (v0 :: rest)[(i + 1) % (v0 :: rest).length]'(Nat.mod_lt _ (by omega)) = v0 := by
        have h2 : (v0 :: rest)[(i + 1) % (v0 :: rest).length]'(Nat.mod_lt _ (by omega)) =
                  (v0 :: rest)[0]'(by simp) := by
          congr 1
        rw [h2]; rfl
      rw [hget_last, hget0]
      unfold adjQ hammingDist
      rw [← fastPopcount_eq_popcount]
      exact h.2

/-- Tail-recursive O(L^2) pairwise distinctness + spread checker (zero list indexing). -/
def checkPairsFrom (d s L i vi : Nat) : Nat -> List Nat -> Bool
  | _, [] => true
  | j, vj :: rest =>
    let diff := j - i
    let dc := if diff ≤ L - diff then diff else L - diff
    let req := if dc ≤ s then dc else s
    (vi != vj) && decide (req ≤ fastPopcount d (vi ^^^ vj)) &&
      checkPairsFrom d s L i vi (j + 1) rest

theorem checkPairsFrom_sound {d s L i vi : Nat} :
    ∀ (j0 : Nat) (l : List Nat),
      checkPairsFrom d s L i vi j0 l = true ->
      i < j0 ->
      ∀ k (hk : k < l.length),
        vi ≠ l[k]'hk ∧
        Nat.min (cyclicDist L i (j0 + k)) s ≤ hammingDist d vi (l[k]'hk) := by
  intro j0 l
  induction l generalizing j0 with
  | nil => intro _ _ k hk; simp at hk
  | cons vj rest ih =>
    intro h hlt k hk
    simp only [checkPairsFrom, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      refine ⟨h.1.1, ?_⟩
      unfold cyclicDist hammingDist
      have hle : i ≤ j0 := by omega
      simp only [hle, ↓reduceIte, Nat.min_def]
      rw [← fastPopcount_eq_popcount]
      exact h.1.2
    | succ k =>
      simp only [List.getElem_cons_succ]
      have hrec := ih (j0 + 1) h.2 (by omega) k (by simpa using hk)
      have hadd : j0 + 1 + k = j0 + (k + 1) := by omega
      rwa [hadd] at hrec

def checkAllPairs (d s L : Nat) : Nat -> List Nat -> Bool
  | _, [] => true
  | i, vi :: rest =>
    checkPairsFrom d s L i vi (i + 1) rest && checkAllPairs d s L (i + 1) rest

theorem checkAllPairs_sound {d s L : Nat} :
    ∀ (i0 : Nat) (l : List Nat),
      checkAllPairs d s L i0 l = true ->
      ∀ a b (ha : a < l.length) (hb : b < l.length), a < b ->
        l[a]'ha ≠ l[b]'hb ∧
        Nat.min (cyclicDist L (i0 + a) (i0 + b)) s ≤ hammingDist d (l[a]'ha) (l[b]'hb) := by
  intro i0 l
  induction l generalizing i0 with
  | nil => intro _ a _ ha; simp at ha
  | cons vi rest ih =>
    intro h a b ha hb hab
    simp only [checkAllPairs, Bool.and_eq_true] at h
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
        have h1 := checkPairsFrom_sound (i0 + 1) rest h.1 (by omega) b (by simpa using hb)
        have hadd : i0 + 1 + b = i0 + (b + 1) := by omega
        rwa [hadd] at h1
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.getElem_cons_succ]
        have h1 := ih (i0 + 1) h.2 a b (by simpa using ha) (by simpa using hb) (by omega)
        have ha1 : i0 + 1 + a = i0 + (a + 1) := by omega
        have hb1 : i0 + 1 + b = i0 + (b + 1) := by omega
        rwa [ha1, hb1] at h1

/-- Complete computable boolean certificate checker for spread-`s` circuit codes in `Q_d`. -/
def checkCircuitCode (d s : Nat) (c : List Nat) : Bool :=
  let L := c.length
  decide (2 * s ≤ L) &&
  checkAllLt (2 ^ d) c &&
  checkStepAdj d c &&
  checkAllPairs d s L 0 c

/-- Soundness theorem for `checkCircuitCode`: passing the checker implies `IsCircuitCode d s c`. -/
theorem checkCircuitCode_sound {d s : Nat} {c : List Nat} (h : checkCircuitCode d s c = true) :
    IsCircuitCode d s c := by
  simp only [checkCircuitCode, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlen, hlt⟩, hadj⟩, hpairs⟩
  have hall := checkAllPairs_sound 0 c hpairs
  refine ⟨hlen, ?_, ?_, checkStepAdj_sound hadj, ?_⟩
  · intro i hi
    exact checkAllLt_sound hlt c[i] (List.getElem_mem hi)
  · intro i j hi hj hne
    by_cases hlt_ij : i < j
    · exact (hall i j hi hj hlt_ij).1
    · have hlt_ji : j < i := by omega
      exact (hall j i hj hi hlt_ji).1.symm
  · intro i j hi hj
    by_cases heq : i = j
    · subst heq
      have hcd0 : cyclicDist c.length i i = 0 := by unfold cyclicDist; simp
      rw [hcd0]; simp
    · by_cases hlt_ij : i < j
      · simpa using (hall i j hi hj hlt_ij).2
      · have hlt_ji : j < i := by omega
        have h2 := (hall j i hj hi hlt_ji).2
        simp only [Nat.zero_add] at h2
        rw [cyclicDist_symm, hammingDist_comm]
        exact h2

/-! ### Bitmask Helpers for O(|S|*d) Pure-Kernel CDS Verification -/

theorem testBit_shiftLeft_one (k u : Nat) :
    (1 <<< k).testBit u = decide (k = u) := by
  have h1 : 1 <<< k = 2 ^ k := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1, Nat.testBit_two_pow]

theorem testBit_or_shiftLeft_one (mask k u : Nat) :
    (mask ||| (1 <<< k)).testBit u = (mask.testBit u || decide (k = u)) := by
  rw [Nat.testBit_or, testBit_shiftLeft_one]

/-- Single-pass O(|S|) checker verifying in-bounds, Nodup, and BFS parent-edge connectivity. -/
def checkVertsParents (bound : Nat) (adjBool : Nat -> Nat -> Bool) :
    Nat -> List (Nat × Nat) -> Bool
  | _, [] => true
  | seenMask, (v, p) :: rest =>
    decide (v < bound) &&
    !(seenMask.testBit v) &&
    seenMask.testBit p &&
    adjBool p v &&
    checkVertsParents bound adjBool (seenMask ||| (1 <<< v)) rest

theorem checkVertsParents_sound {bound : Nat} {adjBool : Nat -> Nat -> Bool}
    {adj : Nat -> Nat -> Prop}
    (hadj_ok : ∀ a b, adjBool a b = true -> adj a b)
    (S_full : List Nat) (v0 : Nat) :
    ∀ (rest : List (Nat × Nat)) (pref : List Nat) (seenMask : Nat),
      checkVertsParents bound adjBool seenMask rest = true ->
      (∀ x, seenMask.testBit x = true <-> x ∈ pref) ->
      (∀ x ∈ pref, x ∈ S_full) ->
      (∀ x ∈ rest.map Prod.fst, x ∈ S_full) ->
      pref.Nodup ->
      (∀ x ∈ pref, x < bound) ->
      (∀ x ∈ pref, ReachableIn adj S_full v0 x) ->
      (∀ x ∈ rest.map Prod.fst, x < bound) ∧
      (pref ++ rest.map Prod.fst).Nodup ∧
      (∀ x ∈ rest.map Prod.fst, ReachableIn adj S_full v0 x) := by
  intro rest
  induction rest with
  | nil =>
    intro pref seenMask _ _ _ _ hnd _ _
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; simp at hx
    · simpa using hnd
    · intro x hx; simp at hx
  | cons vp ts ih =>
    rcases vp with ⟨v, p⟩
    intro pref seenMask hchk hmask hpref_sub hrest_sub hnd_pref hlt_pref hreach_pref
    simp only [checkVertsParents, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨hv_lt, hv_not_seen⟩, hp_seen⟩, hpv_adj⟩, hts⟩
    have hv_np : v ∉ pref := fun h => by
      have := (hmask v).mpr h; rw [hv_not_seen] at this; exact Bool.noConfusion this
    have hp_in : p ∈ pref := (hmask p).mp hp_seen
    have hp_reach : ReachableIn adj S_full v0 p := hreach_pref p hp_in
    have hv_S : v ∈ S_full := hrest_sub v (by simp)
    have hp_S : p ∈ S_full := hpref_sub p hp_in
    have hv_reach : ReachableIn adj S_full v0 v :=
      hp_reach.trans (ReachableIn.step hp_S (hadj_ok p v hpv_adj) (ReachableIn.refl hv_S))
    let pref' := pref ++ [v]
    have hmask' : ∀ x, (seenMask ||| (1 <<< v)).testBit x = true <-> x ∈ pref' := by
      intro x
      rw [testBit_or_shiftLeft_one]
      simp only [Bool.or_eq_true, decide_eq_true_eq, hmask, pref', List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | rfl); exact Or.inl h; exact Or.inr rfl
      · rintro (h | rfl); exact Or.inl h; exact Or.inr rfl
    have hnd_pref' : pref'.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hnd_pref, by simp, ?_⟩
      intro a ha b hb heq
      simp only [List.mem_singleton] at hb
      subst hb; subst heq; exact hv_np ha
    have hpref'_sub : ∀ x ∈ pref', x ∈ S_full := by
      intro x hx
      simp only [pref', List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hpref_sub x h
      · exact hv_S
    have hts_sub : ∀ x ∈ ts.map Prod.fst, x ∈ S_full := by
      intro x hx; exact hrest_sub x (by simp [hx])
    have hlt_pref' : ∀ x ∈ pref', x < bound := by
      intro x hx
      simp only [pref', List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hlt_pref x h
      · exact hv_lt
    have hreach_pref' : ∀ x ∈ pref', ReachableIn adj S_full v0 x := by
      intro x hx
      simp only [pref', List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hreach_pref x h
      · exact hv_reach
    obtain ⟨hlt_ts, hnd_all, hreach_ts⟩ :=
      ih pref' (seenMask ||| (1 <<< v)) hts hmask' hpref'_sub hts_sub hnd_pref' hlt_pref' hreach_pref'
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact hv_lt
      · exact hlt_ts x hxt
    · simpa [pref', List.append_assoc] using hnd_all
    · intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact hv_reach
      · exact hreach_ts x hxt

/-! ### Bitmask Domination Checkers for Q_d and FQ_d -/

/-- Add `v` and all its `d` hypercube neighbors `v ^^^ (1 <<< b)` to `mask`. -/
def addBallQ (d v : Nat) : Nat -> Nat -> Nat
  | 0, mask => mask ||| (1 <<< v)
  | b + 1, mask => addBallQ d v b (mask ||| (1 <<< (v ^^^ (1 <<< b))))

theorem testBit_addBallQ (d v : Nat) :
    ∀ (k mask u : Nat), k ≤ d ->
      (addBallQ d v k mask).testBit u = true ->
      mask.testBit u = true ∨ u = v ∨ adjQ d u v := by
  intro k
  induction k with
  | zero =>
    intro mask u _ h
    simp only [addBallQ, testBit_or_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hm | rfl
    · left; exact hm
    · right; left; rfl
  | succ k ih =>
    intro mask u hk h
    simp only [addBallQ] at h
    rcases ih (mask ||| (1 <<< (v ^^^ (1 <<< k)))) u (by omega) h with hm | h1 | h2
    · rw [testBit_or_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with hm0 | rfl
      · left; exact hm0
      · right; right
        unfold adjQ hammingDist
        have hshift : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [hshift, Nat.xor_comm v (2 ^ k), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        exact popcount_two_pow (by omega)
    · right; left; exact h1
    · right; right; exact h2

def coverMaskQ (d : Nat) : Nat -> List Nat -> Nat
  | mask, [] => mask
  | mask, v :: vs => coverMaskQ d (addBallQ d v d mask) vs

theorem testBit_coverMaskQ (d : Nat) :
    ∀ (S : List Nat) (mask u : Nat),
      (coverMaskQ d mask S).testBit u = true ->
      mask.testBit u = true ∨ ∃ v ∈ S, u = v ∨ adjQ d u v := by
  intro S
  induction S with
  | nil => intro mask u h; left; exact h
  | cons v vs ih =>
    intro mask u h
    rcases ih (addBallQ d v d mask) u h with hm | ⟨w, hw, hdom⟩
    · rcases testBit_addBallQ d v d mask u (Nat.le_refl _) hm with hm0 | h1 | h2
      · left; exact hm0
      · right; exact ⟨v, by simp, Or.inl h1⟩
      · right; exact ⟨v, by simp, Or.inr h2⟩
    · right; exact ⟨w, by simp [hw], hdom⟩

/-- Complete O(|S| * d) pure-kernel checker for connected dominating sets in `Q_d`. -/
def checkCDS_Q (d : Nat) (vp : List (Nat × Nat)) : Bool :=
  match vp with
  | [] => false
  | (v0, _) :: rest =>
    let bound := 2 ^ d
    let S := vp.map Prod.fst
    decide (v0 < bound) &&
    checkVertsParents bound (fun a b => fastPopcount d (a ^^^ b) == 1) (1 <<< v0) rest &&
    (coverMaskQ d 0 S == (1 <<< bound) - 1)

theorem checkCDS_Q_sound {d : Nat} {vp : List (Nat × Nat)} (h : checkCDS_Q d vp = true) :
    IsCDS_Q d (vp.map Prod.fst) := by
  cases vp with
  | nil => simp [checkCDS_Q] at h
  | cons h0 rest =>
    rcases h0 with ⟨v0, p0⟩
    simp only [checkCDS_Q, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hv0_lt, hvp⟩, hcov⟩
    let S := ((v0, p0) :: rest).map Prod.fst
    have hS_eq : S = v0 :: rest.map Prod.fst := rfl
    have hadj_ok : ∀ a b, (fastPopcount d (a ^^^ b) == 1) = true -> adjQ d a b := by
      intro a b hab
      rw [beq_iff_eq, fastPopcount_eq_popcount] at hab
      exact hab
    have hmask0 : ∀ x, (1 <<< v0).testBit x = true <-> x ∈ [v0] := by
      intro x
      rw [testBit_shiftLeft_one]
      simp [eq_comm]
    obtain ⟨hlt_rest, hnd_all, hreach_rest⟩ :=
      checkVertsParents_sound hadj_ok S v0 rest [v0] (1 <<< v0) hvp hmask0
        (by intro x hx; simp at hx; subst hx; simp [S])
        (by intro x hx; simp [S, hx])
        (by simp)
        (by intro x hx; simp at hx; exact hx ▸ hv0_lt)
        (by intro x hx; simp at hx; subst hx; exact ReachableIn.refl (by simp [S]))
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hvr
      · exact hv0_lt
      · exact hlt_rest v hvr
    · simpa using hnd_all
    · intro u hu
      have htb_full : ((1 <<< (2 ^ d)) - 1).testBit u = true := by
        have h1 : 1 <<< (2 ^ d) = 2 ^ (2 ^ d) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [h1, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hu
      rw [← hcov] at htb_full
      rcases testBit_coverMaskQ d S 0 u htb_full with h0 | hdom
      · simp at h0
      · exact hdom
    · intro u hu v hv
      have hreach_from_v0 : ∀ x ∈ S, ReachableIn (adjQ d) S v0 x := by
        intro x hx
        simp only [S, List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact ReachableIn.refl (by simp [S])
        · exact hreach_rest x hxr
      exact (ReachableIn.symm (fun _ _ => adjQ_symm) (hreach_from_v0 u hu)).trans
        (hreach_from_v0 v hv)

/-! ### Bitmask Domination Checker for Folded Cube FQ_d -/

/-- Add `v`, its `(d - 1)` cube neighbors, and its antipodal neighbor `v ^^^ (2^(d-1) - 1)` to `mask`. -/
def addBallFQ (d v : Nat) (mask : Nat) : Nat :=
  let m := d - 1
  let m1 := addBallQ m v m mask
  m1 ||| (1 <<< (v ^^^ ((1 <<< m) - 1)))

theorem testBit_addBallFQ (d v mask u : Nat) :
    (addBallFQ d v mask).testBit u = true ->
    mask.testBit u = true ∨ u = v ∨ adjFQ d u v := by
  intro h
  simp only [addBallFQ, testBit_or_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | rfl
  · rcases testBit_addBallQ (d - 1) v (d - 1) mask u (Nat.le_refl _) h1 with hm | heq | hadj
    · left; exact hm
    · right; left; exact heq
    · right; right; exact Or.inl hadj
  · right; right; right
    unfold hammingDist
    have hshift : 1 <<< (d - 1) = 2 ^ (d - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hshift, Nat.xor_comm v (2 ^ (d - 1) - 1), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact popcount_two_pow_sub_one (d - 1)

def coverMaskFQ (d : Nat) : Nat -> List Nat -> Nat
  | mask, [] => mask
  | mask, v :: vs => coverMaskFQ d (addBallFQ d v mask) vs

theorem testBit_coverMaskFQ (d : Nat) :
    ∀ (S : List Nat) (mask u : Nat),
      (coverMaskFQ d mask S).testBit u = true ->
      mask.testBit u = true ∨ ∃ v ∈ S, u = v ∨ adjFQ d u v := by
  intro S
  induction S with
  | nil => intro mask u h; left; exact h
  | cons v vs ih =>
    intro mask u h
    rcases ih (addBallFQ d v mask) u h with hm | ⟨w, hw, hdom⟩
    · rcases testBit_addBallFQ d v mask u hm with hm0 | h1 | h2
      · left; exact hm0
      · right; exact ⟨v, by simp, Or.inl h1⟩
      · right; exact ⟨v, by simp, Or.inr h2⟩
    · right; exact ⟨w, by simp [hw], hdom⟩

/-- Complete O(|S| * d) pure-kernel checker for connected dominating sets in `FQ_d`. -/
def checkCDS_FQ (d : Nat) (vp : List (Nat × Nat)) : Bool :=
  match vp with
  | [] => false
  | (v0, _) :: rest =>
    let m := d - 1
    let bound := 2 ^ m
    let S := vp.map Prod.fst
    decide (v0 < bound) &&
    checkVertsParents bound
      (fun a b => let w := fastPopcount m (a ^^^ b); (w == 1) || (w == m))
      (1 <<< v0) rest &&
    (coverMaskFQ d 0 S == (1 <<< bound) - 1)

theorem checkCDS_FQ_sound {d : Nat} {vp : List (Nat × Nat)} (h : checkCDS_FQ d vp = true) :
    IsCDS_FQ d (vp.map Prod.fst) := by
  cases vp with
  | nil => simp [checkCDS_FQ] at h
  | cons h0 rest =>
    rcases h0 with ⟨v0, p0⟩
    simp only [checkCDS_FQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hv0_lt, hvp⟩, hcov⟩
    let S := ((v0, p0) :: rest).map Prod.fst
    have hadj_ok : ∀ a b,
        ((fastPopcount (d - 1) (a ^^^ b) == 1) || (fastPopcount (d - 1) (a ^^^ b) == d - 1)) = true ->
        adjFQ d a b := by
      intro a b hab
      simp only [Bool.or_eq_true, beq_iff_eq, fastPopcount_eq_popcount] at hab
      exact hab
    have hmask0 : ∀ x, (1 <<< v0).testBit x = true <-> x ∈ [v0] := by
      intro x
      rw [testBit_shiftLeft_one]
      simp [eq_comm]
    obtain ⟨hlt_rest, hnd_all, hreach_rest⟩ :=
      checkVertsParents_sound hadj_ok S v0 rest [v0] (1 <<< v0) hvp hmask0
        (by intro x hx; simp at hx; subst hx; simp [S])
        (by intro x hx; simp [S, hx])
        (by simp)
        (by intro x hx; simp at hx; exact hx ▸ hv0_lt)
        (by intro x hx; simp at hx; subst hx; exact ReachableIn.refl (by simp [S]))
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hvr
      · exact hv0_lt
      · exact hlt_rest v hvr
    · simpa using hnd_all
    · intro u hu
      have htb_full : ((1 <<< (2 ^ (d - 1))) - 1).testBit u = true := by
        have h1 : 1 <<< (2 ^ (d - 1)) = 2 ^ (2 ^ (d - 1)) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [h1, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hu
      rw [← hcov] at htb_full
      rcases testBit_coverMaskFQ d S 0 u htb_full with h0 | hdom
      · simp at h0
      · exact hdom
    · intro u hu v hv
      have hreach_from_v0 : ∀ x ∈ S, ReachableIn (adjFQ d) S v0 x := by
        intro x hx
        simp only [S, List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact ReachableIn.refl (by simp [S])
        · exact hreach_rest x hxr
      exact (ReachableIn.symm (fun _ _ => adjFQ_symm) (hreach_from_v0 u hu)).trans
        (hreach_from_v0 v hv)

/-! ### Fast O(L * d^2) Bitmask Spread-3 Circuit Code Checker -/

/-- Build vertex bitmask while verifying all elements `< bound` and pairwise distinct. -/
def buildDistinctMask (bound : Nat) : Nat -> List Nat -> Option Nat
  | mask, [] => some mask
  | mask, v :: vs =>
    if v < bound && !(mask.testBit v) then
      buildDistinctMask bound (mask ||| (1 <<< v)) vs
    else
      none

theorem buildDistinctMask_sound {bound : Nat} :
    ∀ (l pref : List Nat) (mask maskOut : Nat),
      buildDistinctMask bound mask l = some maskOut ->
      (∀ x, mask.testBit x = true <-> x ∈ pref) ->
      pref.Nodup ->
      (∀ x ∈ l, x < bound) ∧ (pref ++ l).Nodup ∧
      (∀ x, maskOut.testBit x = true <-> x ∈ pref ++ l) := by
  intro l
  induction l with
  | nil =>
    intro pref mask maskOut h hmask hnd
    simp only [buildDistinctMask, Option.some.injEq] at h
    subst h
    refine ⟨fun _ hx => by simp at hx, by simpa using hnd, by simpa using hmask⟩
  | cons v vs ih =>
    intro pref mask maskOut h hmask hnd
    simp only [buildDistinctMask] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      have hv_np : v ∉ pref := fun hm => by
        have := (hmask v).mpr hm; rw [hcond.2] at this; exact Bool.noConfusion this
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
      obtain ⟨hlt_vs, hnd_all, hmask_out⟩ := ih pref' (mask ||| (1 <<< v)) maskOut h hmask' hnd'
      refine ⟨?_, by simpa [pref', List.append_assoc] using hnd_all,
              by simpa [pref', List.append_assoc] using hmask_out⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hcond.1
      · exact hlt_vs x hx'
    · cases h

/-- Verify every 1-neighbor of `x` in `mask` is either `prev1` or `next1`. -/
def checkNoChord1 (mask x prev1 next1 : Nat) : Nat -> Bool
  | 0 => true
  | b + 1 =>
    let w := x ^^^ (1 <<< b)
    (!(mask.testBit w) || (w == prev1) || (w == next1)) &&
    checkNoChord1 mask x prev1 next1 b

theorem checkNoChord1_sound {mask x prev1 next1 : Nat} :
    ∀ (k : Nat), checkNoChord1 mask x prev1 next1 k = true ->
      ∀ b, b < k -> mask.testBit (x ^^^ (1 <<< b)) = true ->
        x ^^^ (1 <<< b) = prev1 ∨ x ^^^ (1 <<< b) = next1 := by
  intro k
  induction k with
  | zero => intro _ b hb; omega
  | succ k ih =>
    intro h b hb htb
    simp only [checkNoChord1, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    by_cases hbk : b = k
    · subst hbk
      rcases h.1 with (hf | heq1) | heq2
      · rw [hf] at htb; exact Bool.noConfusion htb
      · exact Or.inl heq1
      · exact Or.inr heq2
    · exact ih h.2 b (by omega) htb

/-- Inner loop for 2-neighbors of `x`: check all `b2 < lim` paired with `x1 = x ^^^ (1 <<< b1)`. -/
def checkNoDist2Inner (mask x1 prev2 next2 : Nat) : Nat -> Bool
  | 0 => true
  | b2 + 1 =>
    let w := x1 ^^^ (1 <<< b2)
    (!(mask.testBit w) || (w == prev2) || (w == next2)) &&
    checkNoDist2Inner mask x1 prev2 next2 b2

theorem checkNoDist2Inner_sound {mask x1 prev2 next2 : Nat} :
    ∀ (k : Nat), checkNoDist2Inner mask x1 prev2 next2 k = true ->
      ∀ b2, b2 < k -> mask.testBit (x1 ^^^ (1 <<< b2)) = true ->
        x1 ^^^ (1 <<< b2) = prev2 ∨ x1 ^^^ (1 <<< b2) = next2 := by
  intro k
  induction k with
  | zero => intro _ b2 hb2; omega
  | succ k ih =>
    intro h b2 hb2 htb
    simp only [checkNoDist2Inner, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    by_cases hbk : b2 = k
    · subst hbk
      rcases h.1 with (hf | heq1) | heq2
      · rw [hf] at htb; exact Bool.noConfusion htb
      · exact Or.inl heq1
      · exact Or.inr heq2
    · exact ih h.2 b2 (by omega) htb

/-- Verify every 2-neighbor `x ^^^ (1 <<< b1) ^^^ (1 <<< b2)` (`b2 < b1 < k`) in `mask` is `prev2` or `next2`. -/
def checkNoDist2 (mask x prev2 next2 : Nat) : Nat -> Bool
  | 0 => true
  | b1 + 1 =>
    checkNoDist2Inner mask (x ^^^ (1 <<< b1)) prev2 next2 b1 &&
    checkNoDist2 mask x prev2 next2 b1

theorem checkNoDist2_sound {mask x prev2 next2 : Nat} :
    ∀ (k : Nat), checkNoDist2 mask x prev2 next2 k = true ->
      ∀ b1 b2, b1 < k -> b2 < b1 ->
        mask.testBit ((x ^^^ (1 <<< b1)) ^^^ (1 <<< b2)) = true ->
        (x ^^^ (1 <<< b1)) ^^^ (1 <<< b2) = prev2 ∨ (x ^^^ (1 <<< b1)) ^^^ (1 <<< b2) = next2 := by
  intro k
  induction k with
  | zero => intro _ b1 _ hb1; omega
  | succ k ih =>
    intro h b1 b2 hb1 hb2 htb
    simp only [checkNoDist2, Bool.and_eq_true] at h
    by_cases hbk : b1 = k
    · subst hbk
      exact checkNoDist2Inner_sound b1 h.1 b2 hb2 htb
    · exact ih h.2 b1 b2 (by omega) hb2 htb

/-- Sliding 5-window checker over `c ++ c.take 4` (zero list indexing). -/
def checkWindow5 (d mask : Nat) : List Nat -> Bool
  | a :: b :: x :: y :: z :: rest =>
    checkNoChord1 mask x b y d &&
    checkNoDist2 mask x a z d &&
    checkWindow5 d mask (b :: x :: y :: z :: rest)
  | _ => true

theorem checkWindow5_sound {d mask : Nat} :
    ∀ (l : List Nat), checkWindow5 d mask l = true ->
      ∀ k (hk : k + 4 < l.length),
        (∀ b, b < d -> mask.testBit ((l[k + 2]'(by omega)) ^^^ (1 <<< b)) = true ->
          (l[k + 2]'(by omega)) ^^^ (1 <<< b) = l[k + 1]'(by omega) ∨
          (l[k + 2]'(by omega)) ^^^ (1 <<< b) = l[k + 3]'(by omega)) ∧
        (∀ b1 b2, b1 < d -> b2 < b1 ->
          mask.testBit (((l[k + 2]'(by omega)) ^^^ (1 <<< b1)) ^^^ (1 <<< b2)) = true ->
          ((l[k + 2]'(by omega)) ^^^ (1 <<< b1)) ^^^ (1 <<< b2) = l[k]'(by omega) ∨
          ((l[k + 2]'(by omega)) ^^^ (1 <<< b1)) ^^^ (1 <<< b2) = l[k + 4]'hk) := by
  intro l
  match l with
  | a :: b :: x :: y :: z :: rest =>
    intro h k hk
    simp only [checkWindow5, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact ⟨checkNoChord1_sound d h.1.1, checkNoDist2_sound d h.1.2⟩
    | succ k =>
      simp only [List.getElem_cons_succ]
      have ih := checkWindow5_sound (b :: x :: y :: z :: rest) h.2 k (by simpa using hk)
      exact ih
  | [] => intro _ k hk; simp at hk
  | [_] => intro _ k hk; simp at hk
  | [_, _] => intro _ k hk; simp at hk; omega
  | [_, _, _] => intro _ k hk; simp at hk; omega
  | [_, _, _, _] => intro _ k hk; simp at hk; omega

/-- Fast O(L * d^2) pure-kernel checker for spread-3 circuit codes in `Q_d`. -/
def checkSpread3Mask (d : Nat) (c : List Nat) : Bool :=
  decide (6 ≤ c.length) &&
  checkStepAdj d c &&
  match buildDistinctMask (2 ^ d) 0 c with
  | none => false
  | some mask => checkWindow5 d mask (c ++ c.take 4)

theorem checkSpread3Mask_sound {d : Nat} {c : List Nat} (h : checkSpread3Mask d c = true) :
    IsCircuitCode d 3 c := by
  simp only [checkSpread3Mask, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlen6, hadj⟩, hbm⟩
  cases hbuild : buildDistinctMask (2 ^ d) 0 c with
  | none => rw [hbuild] at hbm; exact Bool.noConfusion hbm
  | some mask =>
    rw [hbuild] at hbm
    have hmask0 : ∀ x, (0 : Nat).testBit x = true <-> x ∈ ([] : List Nat) := by
      intro x; simp
    obtain ⟨hlt_all, hnd_all, hmask_iff⟩ := buildDistinctMask_sound c [] 0 mask hbuild hmask0 (by simp)
    simp only [List.nil_append] at hnd_all hmask_iff
    have hstep := checkStepAdj_sound hadj
    let L := c.length
    have hLpos : 0 < L := by omega
    have hpar : ∀ k (hk : k < L),
        popcount d (c[k]'hk) % 2 = (popcount d (c[0]'hLpos) + k) % 2 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < L := by omega
        have hst := hstep k hk_lt
        unfold adjQ at hst
        have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt hk
        have hst' : hammingDist d (c[k]'hk_lt) (c[k + 1]'hk) = 1 := by simpa [L, hmod] using hst
        have hp := hammingDist_parity d (c[k]'hk_lt) (c[k + 1]'hk)
        rw [hst'] at hp
        have ih' := ih hk_lt
        omega
    have hLeven : L % 2 = 0 := by
      have hlast := hstep (L - 1) (by omega)
      unfold adjQ at hlast
      have hm : (L - 1 + 1) % L = 0 := by
        have : L - 1 + 1 = L := by omega
        rw [this, Nat.mod_self]
      have hlast' : hammingDist d (c[L - 1]'(by omega)) (c[0]'hLpos) = 1 := by
        simpa [L, hm] using hlast
      have hp := hammingDist_parity d (c[L - 1]'(by omega)) (c[0]'hLpos)
      rw [hlast'] at hp
      have hpl := hpar (L - 1) (by omega)
      omega
    have hext_len : (c ++ c.take 4).length = L + 4 := by
      simp [List.length_append, List.length_take, L]; omega
    have hext_get : ∀ t (ht : t < (c ++ c.take 4).length),
        (c ++ c.take 4)[t]'ht = c[t % L]'(Nat.mod_lt _ hLpos) := by
      intro t ht
      by_cases hlt : t < L
      · rw [List.getElem_append_left hlt]
        congr 1; exact (Nat.mod_eq_of_lt hlt).symm
      · rw [List.getElem_append_right (by omega), List.getElem_take]
        have hmod : t % L = t - L := mod_sub_of_ge (by omega) (by omega)
        congr 1; omega
    have hwin := checkWindow5_sound (c ++ c.take 4) hbm
    refine ⟨by omega, ?_, ?_, hstep, ?_⟩
    · intro i hi; exact hlt_all c[i] (List.getElem_mem hi)
    · intro i j hi hj hne heq
      exact hne (nodup_getElem_inj hnd_all hi hj heq)
    · intro i j hi hj
      by_cases hcd0 : cyclicDist L i j = 0
      · rw [hcd0]; simp
      · by_cases hcd1 : cyclicDist L i j = 1
        · rw [hcd1]
          have hne : i ≠ j := by intro heq; subst heq; unfold cyclicDist at hcd1; simp at hcd1
          have hdh_ne0 : hammingDist d c[i] c[j] ≠ 0 := by
            intro h0
            have := (hammingDist_eq_zero_iff (hlt_all _ (List.getElem_mem hi))
              (hlt_all _ (List.getElem_mem hj))).mp h0
            exact hne (nodup_getElem_inj hnd_all hi hj this)
          simp only [Nat.min_def]; split <;> omega
        · by_cases hcd2 : cyclicDist L i j = 2
          · rw [hcd2]
            have hne : i ≠ j := by intro heq; subst heq; unfold cyclicDist at hcd2; simp at hcd2
            have hpar_eq : i % 2 = j % 2 := by
              unfold cyclicDist at hcd2; simp only [Nat.min_def] at hcd2
              split at hcd2 <;> split at hcd2 <;> omega
            have hdh_ev : hammingDist d c[i] c[j] % 2 = 0 := by
              have hp := hammingDist_parity d c[i] c[j]
              have hpi := hpar i hi
              have hpj := hpar j hj
              omega
            have hdh_ne0 : hammingDist d c[i] c[j] ≠ 0 := by
              intro h0
              have := (hammingDist_eq_zero_iff (hlt_all _ (List.getElem_mem hi))
                (hlt_all _ (List.getElem_mem hj))).mp h0
              exact hne (nodup_getElem_inj hnd_all hi hj this)
            simp only [Nat.min_def]; split <;> omega
          · -- cyclicDist L i j >= 3! Show hammingDist >= 3 using hwin!
            have hcd3 : 3 ≤ cyclicDist L i j := by omega
            have hmin3 : Nat.min (cyclicDist L i j) 3 = 3 := by simp only [Nat.min_def]; split <;> omega
            rw [hmin3]
            let k := (i + L - 2) % L
            have hk_lt : k < L := Nat.mod_lt _ hLpos
            have hk4 : k + 4 < (c ++ c.take 4).length := by omega
            have hm0 : k % L = (i + L - 2) % L := Nat.mod_mod _ _
            have hm1 : (k + 1) % L = (i + L - 1) % L := by
              have h1 : (i + L - 2 + 1) = i + L - 1 := by omega
              have h2 : (k + 1) % L = (i + L - 2 + 1) % L := by simp [k, Nat.add_mod]
              rw [h2, h1]
            have hm2 : (k + 2) % L = i := by
              have h2 : (i + L - 2 + 2) = i + L := by omega
              have h3 : (k + 2) % L = (i + L - 2 + 2) % L := by simp [k, Nat.add_mod]
              rw [h3, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            have hm3 : (k + 3) % L = (i + 1) % L := by
              have h3 : (i + L - 2 + 3) = (i + 1) + L := by omega
              have h4 : (k + 3) % L = (i + L - 2 + 3) % L := by simp [k, Nat.add_mod]
              rw [h4, h3, Nat.add_mod_right]
            have hm4 : (k + 4) % L = (i + 2) % L := by
              have h4 : (i + L - 2 + 4) = (i + 2) + L := by omega
              have h5 : (k + 4) % L = (i + L - 2 + 4) % L := by simp [k, Nat.add_mod]
              rw [h5, h4, Nat.add_mod_right]
            have hne_i : j ≠ i := by intro heq; subst heq; unfold cyclicDist at hcd3; simp at hcd3
            have hne_p1 : j ≠ (i + L - 1) % L := by
              intro heq
              have h1 : cyclicDist L i j = 1 := by
                unfold cyclicDist; simp only [Nat.min_def]
                by_cases hi0 : i = 0
                · subst hi0; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L)] at heq
                  subst heq; split <;> split <;> omega
                · have hmod := mod_sub_of_ge (a := i + L - 1) (L := L) (by omega) (by omega)
                  rw [hmod] at heq; subst heq; split <;> split <;> omega
              omega
            have hne_n1 : j ≠ (i + 1) % L := by
              intro heq
              have h1 : cyclicDist L i j = 1 := by
                unfold cyclicDist; simp only [Nat.min_def]
                by_cases hi1 : i + 1 < L
                · rw [Nat.mod_eq_of_lt hi1] at heq; subst heq; split <;> split <;> omega
                · have : i + 1 = L := by omega
                  rw [this, Nat.mod_self] at heq; subst heq; split <;> split <;> omega
              omega
            have hne_p2 : j ≠ (i + L - 2) % L := by
              intro heq
              have h2 : cyclicDist L i j = 2 := by
                unfold cyclicDist; simp only [Nat.min_def]
                by_cases hi2 : i < 2
                · rw [Nat.mod_eq_of_lt (by omega)] at heq; subst heq; split <;> split <;> omega
                · have hmod := mod_sub_of_ge (a := i + L - 2) (L := L) (by omega) (by omega)
                  rw [hmod] at heq; subst heq; split <;> split <;> omega
              omega
            have hne_n2 : j ≠ (i + 2) % L := by
              intro heq
              have h2 : cyclicDist L i j = 2 := by
                unfold cyclicDist; simp only [Nat.min_def]
                by_cases hi2 : i + 2 < L
                · rw [Nat.mod_eq_of_lt hi2] at heq; subst heq; split <;> split <;> omega
                · have hmod := mod_sub_of_ge (a := i + 2) (L := L) (by omega) (by omega)
                  rw [hmod] at heq; subst heq; split <;> split <;> omega
              omega
            have hcj_mask : mask.testBit (c[j]'hj) = true := (hmask_iff _).mpr (List.getElem_mem hj)
            have hci_lt : c[i]'hi < 2 ^ d := hlt_all _ (List.getElem_mem hi)
            have hcj_lt : c[j]'hj < 2 ^ d := hlt_all _ (List.getElem_mem hj)
            have hdh_ne0 : hammingDist d c[i] c[j] ≠ 0 := by
              intro h0
              exact hne_i ((nodup_getElem_inj hnd_all hi hj ((hammingDist_eq_zero_iff hci_lt hcj_lt).mp h0)).symm)
            have hdh_ne1 : hammingDist d c[i] c[j] ≠ 1 := by
              intro h1
              obtain ⟨b, hbd, hxor⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow hci_lt hcj_lt) h1
              have hcj_eq : c[j]'hj = (c[i]'hi) ^^^ (1 <<< b) := by
                have hsh : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
                rw [hsh, ← hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              have hcheck := (hwin k hk4).1 b hbd
              rw [hext_get (k + 2) (by omega), hext_get (k + 1) (by omega), hext_get (k + 3) (by omega)] at hcheck
              simp only [hm2, hm1, hm3] at hcheck
              rw [← hcj_eq] at hcheck
              rcases hcheck hcj_mask with hEq1 | hEq2
              · exact hne_p1 (nodup_getElem_inj hnd_all hj (Nat.mod_lt _ hLpos) hEq1)
              · exact hne_n1 (nodup_getElem_inj hnd_all hj (Nat.mod_lt _ hLpos) hEq2)
            have hdh_ne2 : hammingDist d c[i] c[j] ≠ 2 := by
              intro h2
              obtain ⟨b1, b2, hb1, hb2, hne_b, hxor⟩ := popcount_eq_two_imp (Nat.xor_lt_two_pow hci_lt hcj_lt) h2
              have hpair : ∃ p q, p < d ∧ q < p ∧ c[i] ^^^ c[j] = 2 ^ p ^^^ 2 ^ q := by
                by_cases hlt : b2 < b1
                · exact ⟨b1, b2, hb1, hlt, hxor⟩
                · exact ⟨b2, b1, hb2, by omega, by rw [hxor, Nat.xor_comm]⟩
              obtain ⟨p, q, hp, hq, hxor2⟩ := hpair
              have hcj_eq : c[j]'hj = ((c[i]'hi) ^^^ (1 <<< p)) ^^^ (1 <<< q) := by
                have hp_sh : 1 <<< p = 2 ^ p := by rw [Nat.shiftLeft_eq, Nat.one_mul]
                have hq_sh : 1 <<< q = 2 ^ q := by rw [Nat.shiftLeft_eq, Nat.one_mul]
                rw [hp_sh, hq_sh, Nat.xor_assoc, ← hxor2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              have hcheck := (hwin k hk4).2 p q hp hq
              rw [hext_get (k + 2) (by omega), hext_get k (by omega), hext_get (k + 4) hk4] at hcheck
              simp only [hm2, hm0, hm4] at hcheck
              rw [← hcj_eq] at hcheck
              rcases hcheck hcj_mask with hEq1 | hEq2
              · exact hne_p2 (nodup_getElem_inj hnd_all hj (Nat.mod_lt _ hLpos) hEq1)
              · exact hne_n2 (nodup_getElem_inj hnd_all hj (Nat.mod_lt _ hLpos) hEq2)
            omega

/-! ### Pure-Kernel (rfl) Witness Certifications and Exact Headline Theorems -/

-- ZERO `native_decide`: every boolean evaluation below is reduced inside the Lean 4 kernel via `rfl`!
set_option maxRecDepth 200000 in
theorem check_C128_ok : checkCircuitCode 10 3 witness_C128 = true := by rfl

theorem K_10_3_witness : ∃ c : List Nat, IsCircuitCode 10 3 c ∧ c.length = 128 :=
  ⟨witness_C128, checkCircuitCode_sound check_C128_ok, rfl⟩

/-- Headline Exact Theorem 1: K(10, 3) = 128 exact (witness + sphere-packing upper bound). -/
theorem K_10_3_exact :
    (∃ c : List Nat, IsCircuitCode 10 3 c ∧ c.length = 128) ∧
    (∀ c : List Nat, IsCircuitCode 10 3 c -> c.length ≤ 128) :=
  ⟨K_10_3_witness, fun _ hc => K_10_3_upper hc⟩

set_option maxRecDepth 200000 in
theorem check_C192_ok : checkCircuitCode 11 3 witness_C192 = true := by rfl

/-- Headline Theorem: K(11, 3) >= 192 (algebraic 6-coset realization, +32 over Wynn 2012). -/
theorem K_11_3_witness : ∃ c : List Nat, IsCircuitCode 11 3 c ∧ c.length = 192 :=
  ⟨witness_C192, checkCircuitCode_sound check_C192_ok, rfl⟩

set_option maxRecDepth 200000 in
theorem check_C192_alt_ok : checkSpread3Mask 11 witness_C192_alt = true := by rfl

/-- Second strictly non-isomorphic realization of K(11, 3) >= 192 (geodesic 6-step arcs). -/
theorem K_11_3_witness_alt : ∃ c : List Nat, IsCircuitCode 11 3 c ∧ c.length = 192 :=
  ⟨witness_C192_alt, checkSpread3Mask_sound check_C192_alt_ok, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_C312_ok : checkSpread3Mask 12 witness_C312 = true := by rfl

set_option maxRecDepth 200000 in
/-- Headline Theorem: K(12, 3) >= 312 (+24 over Byrnes table 288). -/
theorem K_12_3_witness : ∃ c : List Nat, IsCircuitCode 12 3 c ∧ c.length = 312 :=
  ⟨witness_C312, checkSpread3Mask_sound check_C312_ok, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_C512_ok : checkSpread3Mask 13 witness_C512 = true := by rfl

set_option maxRecDepth 200000 in
/-- Headline Theorem: K(13, 3) >= 512 (+18 over Byrnes table 494). -/
theorem K_13_3_witness : ∃ c : List Nat, IsCircuitCode 13 3 c ∧ c.length = 512 :=
  ⟨witness_C512, checkSpread3Mask_sound check_C512_ok, rfl⟩

set_option maxRecDepth 200000 in
theorem check_CDS_Q10_ok : checkCDS_Q 10 witness_CDS_Q10 = true := by rfl

theorem gamma_c_Q10_witness : ∃ S : List Nat, IsCDS_Q 10 S ∧ S.length = 128 :=
  ⟨witness_CDS_Q10.map Prod.fst, checkCDS_Q_sound check_CDS_Q10_ok, rfl⟩

/-- Headline Exact Theorem 2: gamma_c(Q_10) = 128 exact (witness + square-growth lower bound). -/
theorem gamma_c_Q10_exact :
    (∃ S : List Nat, IsCDS_Q 10 S ∧ S.length = 128) ∧
    (∀ S : List Nat, IsCDS_Q 10 S -> 128 ≤ S.length) :=
  ⟨gamma_c_Q10_witness, fun _ hS => gamma_c_Q10_lower hS⟩

set_option maxRecDepth 200000 in
theorem check_CDS_Q8_ok : checkCDS_Q 8 witness_CDS_Q8 = true := by rfl
theorem gamma_c_Q8_upper : ∃ S : List Nat, IsCDS_Q 8 S ∧ S.length = 46 :=
  ⟨witness_CDS_Q8.map Prod.fst, checkCDS_Q_sound check_CDS_Q8_ok, rfl⟩

set_option maxRecDepth 200000 in
theorem check_CDS_Q9_ok : checkCDS_Q 9 witness_CDS_Q9 = true := by rfl
theorem gamma_c_Q9_upper : ∃ S : List Nat, IsCDS_Q 9 S ∧ S.length = 79 :=
  ⟨witness_CDS_Q9.map Prod.fst, checkCDS_Q_sound check_CDS_Q9_ok, rfl⟩

set_option maxRecDepth 200000 in
theorem check_CDS_FQ9_ok : checkCDS_FQ 9 witness_CDS_FQ9 = true := by rfl
theorem gamma_c_FQ9_upper : ∃ S : List Nat, IsCDS_FQ 9 S ∧ S.length = 40 :=
  ⟨witness_CDS_FQ9.map Prod.fst, checkCDS_FQ_sound check_CDS_FQ9_ok, rfl⟩

set_option maxRecDepth 200000 in
theorem check_CDS_FQ10_ok : checkCDS_FQ 10 witness_CDS_FQ10 = true := by rfl
theorem gamma_c_FQ10_upper : ∃ S : List Nat, IsCDS_FQ 10 S ∧ S.length = 72 :=
  ⟨witness_CDS_FQ10.map Prod.fst, checkCDS_FQ_sound check_CDS_FQ10_ok, rfl⟩

end CircuitCodes
