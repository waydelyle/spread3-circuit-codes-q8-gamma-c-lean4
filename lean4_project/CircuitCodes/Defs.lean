-- CircuitCodes/Defs.lean
-- Pure Init-only definitions and fundamental bitwise/Hamming lemmas
-- for binary hypercubes Q_d, folded cubes FQ_d, circuit codes, and
-- connected dominating sets.

namespace CircuitCodes

/-! ### Bitwise Popcount and Hamming Distance -/

/-- Exact bit-by-bit popcount of the lowest `d` bits of `x`. -/
def popcount : Nat -> Nat -> Nat
  | 0, _ => 0
  | d + 1, x => (if x.testBit d then 1 else 0) + popcount d x

/-- Exact bit-by-bit Hamming distance on `d`-bit vertices. -/
def hammingDist (d u v : Nat) : Nat :=
  popcount d (u ^^^ v)

theorem popcount_zero (d : Nat) : popcount d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [popcount, ih]

theorem popcount_le (d x : Nat) : popcount d x ≤ d := by
  induction d with
  | zero => simp [popcount]
  | succ d ih =>
    simp only [popcount]
    cases x.testBit d <;> simp <;> omega

theorem popcount_eq_zero_of_forall_false {d x : Nat} (h : ∀ i, i < d -> x.testBit i = false) :
    popcount d x = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [popcount, h d (by omega), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun i hi => h i (by omega))

theorem testBit_of_popcount_zero {d x i : Nat} (hi : i < d) (hp : popcount d x = 0) :
    x.testBit i = false := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [popcount] at hp
    by_cases heq : i = d
    · subst heq
      cases hb : x.testBit i <;> simp [hb] at hp ⊢
    · exact ih (by omega) (by cases x.testBit d <;> simp at hp <;> omega)

theorem popcount_eq_zero_of_lt {d x : Nat} (hx : x < 2 ^ d) (hp : popcount d x = 0) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < d
  · exact testBit_of_popcount_zero hi hp
  · exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem popcount_eq_zero_iff {d x : Nat} (hx : x < 2 ^ d) : popcount d x = 0 <-> x = 0 :=
  ⟨popcount_eq_zero_of_lt hx, fun h => h ▸ popcount_zero d⟩

theorem popcount_xor_triangle (d x y : Nat) :
    popcount d (x ^^^ y) ≤ popcount d x + popcount d y := by
  induction d with
  | zero => simp [popcount]
  | succ d ih =>
    simp only [popcount, Nat.testBit_xor]
    cases x.testBit d <;> cases y.testBit d <;> simp <;> omega

theorem popcount_xor_mod2 (d x y : Nat) :
    popcount d (x ^^^ y) % 2 = (popcount d x + popcount d y) % 2 := by
  induction d with
  | zero => simp [popcount]
  | succ d ih =>
    simp only [popcount, Nat.testBit_xor]
    cases x.testBit d <;> cases y.testBit d <;> simp <;> omega

theorem popcount_two_pow {d b : Nat} (hb : b < d) : popcount d (2 ^ b) = 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [popcount, Nat.testBit_two_pow]
    by_cases hbd : b = d
    · subst hbd
      have h0 : popcount b (2 ^ b) = 0 := by
        apply popcount_eq_zero_of_forall_false
        intro i hi
        rw [Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      simp [h0]
    · have hlt : b < d := by omega
      simp [hbd, ih hlt]

theorem popcount_eq_one_imp {d x : Nat} (hx : x < 2 ^ d) (hp : popcount d x = 1) :
    ∃ b, b < d ∧ x = 2 ^ b := by
  have hex : ∃ b, b < d ∧ x.testBit b = true ∧ ∀ i, i < d -> i ≠ b -> x.testBit i = false := by
    clear hx
    induction d with
    | zero => simp [popcount] at hp
    | succ d ih =>
      simp only [popcount] at hp
      cases hb : x.testBit d
      · simp [hb] at hp
        obtain ⟨b, hbd, htb, hother⟩ := ih hp
        refine ⟨b, by omega, htb, ?_⟩
        intro i hi hne
        by_cases hid : i = d
        · subst hid; exact hb
        · exact hother i (by omega) hne
      · simp [hb] at hp
        refine ⟨d, by omega, hb, ?_⟩
        intro i hi hne
        exact testBit_of_popcount_zero (by omega) hp
  obtain ⟨b, hbd, htb, hother⟩ := hex
  refine ⟨b, hbd, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow]
  by_cases hi : i < d
  · by_cases hbi : b = i
    · subst hbi; simp [htb]
    · rw [decide_eq_false hbi]
      exact hother i hi (fun h => hbi h.symm)
  · rw [decide_eq_false (by omega)]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem popcount_eq_one_iff {d x : Nat} (hx : x < 2 ^ d) :
    popcount d x = 1 <-> ∃ b, b < d ∧ x = 2 ^ b :=
  ⟨popcount_eq_one_imp hx, fun ⟨_, hb, h⟩ => h ▸ popcount_two_pow hb⟩

theorem popcount_eq_two_imp {d x : Nat} (hx : x < 2 ^ d) (hp : popcount d x = 2) :
    ∃ b1 b2, b1 < d ∧ b2 < d ∧ b1 ≠ b2 ∧ x = 2 ^ b1 ^^^ 2 ^ b2 := by
  have hex : ∃ b1 b2, b1 < d ∧ b2 < d ∧ b1 ≠ b2 ∧
      x.testBit b1 = true ∧ x.testBit b2 = true ∧
      ∀ i, i < d -> i ≠ b1 -> i ≠ b2 -> x.testBit i = false := by
    clear hx
    induction d with
    | zero => simp [popcount] at hp
    | succ d ih =>
      simp only [popcount] at hp
      cases hb : x.testBit d
      · simp [hb] at hp
        obtain ⟨b1, b2, hb1, hb2, hne, ht1, ht2, hother⟩ := ih hp
        refine ⟨b1, b2, by omega, by omega, hne, ht1, ht2, ?_⟩
        intro i hi h1 h2
        by_cases hid : i = d
        · subst hid; exact hb
        · exact hother i (by omega) h1 h2
      · simp [hb] at hp
        have h1 : popcount d x = 1 := by omega
        -- Find the unique bit b1 < d where x.testBit b1 = true
        have hex1 : ∃ b1, b1 < d ∧ x.testBit b1 = true ∧
            ∀ i, i < d -> i ≠ b1 -> x.testBit i = false := by
          clear hb hp ih
          induction d with
          | zero => simp [popcount] at h1
          | succ m ihm =>
            simp only [popcount] at h1
            cases hm : x.testBit m
            · simp [hm] at h1
              obtain ⟨b1, hb1, ht1, ho⟩ := ihm h1
              refine ⟨b1, by omega, ht1, ?_⟩
              intro i hi hne
              by_cases him : i = m
              · subst him; exact hm
              · exact ho i (by omega) hne
            · simp [hm] at h1
              refine ⟨m, by omega, hm, ?_⟩
              intro i hi hne
              exact testBit_of_popcount_zero (by omega) h1
        obtain ⟨b1, hb1, ht1, ho⟩ := hex1
        refine ⟨b1, d, by omega, by omega, by omega, ht1, hb, ?_⟩
        intro i hi hne1 hne2
        exact ho i (by omega) hne1
  obtain ⟨b1, b2, hb1, hb2, hne, ht1, ht2, hother⟩ := hex
  refine ⟨b1, b2, hb1, hb2, hne, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases hi : i < d
  · by_cases h1 : b1 = i
    · subst h1
      have h2 : ¬ (b2 = b1) := fun h => hne h.symm
      simp [ht1, h2]
    · by_cases h2 : b2 = i
      · subst h2
        simp [ht2, h1]
      · simp [h1, h2, hother i hi (fun h => h1 h.symm) (fun h => h2 h.symm)]
  · have h1 : ¬ (b1 = i) := by omega
    have h2 : ¬ (b2 = i) := by omega
    simp [h1, h2]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem popcount_eq_d_imp {d x : Nat} (hx : x < 2 ^ d) (hp : popcount d x = d) :
    x = 2 ^ d - 1 := by
  have hall : ∀ i, i < d -> x.testBit i = true := by
    clear hx
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      simp only [popcount] at hp
      have hle := popcount_le d x
      cases hb : x.testBit d
      · simp [hb] at hp; omega
      · simp [hb] at hp
        intro i hi
        by_cases hid : i = d
        · subst hid; exact hb
        · exact ih (by omega) i (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < d
  · simp [hi, hall i hi]
  · rw [decide_eq_false hi]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem popcount_two_pow_sub_one (d : Nat) : popcount d (2 ^ d - 1) = d := by
  have h : ∀ m, m ≤ d -> popcount m (2 ^ d - 1) = m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [popcount, Nat.testBit_two_pow_sub_one]
      have hlt : m < d := by omega
      simp [hlt, ih (by omega)]
      omega
  exact h d (Nat.le_refl d)

theorem popcount_eq_d_iff {d x : Nat} (hx : x < 2 ^ d) :
    popcount d x = d <-> x = 2 ^ d - 1 :=
  ⟨popcount_eq_d_imp hx, fun h => h ▸ popcount_two_pow_sub_one d⟩

/-! ### Hamming Distance Lemmas -/

theorem hammingDist_self (d u : Nat) : hammingDist d u u = 0 := by
  simp [hammingDist, Nat.xor_self, popcount_zero]

theorem hammingDist_comm (d u v : Nat) : hammingDist d u v = hammingDist d v u := by
  simp [hammingDist, Nat.xor_comm]

theorem hammingDist_xor_right (d u v w : Nat) :
    hammingDist d (u ^^^ w) (v ^^^ w) = hammingDist d u v := by
  unfold hammingDist
  have h : (u ^^^ w) ^^^ (v ^^^ w) = u ^^^ v := by
    rw [Nat.xor_assoc, ← Nat.xor_assoc w v w, Nat.xor_comm w v, Nat.xor_assoc v w w,
        Nat.xor_self, Nat.xor_zero]
  rw [h]

theorem hammingDist_triangle (d u v w : Nat) :
    hammingDist d u w ≤ hammingDist d u v + hammingDist d v w := by
  unfold hammingDist
  have h : u ^^^ w = (u ^^^ v) ^^^ (v ^^^ w) := by
    rw [Nat.xor_assoc, ← Nat.xor_assoc v v w, Nat.xor_self, Nat.zero_xor]
  rw [h]
  exact popcount_xor_triangle d (u ^^^ v) (v ^^^ w)

theorem hammingDist_eq_zero_iff {d u v : Nat} (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    hammingDist d u v = 0 <-> u = v := by
  unfold hammingDist
  rw [popcount_eq_zero_iff (Nat.xor_lt_two_pow hu hv)]
  constructor
  · intro h
    have : (u ^^^ v) ^^^ v = 0 ^^^ v := congrArg (· ^^^ v) h
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
    exact this
  · intro h; subst h; exact Nat.xor_self u

theorem hammingDist_parity (d u v : Nat) :
    hammingDist d u v % 2 = (popcount d u + popcount d v) % 2 :=
  popcount_xor_mod2 d u v

theorem xor_cancel_right {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h2 := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h2

theorem xor_cancel_left {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [Nat.xor_comm c a, Nat.xor_comm c b] at h
  exact xor_cancel_right h

/-! ### Graph Definitions: Q_d and FQ_d -/

/-- Adjacency in the d-dimensional binary hypercube Q_d.
    Intended for vertices bounded by `u, v < 2 ^ d` (supplied by callers and structures). -/
def adjQ (d u v : Nat) : Prop :=
  hammingDist d u v = 1

/-- Adjacency in the d-regular folded cube FQ_d (order 2^(d-1)):
    two vertices in Q_{d-1} (`u, v < 2 ^ (d - 1)`) are adjacent iff they differ in 1 bit
    or all (d-1) bits. Simple d-regularity holds for `d >= 3` (at `d = 2` the two
    generators coincide); our folded-cube lower bound applies for `d >= 4`. -/
def adjFQ (d u v : Nat) : Prop :=
  hammingDist (d - 1) u v = 1 ∨ hammingDist (d - 1) u v = d - 1

theorem adjQ_symm {d u v : Nat} (h : adjQ d u v) : adjQ d v u := by
  unfold adjQ at *; rwa [hammingDist_comm]

theorem adjQ_irrefl {d u : Nat} : ¬ adjQ d u u := by
  unfold adjQ; rw [hammingDist_self]; omega

theorem adjFQ_symm {d u v : Nat} (h : adjFQ d u v) : adjFQ d v u := by
  unfold adjFQ at *; rwa [hammingDist_comm]

theorem adjFQ_irrefl {d u : Nat} (hd : 2 ≤ d) : ¬ adjFQ d u u := by
  unfold adjFQ; rw [hammingDist_self]; omega

/-! ### Cyclic Distance and Spread-s Circuit Codes -/

/-- Cyclic distance between indices `i` and `j` on a cycle of length `L`. -/
def cyclicDist (L i j : Nat) : Nat :=
  let diff := if i ≤ j then j - i else i - j
  Nat.min diff (L - diff)

theorem cyclicDist_symm (L i j : Nat) : cyclicDist L i j = cyclicDist L j i := by
  unfold cyclicDist
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := by omega
      subst this; rfl
    · simp [h1, h2]
  · have h2 : j ≤ i := by omega
    simp [h1, h2]

/-- A spread-`s` circuit code `c` in `Q_d` (intended for `s >= 1`, `d >= 2`):
    - length `L >= 2*s` (at `s = 3`, this requires `L >= 6`, excluding degenerate 4-cycles;
      note that `s = 0` or `s = 1` are outside the intended non-degenerate cycle regime),
    - all vertices in `[0, 2^d)` and pairwise distinct,
    - consecutive cyclic vertices are adjacent in `Q_d`,
    - every pair `(i, j)` satisfies `d_H(c[i], c[j]) >= min(cyclicDist L i j, s)`. -/
structure IsCircuitCode (d s : Nat) (c : List Nat) : Prop where
  len_ge : 2 * s ≤ c.length
  in_bounds : ∀ i (hi : i < c.length), c[i] < 2 ^ d
  nodup : ∀ i j (hi : i < c.length) (hj : j < c.length), i ≠ j -> c[i] ≠ c[j]
  step_adj : ∀ i (hi : i < c.length),
    adjQ d c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)))
  spread_cond : ∀ i j (hi : i < c.length) (hj : j < c.length),
    Nat.min (cyclicDist c.length i j) s ≤ hammingDist d c[i] c[j]

/-! ### Connected Dominating Sets in Q_d and FQ_d -/

/-- Finite path reachability inside the induced subgraph on `S`. -/
inductive ReachableIn (adj : Nat -> Nat -> Prop) (S : List Nat) : Nat -> Nat -> Prop where
  | refl {u : Nat} (hu : u ∈ S) : ReachableIn adj S u u
  | step {u v w : Nat} (hu : u ∈ S) (huv : adj u v) (hvw : ReachableIn adj S v w) :
      ReachableIn adj S u w

theorem ReachableIn.trans {adj : Nat -> Nat -> Prop} {S : List Nat} {u v w : Nat}
    (h1 : ReachableIn adj S u v) (h2 : ReachableIn adj S v w) : ReachableIn adj S u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu huv _ ih => exact ReachableIn.step hu huv (ih h2)

theorem ReachableIn.symm {adj : Nat -> Nat -> Prop} (hsymm : ∀ a b, adj a b -> adj b a)
    {S : List Nat} {u v : Nat} (h : ReachableIn adj S u v) : ReachableIn adj S v u := by
  induction h with
  | refl hu => exact ReachableIn.refl hu
  | @step a b c ha hab hbc ih =>
    have hb : b ∈ S := by
      cases hbc with
      | refl hb => exact hb
      | step hb _ _ => exact hb
    exact ih.trans (ReachableIn.step hb (hsymm a b hab) (ReachableIn.refl ha))

/-- Connected dominating set `S` in the binary hypercube `Q_d`. -/
structure IsCDS_Q (d : Nat) (S : List Nat) : Prop where
  nonempty : S ≠ []
  in_bounds : ∀ v ∈ S, v < 2 ^ d
  nodup : S.Nodup
  dominating : ∀ u, u < 2 ^ d -> ∃ v ∈ S, u = v ∨ adjQ d u v
  connected : ∀ u ∈ S, ∀ v ∈ S, ReachableIn (adjQ d) S u v

/-- Connected dominating set `S` in the folded cube `FQ_d` (order `2^(d-1)`, degree `d`). -/
structure IsCDS_FQ (d : Nat) (S : List Nat) : Prop where
  nonempty : S ≠ []
  in_bounds : ∀ v ∈ S, v < 2 ^ (d - 1)
  nodup : S.Nodup
  dominating : ∀ u, u < 2 ^ (d - 1) -> ∃ v ∈ S, u = v ∨ adjFQ d u v
  connected : ∀ u ∈ S, ∀ v ∈ S, ReachableIn (adjFQ d) S u v

end CircuitCodes
