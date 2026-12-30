-- CircuitCodes/Q8Lower.lean
-- End-to-end pure Init-only formal proof of `gamma_c(Q_8) >= 43`:
--   1. Zero-slack square growth excludes `deg_S >= 3` at `|S| = 42` (`256 <= 255` contradiction).
--   2. Induced `deg_S <= 2` + connectivity forces `S` to be an induced `P_42` or `C_42`.
--   3. Parity-interval double counting excludes `C_42` (`84 > 80`) and forces `P_42` to have
--      `|I(z)| <= 2` and consecutive parity intervals for every `z < 256`, yielding `pos_sq`,
--      `neg_sq`, and `at_most_2_nbrs`.
--   4. `Aut(Q_8)` normalization maps `(c_0, c_1, c_2, c_3, c_4)` to `(0, 1, 3, 7, 15)`,
--      producing a model of `IsNormalizedTightQ8Path`.
--   5. `normalized_tight_q8_unsat` (pure-kernel LRAT proof in `Q8LRAT.lean`) derives `False`.
-- Zero sorry, zero native_decide, standard axioms only.

import CircuitCodes.Defs
import CircuitCodes.Bounds
import CircuitCodes.Q8LRAT

namespace CircuitCodes

local instance instDecidableAdjQ (d u v : Nat) : Decidable (adjQ d u v) :=
  inferInstanceAs (Decidable (hammingDist d u v = 1))

private theorem xor_lt_256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

private theorem or_lt_256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ||| b < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb

private theorem nodup_filter {α : Type} (p : α -> Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

private theorem testBit_ge8_of_lt_256 {x b : Nat} (hx : x < 256) (hb : 8 ≤ b) :
    x.testBit b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show x < 2 ^ 8 from hx) (Nat.pow_le_pow_right (by omega) hb))

/-! ### Part 1: Elementary Q_8 Neighborhood & Sum Helpers -/

private def closedNbrQ8 (v : Nat) : List Nat :=
  v :: (List.range 8).map (fun b => v ^^^ 2 ^ b)

private theorem closedNbrQ8_len (v : Nat) : (closedNbrQ8 v).length = 9 := by
  simp [closedNbrQ8]

private theorem closedNbrQ8_nodup (v : Nat) : (closedNbrQ8 v).Nodup := by
  simp only [closedNbrQ8, List.nodup_cons, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨b, _, h⟩
    have h0 : 2 ^ b = 0 := by
      have h1 : v ^^^ (v ^^^ 2 ^ b) = v ^^^ v := congrArg (v ^^^ ·) h
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
      exact h1
    have := Nat.two_pow_pos b
    omega
  · exact nodup_map_of_inj (fun a b h => two_pow_inj (xor_cancel_left h)) List.nodup_range

private theorem mem_closedNbrQ8_iff {v u : Nat} (hv : v < 256) (hu : u < 256) :
    u ∈ closedNbrQ8 v <-> u = v ∨ adjQ 8 u v := by
  simp only [closedNbrQ8, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨b, hb, rfl⟩)
    · exact Or.inl rfl
    · right
      unfold adjQ hammingDist
      rw [Nat.xor_comm v (2 ^ b), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      exact popcount_two_pow hb
  · rintro (rfl | hadj)
    · exact Or.inl rfl
    · right
      unfold adjQ hammingDist at hadj
      obtain ⟨b, hb, hxor⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow hu hv) hadj
      refine ⟨b, hb, ?_⟩
      have h1 := congrArg (v ^^^ ·) hxor
      rw [Nat.xor_comm u v, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
      exact h1.symm

private theorem exists_crossing_edge_Q8 {S pref : List Nat} {u x : Nat}
    (hu : u ∈ pref) (hx : x ∉ pref) (hreach : ReachableIn (adjQ 8) S u x) :
    ∃ a b, a ∈ pref ∧ b ∈ S ∧ b ∉ pref ∧ adjQ 8 a b := by
  induction hreach with
  | refl _ => exact absurd hu hx
  | @step a b c ha hab hbc ih =>
    by_cases hb : b ∈ pref
    · exact ih hb hx
    · have hbS : b ∈ S := by
        cases hbc with
        | refl hbS => exact hbS
        | step hbS _ _ => exact hbS
      exact ⟨a, b, hu, hbS, hb, hab⟩

private theorem sum_le_sum {α : Type} {f g : α -> Nat} {l : List α}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem forall_eq_of_sum_eq {α : Type} {f g : α -> Nat} {l : List α}
    (hle : ∀ x ∈ l, f x ≤ g x) (heq : (l.map f).sum = (l.map g).sum) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    have ha := hle a (by simp)
    have ht_le : ∀ x ∈ t, f x ≤ g x := fun x hx => hle x (by simp [hx])
    have ht_sum := sum_le_sum ht_le
    have ha_eq : f a = g a := by omega
    have ht_eq : (t.map f).sum = (t.map g).sum := by omega
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact ha_eq
    · exact ih ht_le ht_eq x hxt

private theorem sum_const_map {α : Type} (c : Nat) (l : List α) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sum_sub_one {α : Type} {f : α -> Nat} {l : List α}
    (hpos : ∀ x ∈ l, 1 ≤ f x) :
    (l.map (fun x => f x - 1)).sum + l.length = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    omega

private theorem sum_filter_swap {α β : Type} (A : List α) (B : List β) (p : α -> β -> Bool) :
    (A.map (fun a => (B.filter (fun b => p a b)).length)).sum =
    (B.map (fun b => (A.filter (fun a => p a b)).length)).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have h0 : ∀ l : List β, (l.map (fun _ => 0)).sum = 0 := fun l => by
      rw [sum_const_map]; simp
    exact (h0 B).symm
  | cons a ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hstep : ∀ l : List β,
        (l.filter (fun b => p a b)).length + (l.map (fun b => (ts.filter (fun x => p x b)).length)).sum =
        (l.map (fun b => ((a :: ts).filter (fun x => p x b)).length)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons b bs ihb =>
        rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have hfb : ((a :: ts).filter (fun x => p x b)).length =
                   (if p a b then 1 else 0) + (ts.filter (fun x => p x b)).length := by
          rw [List.filter_cons]; cases p a b <;> simp <;> omega
        rw [hfb]
        cases p a b <;> simp <;> omega
    exact hstep B

/-! ### Part 2: Zero-Slack Square Growth Excludes `deg_S >= 3` at `|S| = 42` -/

private theorem deg_S_le_two_Q8_42 {S : List Nat} (hS : IsCDS_Q 8 S) (hlen : S.length = 42) :
    ∀ c ∈ S, ∀ n1 ∈ S, ∀ n2 ∈ S, ∀ n3 ∈ S,
      n1 ≠ n2 -> n1 ≠ n3 -> n2 ≠ n3 ->
      adjQ 8 c n1 -> adjQ 8 c n2 -> adjQ 8 c n3 -> False := by
  intro c hc n1 hn1 n2 hn2 n3 hn3 h12 h13 h23 hcn1 hcn2 hcn3
  have hc_ne1 : c ≠ n1 := fun h => adjQ_irrefl (h ▸ hcn1)
  have hc_ne2 : c ≠ n2 := fun h => adjQ_irrefl (h ▸ hcn2)
  have hc_ne3 : c ≠ n3 := fun h => adjQ_irrefl (h ▸ hcn3)
  let pref0 : List Nat := [c, n1, n2, n3]
  have hpref0_nd : pref0.Nodup := by simp [pref0, hc_ne1, hc_ne2, hc_ne3, h12, h13, h23]
  have hpref0_sub : ∀ x ∈ pref0, x ∈ S := by
    intro x hx; simp [pref0] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
  -- Extend pref0 to a connected ordering `ord` of S
  have hex_ext : ∀ (k : Nat) (pref : List Nat),
      pref.Nodup ->
      (∀ x ∈ pref, x ∈ S) ->
      (∃ u0, u0 ∈ pref) ->
      (∀ i (hi : i < pref.length), 4 ≤ i -> ∃ p, ∃ (hp : p < i), adjQ 8 (pref[p]'(by omega)) (pref[i]'hi)) ->
      pref.length + k = S.length ->
      ∃ ord : List Nat,
        ord.length = S.length ∧ ord.Nodup ∧ (∀ x, x ∈ ord <-> x ∈ S) ∧
        ord.take pref.length = pref ∧
        (∀ i (hi : i < ord.length), 4 ≤ i -> ∃ p, ∃ (hp : p < i), adjQ 8 (ord[p]'(by omega)) (ord[i]'hi)) := by
    intro k
    induction k with
    | zero =>
      intro pref hnd hsub _ hconn hlen_eq
      have hlen_p : pref.length = S.length := by omega
      have hall : ∀ x, x ∈ pref <-> x ∈ S := by
        intro x; constructor
        · exact hsub x
        · intro hxS
          by_cases hxp : x ∈ pref
          · exact hxp
          · exfalso
            have hnd' : (x :: pref).Nodup := List.nodup_cons.mpr ⟨hxp, hnd⟩
            have hsub' : ∀ y ∈ x :: pref, y ∈ S := by
              intro y hy; simp at hy; rcases hy with rfl | hy'
              · exact hxS
              · exact hsub y hy'
            have hle := nodup_length_le_of_subset hnd' hsub'
            simp at hle; omega
      exact ⟨pref, hlen_p, hnd, hall, List.take_length, hconn⟩
    | succ k ih =>
      intro pref hnd hsub ⟨u0, hu0⟩ hconn hlen_eq
      have hex_out : ∃ x, x ∈ S ∧ x ∉ pref := by
        by_cases hall : ∀ x ∈ S, x ∈ pref
        · exfalso
          have hle := nodup_length_le_of_subset hS.nodup hall
          omega
        · have hnot : ¬ (∀ x ∈ S, x ∈ pref) := hall
          have hfilt : (S.filter (fun x => !pref.contains x)).length > 0 := by
            by_cases h0 : (S.filter (fun x => !pref.contains x)).length = 0
            · exfalso; apply hnot; intro x hx
              have hnil : S.filter (fun x => !pref.contains x) = [] := List.eq_nil_of_length_eq_zero h0
              by_cases hxp : x ∈ pref
              · exact hxp
              · have hmem : x ∈ S.filter (fun y => !pref.contains y) :=
                  List.mem_filter.mpr ⟨hx, by simp [hxp]⟩
                rw [hnil] at hmem; cases hmem
            · omega
          cases hf : S.filter (fun x => !pref.contains x) with
          | nil => rw [hf] at hfilt; simp at hfilt
          | cons y _ =>
            have hy : y ∈ S.filter (fun x => !pref.contains x) := by rw [hf]; simp
            have ⟨hyS, hynp⟩ := List.mem_filter.mp hy
            exact ⟨y, hyS, by simpa using hynp⟩
      obtain ⟨x, hxS, hxnp⟩ := hex_out
      obtain ⟨a, b, ha_p, hb_S, hb_np, hab⟩ :=
        exists_crossing_edge_Q8 hu0 hxnp (hS.connected u0 (hsub u0 hu0) x hxS)
      let pref' := pref ++ [b]
      have hnd' : pref'.Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hnd, by simp, ?_⟩
        intro y hy z hz heq
        simp at hz; subst hz; subst heq; exact hb_np hy
      have hsub' : ∀ y ∈ pref', y ∈ S := by
        intro y hy; simp [pref'] at hy; rcases hy with hy | rfl
        · exact hsub y hy
        · exact hb_S
      have hconn' : ∀ i (hi : i < pref'.length), 4 ≤ i ->
          ∃ p, ∃ (hp : p < i), adjQ 8 (pref'[p]'(by omega)) (pref'[i]'hi) := by
        intro i hi h4
        by_cases hlt : i < pref.length
        · obtain ⟨p, hp, hadj⟩ := hconn i hlt h4
          refine ⟨p, hp, ?_⟩
          have h1 : pref'[p]'(by omega) = pref[p]'(by omega) := List.getElem_append_left (by omega)
          have h2 : pref'[i]'hi = pref[i]'hlt := List.getElem_append_left hlt
          rw [h1, h2]; exact hadj
        · have hieq : i = pref.length := by simp [pref'] at hi; omega
          obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem ha_p
          refine ⟨p, by omega, ?_⟩
          have h1 : pref'[p]'(by omega) = a := by
            rw [List.getElem_append_left hp_lt]; exact hp_eq
          have h2 : pref'[i]'hi = b := by
            simp [pref', hieq]
          rw [h1, h2]; exact hab
      obtain ⟨ord, hord_len, hord_nd, hord_iff, hord_take, hord_conn⟩ :=
        ih pref' hnd' hsub' ⟨u0, by simp [pref', hu0]⟩ hconn' (by simp [pref']; omega)
      refine ⟨ord, hord_len, hord_nd, hord_iff, ?_, hord_conn⟩
      have htake_pref : ord.take pref.length = (ord.take pref'.length).take pref.length := by
        rw [List.take_take, Nat.min_eq_left (by simp [pref'])]
      rw [htake_pref, hord_take]
      simp [pref']
  obtain ⟨ord, hord_len, hord_nd, hord_iff, hord_take4, hord_conn⟩ :=
    hex_ext 38 pref0 hpref0_nd hpref0_sub ⟨c, by simp [pref0]⟩ (fun i hi h4 => by simp [pref0] at hi; omega)
      (by simp [pref0, hlen])
  have hord_lt : ∀ x ∈ ord, x < 256 := fun x hx => hS.in_bounds x ((hord_iff x).mp hx)
  -- Define coverage count
  let isCov : List Nat -> Nat -> Bool := fun L u =>
    L.any (fun v => decide (u = v ∨ adjQ 8 u v))
  have hisCov_iff : ∀ L u, isCov L u = true <-> ∃ v ∈ L, u = v ∨ adjQ 8 u v := by
    intro L u; simp [isCov]
  let covCount : List Nat -> Nat := fun L => ((List.range 256).filter (isCov L)).length
  have hstep_add : ∀ L v, v < 256 ->
      covCount (L ++ [v]) ≤ covCount L + ((closedNbrQ8 v).filter (fun u => !isCov L u)).length := by
    intro L v hv
    have hcov_or : ∀ u < 256, isCov (L ++ [v]) u = (isCov L u || decide (u = v ∨ adjQ 8 u v)) := by
      intro u _
      simp [isCov, List.any_append]
    have h1 : covCount (L ++ [v]) ≤
        covCount L + ((List.range 256).filter (fun u => !isCov L u && decide (u = v ∨ adjQ 8 u v))).length := by
      have heq : (List.range 256).filter (isCov (L ++ [v])) =
          (List.range 256).filter (fun u => isCov L u || decide (u = v ∨ adjQ 8 u v)) := by
        apply List.filter_congr
        intro u hu; exact hcov_or u (List.mem_range.mp hu)
      unfold covCount; rw [heq]
      exact length_filter_le_add (isCov L) (fun u => decide (u = v ∨ adjQ 8 u v)) (List.range 256)
    have hsub : ((List.range 256).filter (fun u => !isCov L u && decide (u = v ∨ adjQ 8 u v))).length ≤
        ((closedNbrQ8 v).filter (fun u => !isCov L u)).length := by
      apply nodup_length_le_of_subset
      · exact nodup_filter _ List.nodup_range
      · intro u hu
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hu
        exact List.mem_filter.mpr ⟨(mem_closedNbrQ8_iff hv hu.1).mpr hu.2.2, hu.2.1⟩
    omega
  have hfilter_drop : ∀ (L xs drop : List Nat),
      drop.Nodup ->
      (∀ u ∈ drop, u ∈ xs ∧ isCov L u = true) ->
      (xs.filter (fun u => !isCov L u)).length + drop.length ≤ xs.length := by
    intro L xs drop hnd_d hdrop
    have hdisj : ((xs.filter (fun u => !isCov L u)) ++ drop).length ≤ xs.length := by
      -- Every element of drop is in xs.filter (isCov L), so drop.length <= (xs.filter (isCov L)).length
      have h1 : drop.length ≤ (xs.filter (isCov L)).length :=
        nodup_length_le_of_subset hnd_d (fun u hu => List.mem_filter.mpr (hdrop u hu))
      have h2 : (xs.filter (fun u => !isCov L u)).length + (xs.filter (isCov L)).length = xs.length := by
        clear h1 hdrop hnd_d drop
        induction xs with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons, List.length_cons]
          cases isCov L a <;> simp <;> omega
      simp only [List.length_append]; omega
    simp only [List.length_append] at hdisj; omega
  -- Explicit bounds for prefixes of length 1, 2, 3, 4
  have hc_lt : c < 256 := hS.in_bounds c hc
  have hn1_lt : n1 < 256 := hS.in_bounds n1 hn1
  have hn2_lt : n2 < 256 := hS.in_bounds n2 hn2
  have hn3_lt : n3 < 256 := hS.in_bounds n3 hn3
  have hcov1 : covCount [c] ≤ 9 := by
    have h1 := hstep_add [] c hc_lt
    rw [List.nil_append] at h1
    have h0 : covCount [] = 0 := by simp [covCount, isCov]
    have hle : ((closedNbrQ8 c).filter (fun u => !isCov [] u)).length ≤ 9 := by
      have h := List.length_filter_le (fun u => !isCov [] u) (closedNbrQ8 c)
      rw [closedNbrQ8_len] at h; exact h
    omega
  have hcov2 : covCount [c, n1] ≤ 16 := by
    have h1 := hstep_add [c] n1 hn1_lt
    have hdrop := hfilter_drop [c] (closedNbrQ8 n1) [n1, c]
      (by simp [hc_ne1.symm])
      (by
        intro u hu; simp at hu
        rcases hu with rfl | rfl
        · exact ⟨(mem_closedNbrQ8_iff hn1_lt hn1_lt).mpr (Or.inl rfl),
                 (hisCov_iff _ _).mpr ⟨c, by simp, Or.inr (adjQ_symm hcn1)⟩⟩
        · exact ⟨(mem_closedNbrQ8_iff hn1_lt hc_lt).mpr (Or.inr hcn1),
                 (hisCov_iff _ _).mpr ⟨u, by simp, Or.inl rfl⟩⟩)
    rw [closedNbrQ8_len] at hdrop; simp at hdrop
    have h2 : covCount ([c] ++ [n1]) ≤ 16 := by omega
    exact h2
  have hcov3 : covCount [c, n1, n2] ≤ 22 := by
    let w1 := n2 ^^^ c ^^^ n1
    have hw1_lt : w1 < 256 := xor_lt_256 (xor_lt_256 hn2_lt hc_lt) hn1_lt
    have hw1_n2 : adjQ 8 w1 n2 := by
      unfold adjQ hammingDist
      have h : w1 ^^^ n2 = c ^^^ n1 := by
        show (n2 ^^^ c ^^^ n1) ^^^ n2 = c ^^^ n1
        rw [Nat.xor_comm (n2 ^^^ c) n1, Nat.xor_assoc, Nat.xor_comm n2 c, Nat.xor_assoc,
            Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
      rw [h]; exact hcn1
    have hw1_n1 : adjQ 8 w1 n1 := by
      unfold adjQ hammingDist
      have h : w1 ^^^ n1 = n2 ^^^ c := by
        show (n2 ^^^ c ^^^ n1) ^^^ n1 = n2 ^^^ c
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [h]; exact adjQ_symm hcn2
    have hne_n2w1 : n2 ≠ w1 := fun h => by
      have h1 : w1 ^^^ n2 = c ^^^ n1 := by
        show (n2 ^^^ c ^^^ n1) ^^^ n2 = c ^^^ n1
        rw [Nat.xor_comm (n2 ^^^ c) n1, Nat.xor_assoc, Nat.xor_comm n2 c, Nat.xor_assoc,
            Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
      rw [← h, Nat.xor_self] at h1; exact hc_ne1 (xor_eq_zero_imp h1.symm)
    have hne_cw1 : c ≠ w1 := fun h => h12 (by
      have h1 : w1 ^^^ c = n2 ^^^ n1 := by
        show (n2 ^^^ c ^^^ n1) ^^^ c = n2 ^^^ n1
        rw [Nat.xor_assoc, Nat.xor_comm n1 c, ← Nat.xor_assoc, Nat.xor_assoc n2 c c,
            Nat.xor_self, Nat.xor_zero]
      rw [← h, Nat.xor_self] at h1; exact (xor_eq_zero_imp h1.symm).symm)
    have h1 := hstep_add [c, n1] n2 hn2_lt
    have hdrop := hfilter_drop [c, n1] (closedNbrQ8 n2) [n2, c, w1]
      (by simp [hc_ne2.symm, hne_n2w1, hne_cw1])
      (by
        intro u hu; simp at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨(mem_closedNbrQ8_iff hn2_lt hn2_lt).mpr (Or.inl rfl),
                 (hisCov_iff _ _).mpr ⟨c, by simp, Or.inr (adjQ_symm hcn2)⟩⟩
        · exact ⟨(mem_closedNbrQ8_iff hn2_lt hc_lt).mpr (Or.inr hcn2),
                 (hisCov_iff _ _).mpr ⟨u, by simp, Or.inl rfl⟩⟩
        · exact ⟨(mem_closedNbrQ8_iff hn2_lt hw1_lt).mpr (Or.inr hw1_n2),
                 (hisCov_iff _ _).mpr ⟨n1, by simp, Or.inr hw1_n1⟩⟩)
    rw [closedNbrQ8_len] at hdrop; simp at hdrop
    have h2 : covCount ([c, n1] ++ [n2]) ≤ 22 := by omega
    exact h2
  have hcov4 : covCount pref0 ≤ 27 := by
    let w1 := n3 ^^^ c ^^^ n1
    let w2 := n3 ^^^ c ^^^ n2
    have hw1_lt : w1 < 256 := xor_lt_256 (xor_lt_256 hn3_lt hc_lt) hn1_lt
    have hw2_lt : w2 < 256 := xor_lt_256 (xor_lt_256 hn3_lt hc_lt) hn2_lt
    have hw1_n3 : adjQ 8 w1 n3 := by
      unfold adjQ hammingDist
      have h : w1 ^^^ n3 = c ^^^ n1 := by
        show (n3 ^^^ c ^^^ n1) ^^^ n3 = c ^^^ n1
        rw [Nat.xor_comm (n3 ^^^ c) n1, Nat.xor_assoc, Nat.xor_comm n3 c, Nat.xor_assoc,
            Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
      rw [h]; exact hcn1
    have hw1_n1 : adjQ 8 w1 n1 := by
      unfold adjQ hammingDist
      have h : w1 ^^^ n1 = n3 ^^^ c := by
        show (n3 ^^^ c ^^^ n1) ^^^ n1 = n3 ^^^ c
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [h]; exact adjQ_symm hcn3
    have hw2_n3 : adjQ 8 w2 n3 := by
      unfold adjQ hammingDist
      have h : w2 ^^^ n3 = c ^^^ n2 := by
        show (n3 ^^^ c ^^^ n2) ^^^ n3 = c ^^^ n2
        rw [Nat.xor_comm (n3 ^^^ c) n2, Nat.xor_assoc, Nat.xor_comm n3 c, Nat.xor_assoc,
            Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
      rw [h]; exact hcn2
    have hw2_n2 : adjQ 8 w2 n2 := by
      unfold adjQ hammingDist
      have h : w2 ^^^ n2 = n3 ^^^ c := by
        show (n3 ^^^ c ^^^ n2) ^^^ n2 = n3 ^^^ c
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [h]; exact adjQ_symm hcn3
    have hne_n3w1 : n3 ≠ w1 := fun h => by
      have h1 : w1 ^^^ n3 = c ^^^ n1 := by
        show (n3 ^^^ c ^^^ n1) ^^^ n3 = c ^^^ n1
        rw [Nat.xor_comm (n3 ^^^ c) n1, Nat.xor_assoc, Nat.xor_comm n3 c, Nat.xor_assoc,
            Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
      rw [← h, Nat.xor_self] at h1; exact hc_ne1 (xor_eq_zero_imp h1.symm)
    have hne_n3w2 : n3 ≠ w2 := fun h => by
      have h1 : w2 ^^^ n3 = c ^^^ n2 := by
        show (n3 ^^^ c ^^^ n2) ^^^ n3 = c ^^^ n2
        rw [Nat.xor_comm (n3 ^^^ c) n2, Nat.xor_assoc, Nat.xor_comm n3 c, Nat.xor_assoc,
            Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
      rw [← h, Nat.xor_self] at h1; exact hc_ne2 (xor_eq_zero_imp h1.symm)
    have hne_cw1 : c ≠ w1 := fun h => by
      have h1 : w1 ^^^ c = n3 ^^^ n1 := by
        show (n3 ^^^ c ^^^ n1) ^^^ c = n3 ^^^ n1
        rw [Nat.xor_assoc, Nat.xor_comm n1 c, ← Nat.xor_assoc, Nat.xor_assoc n3 c c,
            Nat.xor_self, Nat.xor_zero]
      rw [← h, Nat.xor_self] at h1; exact h13 (xor_eq_zero_imp h1.symm).symm
    have hne_cw2 : c ≠ w2 := fun h => by
      have h1 : w2 ^^^ c = n3 ^^^ n2 := by
        show (n3 ^^^ c ^^^ n2) ^^^ c = n3 ^^^ n2
        rw [Nat.xor_assoc, Nat.xor_comm n2 c, ← Nat.xor_assoc, Nat.xor_assoc n3 c c,
            Nat.xor_self, Nat.xor_zero]
      rw [← h, Nat.xor_self] at h1; exact h23 (xor_eq_zero_imp h1.symm).symm
    have hne_w1w2 : w1 ≠ w2 := fun h => h12 (xor_cancel_left h)
    have h1 := hstep_add [c, n1, n2] n3 hn3_lt
    have hdrop := hfilter_drop [c, n1, n2] (closedNbrQ8 n3) [n3, c, w1, w2]
      (by simp [hc_ne3.symm, hne_n3w1, hne_n3w2, hne_cw1, hne_cw2, hne_w1w2])
      (by
        intro u hu; simp at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨(mem_closedNbrQ8_iff hn3_lt hn3_lt).mpr (Or.inl rfl),
                 (hisCov_iff _ _).mpr ⟨c, by simp, Or.inr (adjQ_symm hcn3)⟩⟩
        · exact ⟨(mem_closedNbrQ8_iff hn3_lt hc_lt).mpr (Or.inr hcn3),
                 (hisCov_iff _ _).mpr ⟨u, by simp, Or.inl rfl⟩⟩
        · exact ⟨(mem_closedNbrQ8_iff hn3_lt hw1_lt).mpr (Or.inr hw1_n3),
                 (hisCov_iff _ _).mpr ⟨n1, by simp, Or.inr hw1_n1⟩⟩
        · exact ⟨(mem_closedNbrQ8_iff hn3_lt hw2_lt).mpr (Or.inr hw2_n3),
                 (hisCov_iff _ _).mpr ⟨n2, by simp, Or.inr hw2_n2⟩⟩)
    rw [closedNbrQ8_len] at hdrop; simp at hdrop
    have h2 : covCount ([c, n1, n2] ++ [n3]) ≤ 27 := by omega
    exact h2
  -- Helper: first 4 entries of ord are c, n1, n2, n3
  have hord0 : ord[0]'(by omega) = c := by
    have h := congrArg (fun l => l[0]?) hord_take4
    rw [List.getElem?_take_of_lt (by simp [pref0]), List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hord1 : ord[1]'(by omega) = n1 := by
    have h := congrArg (fun l => l[1]?) hord_take4
    rw [List.getElem?_take_of_lt (by simp [pref0]), List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hord2 : ord[2]'(by omega) = n2 := by
    have h := congrArg (fun l => l[2]?) hord_take4
    rw [List.getElem?_take_of_lt (by simp [pref0]), List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hord3 : ord[3]'(by omega) = n3 := by
    have h := congrArg (fun l => l[3]?) hord_take4
    rw [List.getElem?_take_of_lt (by simp [pref0]), List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  -- Induction for k >= 4: covCount (ord.take k) <= 27 + 6 * (k - 4)
  have hpref_le : ∀ k, 4 ≤ k -> k ≤ 42 -> covCount (ord.take k) ≤ 27 + 6 * (k - 4) := by
    intro k hk4 hk42
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk_eq : k = 3
      · subst hk_eq
        have ht : ord.take 4 = pref0 := by simpa [pref0] using hord_take4
        rw [ht]; simpa using hcov4
      · have hk4' : 4 ≤ k := by omega
        have hih := ih hk4' (by omega)
        have hk_lt : k < ord.length := by omega
        rw [List.take_succ_eq_append_getElem hk_lt]
        have hv_lt : ord[k]'hk_lt < 256 := hord_lt _ (List.getElem_mem hk_lt)
        have h1 := hstep_add (ord.take k) (ord[k]'hk_lt) hv_lt
        obtain ⟨p, hp_lt, hadj_pv⟩ := hord_conn k hk_lt hk4'
        have hex_q : ∃ q, ∃ (hq : q < k), q ≠ p ∧ adjQ 8 (ord[q]'(by omega)) (ord[p]'(by omega)) := by
          by_cases hp0 : p = 0
          · subst hp0
            exact ⟨1, by omega, by omega, by rw [hord0, hord1]; exact adjQ_symm hcn1⟩
          · by_cases hp1 : p = 1
            · subst hp1; exact ⟨0, by omega, by omega, by rw [hord0, hord1]; exact hcn1⟩
            · by_cases hp2 : p = 2
              · subst hp2; exact ⟨0, by omega, by omega, by rw [hord0, hord2]; exact hcn2⟩
              · by_cases hp3 : p = 3
                · subst hp3; exact ⟨0, by omega, by omega, by rw [hord0, hord3]; exact hcn3⟩
                · obtain ⟨q, hq, hadj_qp⟩ := hord_conn p (by omega) (by omega)
                  exact ⟨q, by omega, by omega, hadj_qp⟩
        obtain ⟨q, hq_lt, hqp, hadj_qp⟩ := hex_q
        let x := ord[q]'(by omega)
        let y := ord[p]'(by omega)
        let v := ord[k]'hk_lt
        let w := x ^^^ y ^^^ v
        have hx_lt : x < 256 := hord_lt _ (List.getElem_mem (by omega))
        have hy_lt : y < 256 := hord_lt _ (List.getElem_mem (by omega))
        have hw_lt : w < 256 := xor_lt_256 (xor_lt_256 hx_lt hy_lt) hv_lt
        have hget_take : ∀ i (hi : i < k), ord[i]'(by omega) ∈ ord.take k := by
          intro i hi
          have hlt_t : i < (ord.take k).length := by simp [List.length_take]; omega
          have hget : (ord.take k)[i]'hlt_t = ord[i]'(by omega) := List.getElem_take
          rw [← hget]; exact List.getElem_mem hlt_t
        have hx_in : x ∈ ord.take k := hget_take q hq_lt
        have hy_in : y ∈ ord.take k := hget_take p hp_lt
        have hxv : x ≠ v := fun heq => by have := nodup_getElem_inj hord_nd (by omega) hk_lt heq; omega
        have hyv_ne : y ≠ v := fun heq => by have := nodup_getElem_inj hord_nd (by omega) hk_lt heq; omega
        have hxy_ne : x ≠ y := fun heq => by have := nodup_getElem_inj hord_nd (by omega) (by omega) heq; omega
        have hwv : adjQ 8 w v := by
          unfold adjQ hammingDist
          have h : w ^^^ v = x ^^^ y := by
            show (x ^^^ y ^^^ v) ^^^ v = x ^^^ y
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [h]; exact hadj_qp
        have hwx : adjQ 8 w x := by
          unfold adjQ hammingDist
          have h : w ^^^ x = y ^^^ v := by
            show (x ^^^ y ^^^ v) ^^^ x = y ^^^ v
            rw [Nat.xor_assoc, Nat.xor_comm v x, ← Nat.xor_assoc,
                Nat.xor_comm x y, Nat.xor_assoc y x x, Nat.xor_self, Nat.xor_zero]
          rw [h]; exact hadj_pv
        have hvw_ne : v ≠ w := fun heq => by
          have h1 : w ^^^ v = x ^^^ y := by
            show (x ^^^ y ^^^ v) ^^^ v = x ^^^ y
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [← heq, Nat.xor_self] at h1; exact hxy_ne (xor_eq_zero_imp h1.symm)
        have hyw_ne : y ≠ w := fun heq => by
          have h1 : w ^^^ y = x ^^^ v := by
            show (x ^^^ y ^^^ v) ^^^ y = x ^^^ v
            rw [Nat.xor_assoc, Nat.xor_comm v y, ← Nat.xor_assoc,
                Nat.xor_assoc x y y, Nat.xor_self, Nat.xor_zero]
          rw [← heq, Nat.xor_self] at h1; exact hxv (xor_eq_zero_imp h1.symm)
        have hdrop := hfilter_drop (ord.take k) (closedNbrQ8 v) [v, y, w]
          (by simp [hyv_ne.symm, hvw_ne, hyw_ne])
          (by
            intro u hu; simp at hu
            rcases hu with rfl | rfl | rfl
            · exact ⟨(mem_closedNbrQ8_iff hv_lt hv_lt).mpr (Or.inl rfl),
                     (hisCov_iff _ _).mpr ⟨y, hy_in, Or.inr (adjQ_symm hadj_pv)⟩⟩
            · exact ⟨(mem_closedNbrQ8_iff hv_lt hy_lt).mpr (Or.inr hadj_pv),
                     (hisCov_iff _ _).mpr ⟨y, hy_in, Or.inl rfl⟩⟩
            · exact ⟨(mem_closedNbrQ8_iff hv_lt hw_lt).mpr (Or.inr hwv),
                     (hisCov_iff _ _).mpr ⟨x, hx_in, Or.inr hwx⟩⟩)
        rw [closedNbrQ8_len] at hdrop; simp at hdrop
        dsimp only [v] at hdrop
        omega
  have hfinal := hpref_le 42 (by omega) (Nat.le_refl _)
  have htake42 : ord.take 42 = ord := by rw [← hlen, ← hord_len, List.take_length]
  rw [htake42] at hfinal
  have hall_cov : covCount ord = 256 := by
    apply length_filter_range_eq_of_forall
    intro u hu
    obtain ⟨v, hvS, hdom⟩ := hS.dominating u hu
    exact (hisCov_iff _ _).mpr ⟨v, (hord_iff v).mpr hvS, hdom⟩
  omega

/-! ### Part 3: Induced `P_42` or `C_42` Decomposition -/

/-- Extend a simple path greedily inside `S` until the tip has no unvisited neighbor in `S`. -/
private theorem grow_maximal_path {S : List Nat} (_hS_nd : S.Nodup) :
    ∀ (fuel : Nat) (P : List Nat),
      P ≠ [] -> P.Nodup -> (∀ x ∈ P, x ∈ S) ->
      (∀ i (hi : i + 1 < P.length), adjQ 8 (P[i]'(by omega)) (P[i + 1]'hi)) ->
      P.length + fuel = S.length ->
      ∃ Q : List Nat, ∃ (hQne : Q ≠ []),
        Q.Nodup ∧ (∀ x ∈ Q, x ∈ S) ∧
        Q.take P.length = P ∧
        (∀ i (hi : i + 1 < Q.length), adjQ 8 (Q[i]'(by omega)) (Q[i + 1]'hi)) ∧
        (∀ v ∈ S, adjQ 8 (Q.getLast hQne) v -> v ∈ Q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro P hne hnd hsub hadj hlen
    refine ⟨P, hne, hnd, hsub, List.take_length, hadj, ?_⟩
    intro v hvS _
    by_cases hvP : v ∈ P
    · exact hvP
    · exfalso
      have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hvP, hnd⟩)
        (fun y hy => by simp at hy; rcases hy with rfl | hy'; exact hvS; exact hsub y hy')
      simp at hle; omega
  | succ fuel ih =>
    intro P hne hnd hsub hadj hlen
    let tip := P.getLast hne
    let cands := S.filter (fun v => decide (adjQ 8 tip v) && decide (v ∉ P))
    cases hc : cands with
    | nil =>
      refine ⟨P, hne, hnd, hsub, List.take_length, hadj, ?_⟩
      intro v hvS htv
      by_cases hvP : v ∈ P
      · exact hvP
      · exfalso
        have hm : v ∈ cands := List.mem_filter.mpr ⟨hvS, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true htv, decide_eq_true hvP⟩⟩
        rw [hc] at hm; cases hm
    | cons nxt _ =>
      have hm : nxt ∈ cands := by rw [hc]; simp
      have ⟨hnxt_S, hcond⟩ := List.mem_filter.mp hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      let P' := P ++ [nxt]
      have hnd' : P'.Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb heq; simp at hb; subst hb; subst heq; exact hcond.2 ha
      have hsub' : ∀ x ∈ P', x ∈ S := by
        intro x hx; simp [P'] at hx; rcases hx with h | rfl
        · exact hsub x h
        · exact hnxt_S
      have hadj' : ∀ i (hi : i + 1 < P'.length), adjQ 8 (P'[i]'(by omega)) (P'[i + 1]'hi) := by
        intro i hi
        by_cases hlt : i + 1 < P.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hadj i hlt
        · have hieq : i + 1 = P.length := by simp [P'] at hi; omega
          have h1 : P'[i]'(by omega) = tip := by
            rw [List.getElem_append_left (by omega)]
            dsimp only [tip]
            rw [List.getLast_eq_getElem]; congr 1; omega
          have h2 : P'[i + 1]'hi = nxt := by simp [P', hieq]
          rw [h1, h2]; exact hcond.1
      obtain ⟨Q, hQne, hQnd, hQsub, hQtake, hQadj, hQmax⟩ :=
        ih P' (by simp [P']) hnd' hsub' hadj' (by simp [P']; omega)
      refine ⟨Q, hQne, hQnd, hQsub, ?_, hQadj, hQmax⟩
      have ht : Q.take P.length = (Q.take P'.length).take P.length := by
        rw [List.take_take, Nat.min_eq_left (by simp [P'])]
      rw [ht, hQtake]; simp [P']

/-- Every size-42 CDS `S` in `Q_8` admits a simple ordering `c` of length 42 where
    either `c` is an induced path (`deg_S(c[0]) = 1`) or an induced cycle (`adjQ 8 c[41] c[0]`). -/
private theorem exists_path_or_cycle_Q8_42 {S : List Nat} (hS : IsCDS_Q 8 S) (hlen : S.length = 42) :
    ∃ c : List Nat, ∃ (hclen : c.length = 42),
      c.Nodup ∧ (∀ x, x ∈ c <-> x ∈ S) ∧
      (∀ i (hi : i + 1 < 42), adjQ 8 (c[i]'(by omega)) (c[i + 1]'(by omega))) ∧
      ((∀ v ∈ S, adjQ 8 (c[0]'(by omega)) v -> v = c[1]'(by omega)) ∨
       adjQ 8 (c[41]'(by omega)) (c[0]'(by omega))) := by
  have hdeg2 := deg_S_le_two_Q8_42 hS hlen
  -- Helper: given u ∈ S with 2 distinct S-neighbors a, b, any S-neighbor of u is a or b
  have hdeg2_only : ∀ u ∈ S, ∀ a ∈ S, ∀ b ∈ S, a ≠ b -> adjQ 8 u a -> adjQ 8 u b ->
      ∀ w ∈ S, adjQ 8 u w -> w = a ∨ w = b := by
    intro u hu a ha b hb hab hua hub w hw huw
    by_cases hwa : w = a
    · exact Or.inl hwa
    · by_cases hwb : w = b
      · exact Or.inr hwb
      · exfalso; exact hdeg2 u hu a ha b hb w hw hab (fun h => hwa h.symm) (fun h => hwb h.symm) hua hub huw
  -- Helper: every vertex in S has at least 1 neighbor in S
  have hdeg_ge1 : ∀ u ∈ S, ∃ v ∈ S, adjQ 8 u v := by
    intro u hu
    -- Pick another vertex x ∈ S distinct from u (since |S| = 42 >= 2)
    have hex_ne : ∃ x ∈ S, x ≠ u := by
      cases S with
      | nil => simp at hlen
      | cons a t =>
        cases t with
        | nil => simp at hlen
        | cons b rest =>
          have hnd := hS.nodup
          simp only [List.nodup_cons, List.mem_cons] at hnd
          by_cases hau : a = u
          · exact ⟨b, by simp, fun h => hnd.1 (Or.inl (h.trans hau.symm).symm)⟩
          · exact ⟨a, by simp, hau⟩
    obtain ⟨x, hxS, hxu⟩ := hex_ne
    obtain ⟨a, b, ha, hb, _, hab⟩ := exists_crossing_edge_Q8 (pref := [u]) (by simp) (by simp [hxu])
      (hS.connected u hu x hxS)
    simp at ha; subst ha
    exact ⟨b, hb, hab⟩
  -- Check if some vertex in S has degree 1 in S
  let hasDeg1 := S.filter (fun u => (S.filter (fun v => decide (adjQ 8 u v))).length == 1)
  cases hd1 : hasDeg1 with
  | cons u0 _ =>
    -- Case 1: u0 has degree 1 in S -> maximal path from u0 covers all of S!
    have hu0_m : u0 ∈ hasDeg1 := by rw [hd1]; simp
    have ⟨hu0_S, hu0_deg⟩ := List.mem_filter.mp hu0_m
    simp only [beq_iff_eq] at hu0_deg
    obtain ⟨Q, hQne, hQnd, hQsub, hQtake, hQadj, hQmax⟩ :=
      grow_maximal_path hS.nodup 41 [u0] (by simp) (by simp)
        (fun x hx => by simp at hx; exact hx ▸ hu0_S) (fun i hi => by simp at hi) (by simp [hlen])
    have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
    have hQ0 : Q[0]'hQpos = u0 := by
      have := congrArg (fun l => l[0]?) hQtake
      simp [hQpos] at this; exact this
    -- u0 has unique S-neighbor
    have hu0_uniq : ∀ v1 ∈ S, ∀ v2 ∈ S, adjQ 8 u0 v1 -> adjQ 8 u0 v2 -> v1 = v2 := by
      intro v1 hv1 v2 hv2 h1 h2
      let ns := S.filter (fun v => decide (adjQ 8 u0 v))
      have hlen1 : ns.length = 1 := hu0_deg
      have hm1 : v1 ∈ ns := List.mem_filter.mpr ⟨hv1, decide_eq_true h1⟩
      have hm2 : v2 ∈ ns := List.mem_filter.mpr ⟨hv2, decide_eq_true h2⟩
      cases hns : ns with
      | nil => rw [hns] at hlen1; simp at hlen1
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hns] at hm1 hm2; simp at hm1 hm2; exact hm1.trans hm2.symm
        | cons _ _ => rw [hns] at hlen1; simp at hlen1
    -- Q must have length >= 2 (since u0 has an S-neighbor, and hQmax forces it in Q)
    have hQ_ge2 : 2 ≤ Q.length := by
      obtain ⟨v, hvS, huv⟩ := hdeg_ge1 u0 hu0_S
      by_cases h1 : Q.length = 1
      · exfalso
        have hlast : Q.getLast hQne = u0 := by rw [List.getLast_eq_getElem]; simpa [h1] using hQ0
        have hvQ : v ∈ Q := hQmax v hvS (hlast.symm ▸ huv)
        have hqeq : Q = [u0] := by
          cases Q with
          | nil => exact absurd rfl hQne
          | cons a t =>
            cases t with
            | nil => simp at hQ0; subst hQ0; rfl
            | cons _ _ => simp at h1
        rw [hqeq] at hvQ; simp at hvQ; subst hvQ; exact adjQ_irrefl huv
      · omega
    -- No edge in S leaves Q!
    have hQ_closed : ∀ a ∈ Q, ∀ b ∈ S, adjQ 8 a b -> b ∈ Q := by
      intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      by_cases hi0 : i = 0
      · subst hi0
        rw [hQ0] at hab
        have h1_adj : adjQ 8 u0 (Q[1]'(by omega)) := by simpa [hQ0] using hQadj 0 (by omega)
        have hb_eq : b = Q[1]'(by omega) :=
          hu0_uniq b hb (Q[1]'(by omega)) (hQsub _ (List.getElem_mem _)) hab h1_adj
        rw [hb_eq]; exact List.getElem_mem _
      · by_cases hilast : i + 1 = Q.length
        · have heq : Q[i]'hi = Q.getLast hQne := by rw [List.getLast_eq_getElem]; congr 1; omega
          exact hQmax b hb (heq ▸ hab)
        · -- Interior vertex Q[i] has 2 distinct neighbors Q[i-1] and Q[i+1] in Q!
          have hp_lt : i - 1 < Q.length := by omega
          have hn_lt : i + 1 < Q.length := by omega
          have hne_pn : Q[i - 1]'hp_lt ≠ Q[i + 1]'hn_lt := fun heq => by
            have := nodup_getElem_inj hQnd hp_lt hn_lt heq; omega
          have hadj_p : adjQ 8 (Q[i]'hi) (Q[i - 1]'hp_lt) := by
            have h1 := hQadj (i - 1) (by omega)
            have heq : i - 1 + 1 = i := by omega
            exact adjQ_symm (by simpa [heq] using h1)
          have hadj_n : adjQ 8 (Q[i]'hi) (Q[i + 1]'hn_lt) := hQadj i hn_lt
          rcases hdeg2_only (Q[i]'hi) (hQsub _ (List.getElem_mem hi))
              (Q[i - 1]'hp_lt) (hQsub _ (List.getElem_mem hp_lt))
              (Q[i + 1]'hn_lt) (hQsub _ (List.getElem_mem hn_lt))
              hne_pn hadj_p hadj_n b hb hab with rfl | rfl
          · exact List.getElem_mem hp_lt
          · exact List.getElem_mem hn_lt
    -- By connectivity of S, Q = S (same elements), so Q.length = 42!
    have hQ_iff : ∀ x, x ∈ Q <-> x ∈ S := by
      intro x; constructor
      · exact hQsub x
      · intro hxS
        by_cases hxQ : x ∈ Q
        · exact hxQ
        · exfalso
          obtain ⟨a, b, haQ, hbS, hbQ, hab⟩ :=
            exists_crossing_edge_Q8 (u := u0) (by rw [← hQ0]; exact List.getElem_mem _) hxQ
              (hS.connected u0 hu0_S x hxS)
          exact hbQ (hQ_closed a haQ b hbS hab)
    have hQ_len : Q.length = 42 := by
      have h1 := nodup_length_le_of_subset hQnd (fun x hx => (hQ_iff x).mp hx)
      have h2 := nodup_length_le_of_subset hS.nodup (fun x hx => (hQ_iff x).mpr hx)
      omega
    refine ⟨Q, hQ_len, hQnd, hQ_iff, fun i hi => hQadj i (by omega), Or.inl ?_⟩
    intro v hvS h0v
    rw [hQ0] at h0v
    have h1_adj : adjQ 8 u0 (Q[1]'(by omega)) := by simpa [hQ0] using hQadj 0 (by omega)
    exact hu0_uniq v hvS (Q[1]'(by omega)) (hQsub _ (List.getElem_mem _)) h0v h1_adj
  | nil =>
    -- Case 2: Every vertex in S has degree >= 2 (hence = 2) in S -> maximal path closes to C_42!
    have hdeg_ge2 : ∀ u ∈ S, ∃ v1 ∈ S, ∃ v2 ∈ S, v1 ≠ v2 ∧ adjQ 8 u v1 ∧ adjQ 8 u v2 := by
      intro u hu
      obtain ⟨v1, hv1, huv1⟩ := hdeg_ge1 u hu
      let ns := S.filter (fun v => decide (adjQ 8 u v))
      have hns_ne1 : ns.length ≠ 1 := by
        intro h1
        have hm : u ∈ hasDeg1 := List.mem_filter.mpr ⟨hu, by simp [ns, h1]⟩
        rw [hd1] at hm; cases hm
      have hv1_m : v1 ∈ ns := List.mem_filter.mpr ⟨hv1, decide_eq_true huv1⟩
      have hns_ge2 : 2 ≤ ns.length := by
        have hpos := List.length_pos_of_mem hv1_m; omega
      have hns_nd : ns.Nodup := nodup_filter _ hS.nodup
      -- Pick another element of ns distinct from v1
      have hfilt : (ns.erase v1).length ≥ 1 := by
        have := List.length_erase_of_mem hv1_m; omega
      cases he : ns.erase v1 with
      | nil => rw [he] at hfilt; simp at hfilt
      | cons v2 _ =>
        have hv2_e : v2 ∈ ns.erase v1 := by rw [he]; simp
        have hne : v2 ≠ v1 := fun h => by
          subst h
          exact List.Nodup.not_mem_erase hns_nd hv2_e
        have hv2_ns : v2 ∈ ns := List.mem_of_mem_erase hv2_e
        have ⟨hv2_S, huv2⟩ := List.mem_filter.mp hv2_ns
        exact ⟨v1, hv1, v2, hv2_S, hne.symm, huv1, of_decide_eq_true huv2⟩
    -- Pick u0 ∈ S without destructing S in the goal
    have hex_u0 : ∃ u0, u0 ∈ S := by
      cases S with
      | nil => simp at hlen
      | cons u0 _ => exact ⟨u0, by simp⟩
    obtain ⟨u0, hu0_S⟩ := hex_u0
    obtain ⟨Q, hQne, hQnd, hQsub, hQtake, hQadj, hQmax⟩ :=
      grow_maximal_path hS.nodup 41 [u0] (by simp) (by simp)
        (fun x hx => by simp at hx; exact hx ▸ hu0_S) (fun i hi => by simp at hi) (by simp [hlen])
    -- Tip Q.getLast has 2 distinct S-neighbors, both in Q!
    let tip := Q.getLast hQne
    have htip_S : tip ∈ S := hQsub tip (List.getLast_mem hQne)
    obtain ⟨w1, hw1_S, w2, hw2_S, hw12, htw1, htw2⟩ := hdeg_ge2 tip htip_S
    have hw1_Q : w1 ∈ Q := hQmax w1 hw1_S htw1
    have hw2_Q : w2 ∈ Q := hQmax w2 hw2_S htw2
    -- Q has length >= 3 (contains tip, w1, w2 pairwise distinct!)
    have hQ_ge3 : 3 ≤ Q.length := by
      have hnt1 : tip ≠ w1 := fun h => adjQ_irrefl (h ▸ htw1)
      have hnt2 : tip ≠ w2 := fun h => adjQ_irrefl (h ▸ htw2)
      have hnd3 : [tip, w1, w2].Nodup := by simp [hw12, hnt1, hnt2]
      exact nodup_length_le_of_subset hnd3 (fun x hx => by
        simp at hx; rcases hx with rfl | rfl | rfl
        · exact List.getLast_mem hQne
        · exact hw1_Q
        · exact hw2_Q)
    -- Neither w1 nor w2 can be an interior vertex Q[i] (0 < i < Q.length - 1) except Q[Q.length - 2]!
    have htip_adj_0 : adjQ 8 tip (Q[0]'(by omega)) := by
      have hnot_int : ∀ w, w ∈ Q -> adjQ 8 tip w -> w = Q[0]'(by omega) ∨ w = Q[Q.length - 2]'(by omega) := by
        intro w hw htw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        by_cases hi0 : i = 0
        · subst hi0; exact Or.inl rfl
        · by_cases hi_last : i = Q.length - 1
          · exfalso
            have heq : Q[i]'hi = tip := by dsimp only [tip]; rw [List.getLast_eq_getElem]; congr 1
            exact adjQ_irrefl (heq ▸ htw)
          · by_cases hi_prev : i = Q.length - 2
            · right; congr 1
            · exfalso
              -- Interior Q[i] has 3 distinct neighbors in S: Q[i-1], Q[i+1], tip!
              have hne_pn : Q[i - 1]'(by omega) ≠ Q[i + 1]'(by omega) := fun h => by
                have := nodup_getElem_inj hQnd (by omega) (by omega) h; omega
              have hne_pt : Q[i - 1]'(by omega) ≠ tip := fun h => by
                have h' : Q[i - 1]'(by omega) = Q[Q.length - 1]'(by omega) := by
                  simpa [tip, List.getLast_eq_getElem] using h
                have := nodup_getElem_inj hQnd (by omega) (by omega) h'; omega
              have hne_nt : Q[i + 1]'(by omega) ≠ tip := fun h => by
                have h' : Q[i + 1]'(by omega) = Q[Q.length - 1]'(by omega) := by
                  simpa [tip, List.getLast_eq_getElem] using h
                have := nodup_getElem_inj hQnd (by omega) (by omega) h'; omega
              have hp_adj : adjQ 8 (Q[i]'hi) (Q[i - 1]'(by omega)) := by
                have h1 := hQadj (i - 1) (by omega)
                have heq : i - 1 + 1 = i := by omega
                exact adjQ_symm (by simpa [heq] using h1)
              exact hdeg2 (Q[i]'hi) (hQsub _ (List.getElem_mem hi))
                (Q[i - 1]'(by omega)) (hQsub _ (List.getElem_mem _))
                (Q[i + 1]'(by omega)) (hQsub _ (List.getElem_mem _))
                tip htip_S hne_pn hne_pt hne_nt hp_adj (hQadj i (by omega)) (adjQ_symm htw)
      rcases hnot_int w1 hw1_Q htw1 with rfl | rfl
      · exact htw1
      · rcases hnot_int w2 hw2_Q htw2 with rfl | h2
        · exact htw2
        · exact absurd h2.symm hw12
    -- Now EVERY vertex in Q has BOTH its S-neighbors in Q!
    have hQ_closed : ∀ a ∈ Q, ∀ b ∈ S, adjQ 8 a b -> b ∈ Q := by
      intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      by_cases hi0 : i = 0
      · subst hi0
        have hne_1t : Q[1]'(by omega) ≠ tip := fun h => by
          have h' : Q[1]'(by omega) = Q[Q.length - 1]'(by omega) := by
            simpa [tip, List.getLast_eq_getElem] using h
          have := nodup_getElem_inj hQnd (by omega) (by omega) h'; omega
        rcases hdeg2_only (Q[0]'hi) (hQsub _ (List.getElem_mem hi))
            (Q[1]'(by omega)) (hQsub _ (List.getElem_mem _))
            tip htip_S hne_1t (hQadj 0 (by omega)) (adjQ_symm htip_adj_0) b hb hab with rfl | rfl
        · exact List.getElem_mem _
        · exact List.getLast_mem hQne
      · by_cases hi_last : i + 1 = Q.length
        · have heq : Q[i]'hi = Q.getLast hQne := by rw [List.getLast_eq_getElem]; congr 1; omega
          exact hQmax b hb (heq ▸ hab)
        · have hne_pn : Q[i - 1]'(by omega) ≠ Q[i + 1]'(by omega) := fun h => by
            have := nodup_getElem_inj hQnd (by omega) (by omega) h; omega
          have hp_adj : adjQ 8 (Q[i]'hi) (Q[i - 1]'(by omega)) := by
            have h1 := hQadj (i - 1) (by omega)
            have heq : i - 1 + 1 = i := by omega
            exact adjQ_symm (by simpa [heq] using h1)
          rcases hdeg2_only (Q[i]'hi) (hQsub _ (List.getElem_mem hi))
              (Q[i - 1]'(by omega)) (hQsub _ (List.getElem_mem _))
              (Q[i + 1]'(by omega)) (hQsub _ (List.getElem_mem _))
              hne_pn hp_adj (hQadj i (by omega)) b hb hab with rfl | rfl
          · exact List.getElem_mem _
          · exact List.getElem_mem _
    have hQ0 : Q[0]'(by omega) = u0 := by
      have h := congrArg (fun l => l[0]?) hQtake
      rw [List.getElem?_take_of_lt (by simp), List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    have hQ_iff : ∀ x, x ∈ Q <-> x ∈ S := by
      intro x; constructor
      · exact hQsub x
      · intro hxS
        by_cases hxQ : x ∈ Q
        · exact hxQ
        · exfalso
          obtain ⟨a, b, haQ, hbS, hbQ, hab⟩ :=
            exists_crossing_edge_Q8 (u := u0) (by rw [← hQ0]; exact List.getElem_mem _) hxQ
              (hS.connected u0 hu0_S x hxS)
          exact hbQ (hQ_closed a haQ b hbS hab)
    have hQ_len : Q.length = 42 := by
      have h1 := nodup_length_le_of_subset hQnd (fun x hx => (hQ_iff x).mp hx)
      have h2 := nodup_length_le_of_subset hS.nodup (fun x hx => (hQ_iff x).mpr hx)
      omega
    refine ⟨Q, hQ_len, hQnd, hQ_iff, fun i hi => hQadj i (by omega), Or.inr ?_⟩
    have h41 : Q[41]'(by omega) = tip := by dsimp only [tip]; rw [List.getLast_eq_getElem]; congr 1; omega
    rw [h41]; exact htip_adj_0

/-! ### Part 4: Parity-Interval Double Counting (Eliminates `C_42` and Forces `|I(z)| <= 2`) -/

private theorem twoStep_le_of_sorted_parity :
    ∀ (L : List Nat),
      L.Pairwise (· < ·) ->
      (∀ a ∈ L, ∀ b ∈ L, a % 2 = b % 2) ->
      (L.filter (fun i => decide ((i + 2) ∈ L))).length + 1 ≤ L.length ∨ L = [] := by
  intro L
  induction L with
  | nil => intro _ _; exact Or.inr rfl
  | cons a t ih =>
    intro hpw hpar
    cases t with
    | nil =>
      left
      simp only [List.filter_cons, List.mem_cons, List.not_mem_nil, or_false]
      simp
    | cons b rest =>
      left
      have hpw_c := List.pairwise_cons.mp hpw
      have hpw_t : (b :: rest).Pairwise (· < ·) := hpw_c.2
      have hpar_t : ∀ x ∈ b :: rest, ∀ y ∈ b :: rest, x % 2 = y % 2 :=
        fun x hx y hy => hpar x (by simp [hx]) y (by simp [hy])
      have iht := ih hpw_t hpar_t
      have hne_nil : b :: rest ≠ [] := by simp
      have hle_t : ((b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest))).length + 1 ≤ (b :: rest).length := by
        rcases iht with h | h; exact h; exact absurd h hne_nil
      -- For any x ∈ b :: rest, x + 2 ∈ a :: b :: rest <-> x + 2 ∈ b :: rest (since a < x < x + 2)!
      have heq_f : (b :: rest).filter (fun i => decide (i + 2 ∈ a :: b :: rest)) =
                   (b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest)) := by
        apply List.filter_congr
        intro x hx
        have hax : a < x := hpw_c.1 x hx
        have hne : x + 2 ≠ a := by omega
        simp [hne]
      rw [List.filter_cons, heq_f]
      have hlen_c : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
      rw [hlen_c]
      cases hdec : decide (a + 2 ∈ a :: b :: rest)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        have hlen_f : (a :: (b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest))).length =
                      ((b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest))).length + 1 := rfl
        rw [hlen_f]; omega

private theorem sorted_parity_step2_of_eq :
    ∀ (L : List Nat),
      L.Pairwise (· < ·) ->
      (∀ a ∈ L, ∀ b ∈ L, a % 2 = b % 2) ->
      L ≠ [] ->
      (L.filter (fun i => decide ((i + 2) ∈ L))).length + 1 = L.length ->
      ∀ x ∈ L, ∀ y ∈ L, x < y -> x + 2 ∈ L := by
  intro L
  induction L with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons a t ih =>
    intro hpw hpar _ heq
    cases t with
    | nil =>
      intro x hx y hy hxy
      simp at hx hy; subst hx; subst hy; omega
    | cons b rest =>
      have hpw_c := List.pairwise_cons.mp hpw
      have hpw_t : (b :: rest).Pairwise (· < ·) := hpw_c.2
      have hpar_t : ∀ x ∈ b :: rest, ∀ y ∈ b :: rest, x % 2 = y % 2 :=
        fun x hx y hy => hpar x (by simp [hx]) y (by simp [hy])
      have hle_t : ((b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest))).length + 1 ≤ (b :: rest).length := by
        rcases twoStep_le_of_sorted_parity (b :: rest) hpw_t hpar_t with h | h
        · exact h
        · simp at h
      have heq_f : (b :: rest).filter (fun i => decide (i + 2 ∈ a :: b :: rest)) =
                   (b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest)) := by
        apply List.filter_congr
        intro x hx
        have hax : a < x := hpw_c.1 x hx
        have hne : x + 2 ≠ a := by omega
        simp [hne]
      rw [List.filter_cons, heq_f] at heq
      have hlen_c : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
      rw [hlen_c] at heq
      have ha2 : a + 2 ∈ a :: b :: rest := by
        cases hdec : decide (a + 2 ∈ a :: b :: rest)
        · rw [hdec] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
        · exact of_decide_eq_true hdec
      have heq_t : ((b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest))).length + 1 = (b :: rest).length := by
        rw [decide_eq_true ha2] at heq
        simp only [↓reduceIte] at heq
        have hlen_f : (a :: (b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest))).length =
                      ((b :: rest).filter (fun i => decide (i + 2 ∈ b :: rest))).length + 1 := rfl
        rw [hlen_f] at heq; omega
      intro x hx y hy hxy
      rw [List.mem_cons] at hx hy
      rcases hx with rfl | hxt
      · exact ha2
      · rcases hy with rfl | hyt
        · have := hpw_c.1 x hxt; omega
        · exact List.mem_cons_of_mem a (ih hpw_t hpar_t (by simp) heq_t x hxt y hyt hxy)

/-- For a cycle of length 42, any nonempty subset `L ⊆ 0..41` of constant parity with `L.length <= 8`
    satisfies `|{i ∈ L : (i + 2) % 42 ∈ L}| + 1 <= L.length`. -/
private theorem twoStepCyc_le_of_small {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ i ∈ L, i < 42)
    (hpar : ∀ a ∈ L, ∀ b ∈ L, a % 2 = b % 2)
    (hne : L ≠ []) (hsmall : L.length ≤ 8) :
    (L.filter (fun i => decide (((i + 2) % 42) ∈ L))).length + 1 ≤ L.length := by
  -- If every i ∈ L had (i + 2) % 42 ∈ L, then starting from L[0], all 21 residues of that parity would lie in L!
  by_cases hall : ∀ i ∈ L, (i + 2) % 42 ∈ L
  · exfalso
    cases L with
    | nil => exact hne rfl
    | cons a rest =>
      have ha_in : a ∈ a :: rest := by simp
      have ha_lt : a < 42 := hlt a ha_in
      have hstep : ∀ k, (a + 2 * k) % 42 ∈ a :: rest := by
        intro k
        induction k with
        | zero => simp [Nat.mod_eq_of_lt ha_lt]
        | succ k ih =>
          have h1 := hall ((a + 2 * k) % 42) ih
          have hmod : ((a + 2 * k) % 42 + 2) % 42 = (a + 2 * (k + 1)) % 42 := by
            have : a + 2 * (k + 1) = (a + 2 * k) + 2 := by omega
            rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rwa [hmod] at h1
      let seq := (List.range 9).map (fun k => (a + 2 * k) % 42)
      have hseq_nd : seq.Nodup := by
        have hpw : (List.range 9).Pairwise (fun k1 k2 => (a + 2 * k1) % 42 ≠ (a + 2 * k2) % 42) := by
          apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range)
          intro k1 k2 hk1 hk2 hlt heq
          rw [List.mem_range] at hk1 hk2
          -- Since 0 <= k1 < k2 < 9, 2 <= 2*(k2 - k1) <= 16 < 42, so (a + 2*k1) % 42 != (a + 2*k2) % 42!
          have h1 : (a + 2 * k1) % 42 = if a + 2 * k1 < 42 then a + 2 * k1 else a + 2 * k1 - 42 := by
            by_cases hlt1 : a + 2 * k1 < 42
            · simp only [hlt1, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt1
            · simp only [hlt1, ↓reduceIte]; exact mod_sub_of_ge (by omega) (by omega)
          have h2 : (a + 2 * k2) % 42 = if a + 2 * k2 < 42 then a + 2 * k2 else a + 2 * k2 - 42 := by
            by_cases hlt2 : a + 2 * k2 < 42
            · simp only [hlt2, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt2
            · simp only [hlt2, ↓reduceIte]; exact mod_sub_of_ge (by omega) (by omega)
          rw [h1, h2] at heq
          split at heq <;> split at heq <;> omega
        exact List.pairwise_map.mpr hpw
      have hseq_sub : ∀ x ∈ seq, x ∈ a :: rest := by
        intro x hx
        simp only [seq, List.mem_map, List.mem_range] at hx
        obtain ⟨k, _, rfl⟩ := hx
        exact hstep k
      have hle := nodup_length_le_of_subset hseq_nd hseq_sub
      simp only [seq, List.length_map, List.length_range] at hle
      omega
  · -- Some x ∈ L has (x + 2) % 42 ∉ L, so filter drops at least x!
    have hex : ∃ x ∈ L, ¬ ((x + 2) % 42 ∈ L) := by
      -- Constructive search over L
      have hneg : (L.filter (fun i => !decide ((i + 2) % 42 ∈ L))).length > 0 := by
        by_cases h0 : (L.filter (fun i => !decide ((i + 2) % 42 ∈ L))).length = 0
        · exfalso; apply hall; intro i hi
          have hnil := List.eq_nil_of_length_eq_zero h0
          by_cases hm : (i + 2) % 42 ∈ L
          · exact hm
          · have : i ∈ L.filter (fun j => !decide ((j + 2) % 42 ∈ L)) :=
              List.mem_filter.mpr ⟨hi, by simp [hm]⟩
            rw [hnil] at this; cases this
        · omega
      cases hf : L.filter (fun i => !decide ((i + 2) % 42 ∈ L)) with
      | nil => rw [hf] at hneg; simp at hneg
      | cons x _ =>
        have hx := List.mem_filter.mp (by rw [hf]; simp : x ∈ L.filter (fun i => !decide ((i + 2) % 42 ∈ L)))
        exact ⟨x, hx.1, by simpa using hx.2⟩
    obtain ⟨x, hxL, hxn⟩ := hex
    have hsplit : ∀ (p : Nat -> Bool) (l : List Nat),
        (l.filter p).length + (l.filter (fun i => !p i)).length = l.length := by
      intro p l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.filter_cons, List.filter_cons, List.length_cons]
        cases p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have hsp := hsplit (fun i => decide ((i + 2) % 42 ∈ L)) L
    have hge1 : 1 ≤ (L.filter (fun i => !decide ((i + 2) % 42 ∈ L))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hxL, by simp [hxn]⟩)
    omega

/-! ### Part 4B: Double Counting on `Q_8` (Eliminates `C_42`, Proves Tightness of `P_42`) -/

private theorem nbr_count_Q8 {v : Nat} (hv : v < 256) :
    ((List.range 256).filter (fun z => decide (adjQ 8 z v))).length = 8 := by
  let nbrs := (List.range 8).map (fun b => v ^^^ 2 ^ b)
  have hnd : nbrs.Nodup :=
    nodup_map_of_inj (fun a b h => two_pow_inj (xor_cancel_left h)) List.nodup_range
  have h1 : ((List.range 256).filter (fun z => decide (adjQ 8 z v))).length ≤ nbrs.length := by
    apply nodup_length_le_of_subset (nodup_filter _ List.nodup_range)
    intro z hz
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hz
    have hm := (mem_closedNbrQ8_iff hv hz.1).mpr (Or.inr hz.2)
    simp only [closedNbrQ8, List.mem_cons] at hm
    rcases hm with rfl | hmem
    · exact absurd hz.2 adjQ_irrefl
    · exact hmem
  have h2 : nbrs.length ≤ ((List.range 256).filter (fun z => decide (adjQ 8 z v))).length := by
    apply nodup_length_le_of_subset hnd
    intro z hz
    simp only [nbrs, List.mem_map, List.mem_range] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    have hlt : v ^^^ 2 ^ b < 256 := Nat.xor_lt_two_pow hv (Nat.pow_lt_pow_right (by omega) hb)
    have hadj : adjQ 8 (v ^^^ 2 ^ b) v := by
      unfold adjQ hammingDist
      rw [Nat.xor_comm v (2 ^ b), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      exact popcount_two_pow hb
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, decide_eq_true hadj⟩
  have hlen : nbrs.length = 8 := by simp [nbrs]
  omega

private theorem common_nbr_count_ge2 {u v w : Nat}
    (hu : u < 256) (hv : v < 256) (hw : w < 256)
    (huv : adjQ 8 u v) (hvw : adjQ 8 v w) (huw : u ≠ w) :
    2 ≤ ((List.range 256).filter (fun z => decide (adjQ 8 z u) && decide (adjQ 8 z w))).length := by
  let q := u ^^^ v ^^^ w
  have hq_lt : q < 256 := xor_lt_256 (xor_lt_256 hu hv) hw
  have hqu : adjQ 8 q u := by
    unfold adjQ hammingDist
    have h : q ^^^ u = v ^^^ w := by
      show (u ^^^ v ^^^ w) ^^^ u = v ^^^ w
      rw [Nat.xor_comm (u ^^^ v) w, Nat.xor_assoc, Nat.xor_comm u v, Nat.xor_assoc,
          Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
    rw [h]; exact hvw
  have hqw : adjQ 8 q w := by
    unfold adjQ hammingDist
    have h : q ^^^ w = u ^^^ v := by
      show (u ^^^ v ^^^ w) ^^^ w = u ^^^ v
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [h]; exact huv
  have hv_ne_q : v ≠ q := fun h => by
    have h1 : q ^^^ v = u ^^^ w := by
      show (u ^^^ v ^^^ w) ^^^ v = u ^^^ w
      rw [Nat.xor_assoc, Nat.xor_comm w v, ← Nat.xor_assoc, Nat.xor_assoc u v v,
          Nat.xor_self, Nat.xor_zero]
    rw [← h, Nat.xor_self] at h1; exact huw (xor_eq_zero_imp h1.symm)
  have hnd : [v, q].Nodup := by simp [hv_ne_q]
  have hle := nodup_length_le_of_subset hnd (l₂ := (List.range 256).filter (fun z => decide (adjQ 8 z u) && decide (adjQ 8 z w)))
    (fun z hz => by
      simp at hz; rcases hz with rfl | rfl
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hv, by simp [adjQ_symm huv, hvw]⟩
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hq_lt, by simp [hqu, hqw]⟩)
  simpa using hle

set_option maxHeartbeats 1500000 in
/-- Core parity-interval reduction: any size-42 CDS `S` in `Q_8` is an induced path `P_42`
    whose every vertex `z < 256` has `1 <= |I(z)| <= 2` and consecutive parity interval `I(z)`. -/
private theorem cds_Q8_42_tight_path {S : List Nat} (hS : IsCDS_Q 8 S) (hlen : S.length = 42) :
    ∃ c : List Nat, ∃ (hclen : c.length = 42),
      c.Nodup ∧ (∀ x, x ∈ c <-> x ∈ S) ∧
      (∀ i (hi : i + 1 < 42), adjQ 8 (c[i]'(by omega)) (c[i + 1]'(by omega))) ∧
      (∀ v ∈ S, adjQ 8 (c[0]'(by omega)) v -> v = c[1]'(by omega)) ∧
      (∀ z, z < 256 ->
        let Iz := (List.range 42).filter (fun i => decide (adjQ 8 z (c.getD i 0)))
        Iz.length ≤ 2 ∧ (∀ i ∈ Iz, ∀ j ∈ Iz, i < j -> i + 2 ∈ Iz)) := by
  obtain ⟨c, hclen, hcnd, hciff, hcadj, hpath_or_cyc⟩ := exists_path_or_cycle_Q8_42 hS hlen
  have hclt : ∀ i (hi : i < 42), c[i]'(by omega) < 256 := fun i hi =>
    hS.in_bounds _ ((hciff _).mp (List.getElem_mem (by omega)))
  have hcgetD : ∀ i (hi : i < 42), c.getD i 0 = c[i]'(by omega) := fun i hi => by
    simp [List.getD_eq_getElem?_getD, hclen, hi]
  -- Parity along c
  have hcpar : ∀ k (hk : k < 42),
      popcount 8 (c[k]'(by omega)) % 2 = (popcount 8 (c[0]'(by omega)) + k) % 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hadj := hcadj k hk
      unfold adjQ at hadj
      have hp := hammingDist_parity 8 (c[k]'(by omega)) (c[k + 1]'(by omega))
      rw [hadj] at hp
      have ih' := ih (by omega)
      omega
  let I : Nat -> List Nat := fun z => (List.range 42).filter (fun i => decide (adjQ 8 z (c.getD i 0)))
  have hI_mem : ∀ z i, i ∈ I z <-> i < 42 ∧ adjQ 8 z (c.getD i 0) := by
    intro z i; simp [I]
  have hI_pw : ∀ z, (I z).Pairwise (· < ·) := fun z =>
    List.Pairwise.filter _ List.pairwise_lt_range
  have hI_nd : ∀ z, (I z).Nodup := fun z => nodup_filter _ List.nodup_range
  have hI_par : ∀ z, ∀ a ∈ I z, ∀ b ∈ I z, a % 2 = b % 2 := by
    intro z a ha b hb
    obtain ⟨ha42, haz⟩ := (hI_mem z a).mp ha
    obtain ⟨hb42, hbz⟩ := (hI_mem z b).mp hb
    rw [hcgetD a ha42] at haz; rw [hcgetD b hb42] at hbz
    have hpa := hammingDist_parity 8 z (c[a]'(by omega))
    have hpb := hammingDist_parity 8 z (c[b]'(by omega))
    unfold adjQ at haz hbz
    rw [haz] at hpa; rw [hbz] at hpb
    have hca := hcpar a ha42; have hcb := hcpar b hb42
    omega
  have hI_pos : ∀ z, z < 256 -> 1 ≤ (I z).length := by
    intro z hz
    obtain ⟨v, hvS, hdom⟩ := hS.dominating z hz
    rcases hdom with rfl | hadj
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hciff z).mpr hvS)
      by_cases hi0 : i = 0
      · subst hi0
        have hm : 1 ∈ I (c[0]'hi) := (hI_mem _ 1).mpr ⟨by omega, by rw [hcgetD 1 (by omega)]; exact hcadj 0 (by omega)⟩
        exact List.length_pos_of_mem hm
      · have hm : i - 1 ∈ I (c[i]'hi) := (hI_mem _ (i - 1)).mpr ⟨by omega, by
          rw [hcgetD (i - 1) (by omega)]
          have h1 := hcadj (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          exact adjQ_symm (by simpa [heq] using h1)⟩
        exact List.length_pos_of_mem hm
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hciff v).mpr hvS)
      have hm : i ∈ I z := (hI_mem z i).mpr ⟨by omega, by rw [hcgetD i (by omega)]; exact hadj⟩
      exact List.length_pos_of_mem hm
  have hI_le8 : ∀ z, z < 256 -> (I z).length ≤ 8 := by
    intro z hz
    -- Map i ∈ I z to c.getD i 0, an injective list of neighbors of z in Q_8 (which has 8 neighbors)
    have hmap_nd : ((I z).map (fun i => c.getD i 0)).Nodup := by
      have hpw : (I z).Pairwise (fun i j => c.getD i 0 ≠ c.getD j 0) := by
        apply List.Pairwise.imp_of_mem _ (hI_pw z)
        intro a b ha hb hlt heq
        have ha42 := ((hI_mem z a).mp ha).1; have hb42 := ((hI_mem z b).mp hb).1
        rw [hcgetD a ha42, hcgetD b hb42] at heq
        have := nodup_getElem_inj hcnd (by omega) (by omega) heq; omega
      exact List.pairwise_map.mpr hpw
    have hle := nodup_length_le_of_subset hmap_nd (l₂ := (List.range 8).map (fun b => z ^^^ 2 ^ b))
      (fun x hx => by
        simp only [List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        obtain ⟨hi42, hadj⟩ := (hI_mem z i).mp hi
        have hlt : c.getD i 0 < 256 := by rw [hcgetD i hi42]; exact hclt i hi42
        have hm := (mem_closedNbrQ8_iff hz hlt).mpr (Or.inr (adjQ_symm hadj))
        simp only [closedNbrQ8, List.mem_cons] at hm
        rcases hm with heq | hmem
        · exact absurd (heq ▸ hadj) adjQ_irrefl
        · exact hmem)
    simp at hle; exact hle
  -- Total sum of |I(z)| over z < 256 is 336!
  have hsum_I : ((List.range 256).map (fun z => (I z).length)).sum = 336 := by
    have hswap := sum_filter_swap (List.range 256) (List.range 42)
      (fun z i => decide (adjQ 8 z (c.getD i 0)))
    change ((List.range 256).map (fun z => (I z).length)).sum = 336
    rw [hswap]
    have hconst : (List.range 42).map (fun i => ((List.range 256).filter (fun z => decide (adjQ 8 z (c.getD i 0)))).length) =
                  (List.range 42).map (fun _ => 8) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [hcgetD i hi]
      exact nbr_count_Q8 (hclt i hi)
    rw [hconst, sum_const_map, List.length_range]
  have hsum_sub1 : ((List.range 256).map (fun z => (I z).length - 1)).sum = 80 := by
    have h1 := sum_sub_one (l := List.range 256) (f := fun z => (I z).length)
      (fun z hz => hI_pos z (List.mem_range.mp hz))
    rw [List.length_range, hsum_I] at h1; omega
  -- Case split: eliminate cycle C_42 via 84 <= 80 contradiction!
  rcases hpath_or_cyc with hdeg0 | hcyc
  · -- Path P_42: 80 <= sum_z twoStep(I z) <= sum_z (|I z| - 1) = 80!
    let twoStep : Nat -> Nat := fun z => ((I z).filter (fun i => decide (i + 2 ∈ I z))).length
    have hts_le : ∀ z ∈ List.range 256, twoStep z ≤ (I z).length - 1 := by
      intro z hz
      have hpos := hI_pos z (List.mem_range.mp hz)
      have hle := twoStep_le_of_sorted_parity (I z) (hI_pw z) (hI_par z)
      rcases hle with h | hnil
      · dsimp only [twoStep]; omega
      · rw [hnil] at hpos; simp at hpos
    -- Rewrite twoStep z as filter over List.range 40!
    have hts_eq : ∀ z, twoStep z =
        ((List.range 40).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD (i + 2) 0)))).length := by
      intro z
      have hnd1 : ((I z).filter (fun i => decide (i + 2 ∈ I z))).Nodup := nodup_filter _ (hI_nd z)
      have hnd2 : ((List.range 40).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD (i + 2) 0)))).Nodup :=
        nodup_filter _ List.nodup_range
      have h1 : twoStep z ≤ ((List.range 40).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD (i + 2) 0)))).length := by
        apply nodup_length_le_of_subset hnd1
        intro i hi
        simp only [List.mem_filter, decide_eq_true_eq, hI_mem] at hi
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hi.1.2, decide_eq_true hi.2.2⟩⟩
      have h2 : ((List.range 40).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD (i + 2) 0)))).length ≤ twoStep z := by
        apply nodup_length_le_of_subset hnd2
        intro i hi
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hi
        exact List.mem_filter.mpr ⟨(hI_mem z i).mpr ⟨by omega, hi.2.1⟩,
          decide_eq_true ((hI_mem z (i + 2)).mpr ⟨by omega, hi.2.2⟩)⟩
      omega
    have hsum_ts_ge80 : 80 ≤ ((List.range 256).map twoStep).sum := by
      have hcongr : (List.range 256).map twoStep =
          (List.range 256).map (fun z => ((List.range 40).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD (i + 2) 0)))).length) := by
        apply List.map_congr_left; intro z _; exact hts_eq z
      rw [hcongr, sum_filter_swap]
      have hge2 : ∀ i ∈ List.range 40,
          2 ≤ ((List.range 256).filter (fun z => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD (i + 2) 0)))).length := by
        intro i hi
        rw [List.mem_range] at hi
        rw [hcgetD i (by omega), hcgetD (i + 2) (by omega)]
        have hne : c[i]'(by omega) ≠ c[i + 2]'(by omega) := fun heq => by
          have := nodup_getElem_inj hcnd (by omega) (by omega) heq; omega
        exact common_nbr_count_ge2 (hclt i (by omega)) (hclt (i + 1) (by omega)) (hclt (i + 2) (by omega))
          (hcadj i (by omega)) (hcadj (i + 1) (by omega)) hne
      have hsum_ge := sum_le_sum hge2
      rw [sum_const_map, List.length_range] at hsum_ge
      exact hsum_ge
    have hsum_ts_le80 : ((List.range 256).map twoStep).sum ≤ 80 := by
      rw [← hsum_sub1]; exact sum_le_sum hts_le
    have hsum_ts_eq : ((List.range 256).map twoStep).sum = ((List.range 256).map (fun z => (I z).length - 1)).sum := by
      omega
    have hall_eq : ∀ z, z < 256 -> twoStep z = (I z).length - 1 := fun z hz =>
      forall_eq_of_sum_eq hts_le hsum_ts_eq z (List.mem_range.mpr hz)
    have hstep2_all : ∀ z, z < 256 -> ∀ i ∈ I z, ∀ j ∈ I z, i < j -> i + 2 ∈ I z := by
      intro z hz
      have hpos := hI_pos z hz
      have hne : I z ≠ [] := fun h => by rw [h] at hpos; simp at hpos
      have heq := hall_eq z hz
      dsimp only [twoStep] at heq
      exact sorted_parity_step2_of_eq (I z) (hI_pw z) (hI_par z) hne (by omega)
    -- Prove |I z| <= 2 for every z < 256!
    have hlen_le2 : ∀ z, z < 256 -> (I z).length ≤ 2 := by
      intro z hz
      apply Classical.byContradiction
      intro hgt
      have hge3 : 3 ≤ (I z).length := by omega
      let i0 := (I z)[0]'(by omega)
      let i1 := (I z)[1]'(by omega)
      let i2 := (I z)[2]'(by omega)
      have hi0_m : i0 ∈ I z := List.getElem_mem _
      have hi1_m : i1 ∈ I z := List.getElem_mem _
      have hi2_m : i2 ∈ I z := List.getElem_mem _
      have hlt01 : i0 < i1 := List.pairwise_iff_getElem.mp (hI_pw z) 0 1 (by omega) (by omega) (by omega)
      have hlt12 : i1 < i2 := List.pairwise_iff_getElem.mp (hI_pw z) 1 2 (by omega) (by omega) (by omega)
      have hpar01 : i0 % 2 = i1 % 2 := hI_par z i0 hi0_m i1 hi1_m
      have hpar12 : i1 % 2 = i2 % 2 := hI_par z i1 hi1_m i2 hi2_m
      -- Since i0 < i1, i0 + 2 ∈ I z; since i0 < i0 + 2 <= i1 and I z is sorted, i1 = i0 + 2!
      have hi02_m : i0 + 2 ∈ I z := hstep2_all z hz i0 hi0_m i1 hi1_m hlt01
      have hi1_eq : i1 = i0 + 2 := by
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hi02_m
        by_cases hk0 : k = 0
        · subst hk0; change i0 = i0 + 2 at hkeq; omega
        · by_cases hk1 : k = 1
          · subst hk1; exact hkeq
          · have hlt := List.pairwise_iff_getElem.mp (hI_pw z) 1 k (by omega) hk (by omega)
            rw [hkeq] at hlt; change i1 < i0 + 2 at hlt; omega
      have hi04_m : i0 + 4 ∈ I z := by
        have h := hstep2_all z hz i1 hi1_m i2 hi2_m hlt12
        rwa [hi1_eq] at h
      obtain ⟨h0_42, hz0⟩ := (hI_mem z i0).mp hi0_m
      obtain ⟨h2_42, hz2⟩ := (hI_mem z (i0 + 2)).mp hi02_m
      obtain ⟨h4_42, hz4⟩ := (hI_mem z (i0 + 4)).mp hi04_m
      rw [hcgetD i0 h0_42] at hz0
      rw [hcgetD (i0 + 2) h2_42] at hz2
      rw [hcgetD (i0 + 4) h4_42] at hz4
      let u0 := c[i0]'(by omega)
      let u2 := c[i0 + 2]'(by omega)
      let u4 := c[i0 + 4]'(by omega)
      have hu0_lt : u0 < 256 := hclt i0 h0_42
      have hu2_lt : u2 < 256 := hclt (i0 + 2) h2_42
      have hu4_lt : u4 < 256 := hclt (i0 + 4) h4_42
      have hne04 : u0 ≠ u4 := fun heq => by have := nodup_getElem_inj hcnd (by omega) (by omega) heq; omega
      have hne02 : u0 ≠ u2 := fun heq => by have := nodup_getElem_inj hcnd (by omega) (by omega) heq; omega
      have hne24 : u2 ≠ u4 := fun heq => by have := nodup_getElem_inj hcnd (by omega) (by omega) heq; omega
      let w := u0 ^^^ z ^^^ u4
      have hw_lt : w < 256 := xor_lt_256 (xor_lt_256 hu0_lt hz) hu4_lt
      have hw0 : adjQ 8 w u0 := by
        unfold adjQ hammingDist
        have h : w ^^^ u0 = z ^^^ u4 := by
          show (u0 ^^^ z ^^^ u4) ^^^ u0 = z ^^^ u4
          rw [Nat.xor_comm (u0 ^^^ z) u4, Nat.xor_assoc, Nat.xor_comm u0 z, Nat.xor_assoc,
              Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
        rw [h]; exact hz4
      have hw4 : adjQ 8 w u4 := by
        unfold adjQ hammingDist
        have h : w ^^^ u4 = u0 ^^^ z := by
          show (u0 ^^^ z ^^^ u4) ^^^ u4 = u0 ^^^ z
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [h]; exact adjQ_symm hz0
      have hw_ne_z : w ≠ z := fun heq => by
        have h : w ^^^ z = u0 ^^^ u4 := by
          show (u0 ^^^ z ^^^ u4) ^^^ z = u0 ^^^ u4
          rw [Nat.xor_assoc, Nat.xor_comm u4 z, ← Nat.xor_assoc, Nat.xor_assoc u0 z z,
              Nat.xor_self, Nat.xor_zero]
        rw [heq, Nat.xor_self] at h; exact hne04 (xor_eq_zero_imp h.symm)
      have hw0_in : i0 ∈ I w := (hI_mem w i0).mpr ⟨h0_42, by rw [hcgetD i0 h0_42]; exact hw0⟩
      have hw4_in : i0 + 4 ∈ I w := (hI_mem w (i0 + 4)).mpr ⟨h4_42, by rw [hcgetD (i0 + 4) h4_42]; exact hw4⟩
      have hw2_in : i0 + 2 ∈ I w := hstep2_all w hw_lt i0 hw0_in (i0 + 4) hw4_in (by omega)
      have hw2 : adjQ 8 w u2 := by
        have h := ((hI_mem w (i0 + 2)).mp hw2_in).2
        rwa [hcgetD (i0 + 2) h2_42] at h
      -- Now z != w are BOTH adjacent to u0, u2, u4 -> contradicts quad_common_nbr_unique!
      have hq1 := quad_common_nbr_unique (d := 8) hz hu0_lt hw_lt hu2_lt hz0 (adjQ_symm hw0) hw_ne_z.symm hz2 hw2
      have hq2 := quad_common_nbr_unique (d := 8) hz hu0_lt hw_lt hu4_lt hz0 (adjQ_symm hw0) hw_ne_z.symm hz4 hw4
      rcases hq1 with h20 | h2eq
      · exact hne02 h20.symm
      · rcases hq2 with h40 | h4eq
        · exact hne04 h40.symm
        · exact hne24 (h2eq.trans h4eq.symm)
    exact ⟨c, hclen, hcnd, hciff, hcadj, hdeg0, fun z hz => ⟨hlen_le2 z hz, hstep2_all z hz⟩⟩
  · -- Cycle C_42: 84 <= sum_z twoStepCyc(I z) <= sum_z (|I z| - 1) = 80 -> CONTRADICTION!
    exfalso
    let twoStepCyc : Nat -> Nat := fun z => ((I z).filter (fun i => decide (((i + 2) % 42) ∈ I z))).length
    have hts_le : ∀ z ∈ List.range 256, twoStepCyc z ≤ (I z).length - 1 := by
      intro z hz
      have hz256 := List.mem_range.mp hz
      have hpos := hI_pos z hz256
      have hne : I z ≠ [] := fun h => by rw [h] at hpos; simp at hpos
      have hle := twoStepCyc_le_of_small (hI_nd z) (fun i hi => ((hI_mem z i).mp hi).1)
        (hI_par z) hne (hI_le8 z hz256)
      dsimp only [twoStepCyc]; omega
    have hts_eq : ∀ z, twoStepCyc z =
        ((List.range 42).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD ((i + 2) % 42) 0)))).length := by
      intro z
      have hnd1 : ((I z).filter (fun i => decide ((i + 2) % 42 ∈ I z))).Nodup := nodup_filter _ (hI_nd z)
      have hnd2 : ((List.range 42).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD ((i + 2) % 42) 0)))).Nodup :=
        nodup_filter _ List.nodup_range
      have h1 : twoStepCyc z ≤ ((List.range 42).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD ((i + 2) % 42) 0)))).length := by
        apply nodup_length_le_of_subset hnd1
        intro i hi
        simp only [List.mem_filter, decide_eq_true_eq, hI_mem] at hi
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hi.1.1,
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hi.1.2, decide_eq_true hi.2.2⟩⟩
      have h2 : ((List.range 42).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD ((i + 2) % 42) 0)))).length ≤ twoStepCyc z := by
        apply nodup_length_le_of_subset hnd2
        intro i hi
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hi
        exact List.mem_filter.mpr ⟨(hI_mem z i).mpr ⟨hi.1, hi.2.1⟩,
          decide_eq_true ((hI_mem z ((i + 2) % 42)).mpr ⟨Nat.mod_lt _ (by omega), hi.2.2⟩)⟩
      omega
    have hsum_ge84 : 84 ≤ ((List.range 256).map twoStepCyc).sum := by
      have hcongr : (List.range 256).map twoStepCyc =
          (List.range 256).map (fun z => ((List.range 42).filter (fun i => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD ((i + 2) % 42) 0)))).length) := by
        apply List.map_congr_left; intro z _; exact hts_eq z
      rw [hcongr, sum_filter_swap]
      have hstep_cyc : ∀ i (hi : i < 42), adjQ 8 (c[i]'(by omega)) (c[(i + 1) % 42]'(by have := Nat.mod_lt (i + 1) (by omega : 0 < 42); omega)) := by
        intro i hi
        by_cases hlt : i + 1 < 42
        · have hm : (i + 1) % 42 = i + 1 := Nat.mod_eq_of_lt hlt
          have hg : c[(i + 1) % 42]'(by have := Nat.mod_lt (i + 1) (by omega : 0 < 42); omega) = c[i + 1]'(by omega) := by congr 1
          rw [hg]; exact hcadj i hlt
        · have heq : i = 41 := by omega
          subst heq; exact hcyc
      have hge2 : ∀ i ∈ List.range 42,
          2 ≤ ((List.range 256).filter (fun z => decide (adjQ 8 z (c.getD i 0)) && decide (adjQ 8 z (c.getD ((i + 2) % 42) 0)))).length := by
        intro i hi
        rw [List.mem_range] at hi
        have h1lt : (i + 1) % 42 < 42 := Nat.mod_lt _ (by omega)
        have h2lt : (i + 2) % 42 < 42 := Nat.mod_lt _ (by omega)
        rw [hcgetD i hi, hcgetD ((i + 2) % 42) h2lt]
        have hne : c[i]'(by omega) ≠ c[(i + 2) % 42]'(by omega) := fun heq => by
          have := nodup_getElem_inj hcnd (by omega) (by omega) heq
          by_cases hlt : i + 2 < 42
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · rw [mod_sub_of_ge (by omega) (by omega)] at this; omega
        have hstep2 : adjQ 8 (c[(i + 1) % 42]'(by omega)) (c[(i + 2) % 42]'(by omega)) := by
          have h := hstep_cyc ((i + 1) % 42) h1lt
          have hmod : ((i + 1) % 42 + 1) % 42 = (i + 2) % 42 := by rw [Nat.mod_add_mod]
          have hg : c[((i + 1) % 42 + 1) % 42]'(by have := Nat.mod_lt ((i + 1) % 42 + 1) (by omega : 0 < 42); omega) =
                    c[(i + 2) % 42]'(by omega) := by congr 1
          rwa [hg] at h
        exact common_nbr_count_ge2 (hclt i hi) (hclt ((i + 1) % 42) h1lt) (hclt ((i + 2) % 42) h2lt)
          (hstep_cyc i hi) hstep2 hne
      have hsum_ge := sum_le_sum hge2
      rw [sum_const_map, List.length_range] at hsum_ge
      exact hsum_ge
    have hsum_le80 : ((List.range 256).map twoStepCyc).sum ≤ 80 := by
      rw [← hsum_sub1]; exact sum_le_sum hts_le
    omega

/-! ### Part 5: `Aut(Q_8)` Normalization and Main Theorem `gamma_c_Q8_lower_43` -/

/-- Apply bit permutation `perm` (sending input bit `i` to output bit `perm[i]`) to `w`. -/
private def permBits (perm : List Nat) (w : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => if w.testBit i then acc ||| (1 <<< perm.getD i 0) else acc) 0

private theorem permBits_step (perm : List Nat) (w : Nat) :
    ∀ (k : Nat) (acc : Nat),
      ((List.range k).foldl (fun a i => if w.testBit i then a ||| (1 <<< perm.getD i 0) else a) acc).testBit b =
      (acc.testBit b || (List.range k).any (fun i => w.testBit i && decide (perm.getD i 0 = b))) := by
  intro k
  induction k with
  | zero => intro acc; simp
  | succ k ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases hw : w.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false]
      exact ih acc
    · simp only [↓reduceIte, Bool.true_and, testBit_or_shiftLeft_one]
      rw [ih acc, Bool.or_assoc]

private theorem permBits_testBit {perm : List Nat}
    (hplen : perm.length = 8) (hpnd : perm.Nodup) (_hplt : ∀ i, i < 8 -> perm.getD i 0 < 8)
    (w : Nat) (i : Nat) (hi : i < 8) :
    (permBits perm w).testBit (perm.getD i 0) = w.testBit i := by
  unfold permBits
  rw [permBits_step]
  simp only [Nat.zero_testBit, Bool.false_or]
  have hgetD : ∀ j (hj : j < 8), perm.getD j 0 = perm[j]'(by omega) := fun j hj => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < perm.length), Option.getD_some]
  cases hw : w.testBit i
  · apply Bool.eq_false_iff.mpr
    intro htrue
    rw [List.any_eq_true] at htrue
    obtain ⟨j, hj, hcond⟩ := htrue
    rw [List.mem_range] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rw [hgetD j hj, hgetD i hi] at hcond
    have hjeq : j = i := nodup_getElem_inj hpnd (by rw [hplen]; exact hj) (by rw [hplen]; exact hi) hcond.2
    subst hjeq; rw [hw] at hcond; exact Bool.noConfusion hcond.1
  · rw [List.any_eq_true]
    exact ⟨i, List.mem_range.mpr hi, by simp [hw]⟩

private theorem permBits_lt_256 {perm : List Nat}
    (hplt : ∀ i, i < 8 -> perm.getD i 0 < 8) (w : Nat) : permBits perm w < 256 := by
  have hfold : ∀ (k : Nat) (acc : Nat), k ≤ 8 -> acc < 256 ->
      (List.range k).foldl (fun a i => if w.testBit i then a ||| (1 <<< perm.getD i 0) else a) acc < 256 := by
    intro k
    induction k with
    | zero => intro acc _ ha; simpa using ha
    | succ k ih =>
      intro acc hk ha
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih acc (by omega) ha
      cases w.testBit k
      · simpa using hprev
      · simp only [↓reduceIte]
        have hsh : 1 <<< perm.getD k 0 < 256 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) (hplt k (by omega))
        exact or_lt_256 hprev hsh
  exact hfold 8 0 (Nat.le_refl _) (by omega)

private theorem permBits_xor {perm : List Nat}
    (hplen : perm.length = 8) (hpnd : perm.Nodup) (hplt : ∀ i, i < 8 -> perm.getD i 0 < 8)
    (u v : Nat) : permBits perm (u ^^^ v) = permBits perm u ^^^ permBits perm v := by
  have hsurj : ∀ b, b < 8 -> ∃ i, i < 8 ∧ perm.getD i 0 = b := by
    intro b hb
    have hmem : b ∈ perm := by
      apply Classical.byContradiction
      intro hnb
      have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hnb, hpnd⟩) (l₂ := List.range 8)
        (fun x hx => by
          simp at hx; rcases hx with rfl | hx'
          · exact List.mem_range.mpr hb
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
            have h1 := hplt j (by omega)
            simp [List.getD_eq_getElem?_getD, hplen, show j < 8 by omega] at h1
            exact List.mem_range.mpr h1)
      simp [hplen] at hle
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    refine ⟨i, by omega, ?_⟩
    simp [List.getD_eq_getElem?_getD, hplen, show i < 8 by omega, heq]
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8
  · obtain ⟨i, hi, rfl⟩ := hsurj b hb
    rw [Nat.testBit_xor, permBits_testBit hplen hpnd hplt (u ^^^ v) i hi,
        permBits_testBit hplen hpnd hplt u i hi,
        permBits_testBit hplen hpnd hplt v i hi, Nat.testBit_xor]
  · have h1 := testBit_ge8_of_lt_256 (permBits_lt_256 hplt (u ^^^ v)) (by omega : 8 ≤ b)
    have h2 := testBit_ge8_of_lt_256 (permBits_lt_256 hplt u) (by omega : 8 ≤ b)
    have h3 := testBit_ge8_of_lt_256 (permBits_lt_256 hplt v) (by omega : 8 ≤ b)
    rw [Nat.testBit_xor, h1, h2, h3]; rfl

private theorem permBits_two_pow {perm : List Nat}
    (hplen : perm.length = 8) (hpnd : perm.Nodup) (hplt : ∀ i, i < 8 -> perm.getD i 0 < 8)
    (i : Nat) (hi : i < 8) : permBits perm (2 ^ i) = 2 ^ (perm.getD i 0) := by
  have hsurj : ∀ b, b < 8 -> ∃ j, j < 8 ∧ perm.getD j 0 = b := by
    intro b hb
    have hmem : b ∈ perm := by
      apply Classical.byContradiction
      intro hnb
      have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hnb, hpnd⟩) (l₂ := List.range 8)
        (fun x hx => by
          simp at hx; rcases hx with rfl | hx'
          · exact List.mem_range.mpr hb
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
            have h1 := hplt j (by omega)
            simp [List.getD_eq_getElem?_getD, hplen, show j < 8 by omega] at h1
            exact List.mem_range.mpr h1)
      simp [hplen] at hle
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
    exact ⟨j, by omega, by simp [List.getD_eq_getElem?_getD, hplen, show j < 8 by omega, heq]⟩
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8
  · obtain ⟨j, hj, rfl⟩ := hsurj b hb
    rw [permBits_testBit hplen hpnd hplt (2 ^ i) j hj, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : perm.getD i 0 ≠ perm.getD j 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < perm.length),
          List.getElem?_eq_getElem (by omega : j < perm.length), Option.getD_some]
        intro heq; exact hij (nodup_getElem_inj hpnd (by omega) (by omega) heq)
      rw [decide_eq_false hij, decide_eq_false hne]
  · have h1 := testBit_ge8_of_lt_256 (permBits_lt_256 hplt (2 ^ i)) (by omega : 8 ≤ b)
    rw [h1, Nat.testBit_two_pow]
    have hlt := hplt i hi
    exact (decide_eq_false (by omega)).symm

private theorem permBits_adjQ {perm : List Nat}
    (hplen : perm.length = 8) (hpnd : perm.Nodup) (hplt : ∀ i, i < 8 -> perm.getD i 0 < 8)
    {u v : Nat} (hu : u < 256) (hv : v < 256) :
    adjQ 8 (permBits perm u) (permBits perm v) <-> adjQ 8 u v := by
  unfold adjQ hammingDist
  rw [← permBits_xor hplen hpnd hplt u v]
  rw [popcount_eq_one_iff (permBits_lt_256 hplt (u ^^^ v)),
      popcount_eq_one_iff (Nat.xor_lt_two_pow hu hv)]
  constructor
  · rintro ⟨b, hb, hpb⟩
    -- Find i < 8 with perm.getD i 0 = b
    have hmem : b ∈ perm := by
      apply Classical.byContradiction
      intro hnb
      have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hnb, hpnd⟩) (l₂ := List.range 8)
        (fun x hx => by
          simp at hx; rcases hx with rfl | hx'
          · exact List.mem_range.mpr hb
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
            have h1 := hplt j (by omega)
            simp [List.getD_eq_getElem?_getD, hplen, show j < 8 by omega] at h1
            exact List.mem_range.mpr h1)
      simp [hplen] at hle
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hpi : perm.getD i 0 = b := by simp [List.getD_eq_getElem?_getD, hplen, show i < 8 by omega, heq]
    refine ⟨i, by omega, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · rw [← permBits_testBit hplen hpnd hplt (u ^^^ v) j hj, hpb, Nat.testBit_two_pow, Nat.testBit_two_pow]
      by_cases hij : i = j
      · subst hij; rw [hpi]; simp
      · have hne : b ≠ perm.getD j 0 := by
          rw [← hpi]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < perm.length),
            List.getElem?_eq_getElem (by omega : j < perm.length), Option.getD_some]
          intro h; exact hij (nodup_getElem_inj hpnd (by omega) (by omega) h)
        rw [decide_eq_false hij, decide_eq_false hne]
    · have h1 := testBit_ge8_of_lt_256 (xor_lt_256 hu hv) (by omega : 8 ≤ j)
      rw [h1, Nat.testBit_two_pow]
      exact (decide_eq_false (by omega)).symm
  · rintro ⟨i, hi, hxor⟩
    refine ⟨perm.getD i 0, hplt i hi, ?_⟩
    rw [hxor, permBits_two_pow hplen hpnd hplt i hi]

private theorem permBits_inj {perm : List Nat}
    (hplen : perm.length = 8) (hpnd : perm.Nodup) (hplt : ∀ i, i < 8 -> perm.getD i 0 < 8)
    {u v : Nat} (hu : u < 256) (hv : v < 256) (h : permBits perm u = permBits perm v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [← permBits_testBit hplen hpnd hplt u i hi, ← permBits_testBit hplen hpnd hplt v i hi, h]
  · have h1 := testBit_ge8_of_lt_256 hu (by omega : 8 ≤ i)
    have h2 := testBit_ge8_of_lt_256 hv (by omega : 8 ≤ i)
    rw [h1, h2]

/-- Main reduction theorem: any size-42 CDS in `Q_8` induces a model of `IsNormalizedTightQ8Path`. -/
private theorem cds_Q8_42_to_normalized {S : List Nat} (hS : IsCDS_Q 8 S) (hlen : S.length = 42) :
    ∃ f : Nat -> Bool, IsNormalizedTightQ8Path f := by
  obtain ⟨c, hclen, hcnd, hciff, hcadj, hdeg0, htight⟩ := cds_Q8_42_tight_path hS hlen
  have hclt : ∀ i (hi : i < 42), c[i]'(by omega) < 256 := fun i hi =>
    hS.in_bounds _ ((hciff _).mp (List.getElem_mem (by omega)))
  have hcgetD : ∀ i (hi : i < 42), c.getD i 0 = c[i]'(by omega) := fun i hi => by
    simp [List.getD_eq_getElem?_getD, hclen, hi]
  let I : Nat -> List Nat := fun z => (List.range 42).filter (fun i => decide (adjQ 8 z (c.getD i 0)))
  have hI_mem : ∀ z i, i ∈ I z <-> i < 42 ∧ adjQ 8 z (c.getD i 0) := fun z i => by simp [I]
  -- Extract the first 4 edge bits e0, e1, e2, e3 < 8
  obtain ⟨e0, he0, hstep0⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow (hclt 0 (by omega)) (hclt 1 (by omega))) (hcadj 0 (by omega))
  obtain ⟨e1, he1, hstep1⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow (hclt 1 (by omega)) (hclt 2 (by omega))) (hcadj 1 (by omega))
  obtain ⟨e2, he2, hstep2⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow (hclt 2 (by omega)) (hclt 3 (by omega))) (hcadj 2 (by omega))
  obtain ⟨e3, he3, hstep3⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow (hclt 3 (by omega)) (hclt 4 (by omega))) (hcadj 3 (by omega))
  have hc1_eq : c[1]'(by omega) = c[0]'(by omega) ^^^ 2 ^ e0 := by
    have := congrArg (c[0]'(by omega) ^^^ ·) hstep0
    simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
  have hc2_eq : c[2]'(by omega) = c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 := by
    have := congrArg (c[1]'(by omega) ^^^ ·) hstep1
    have h1 : c[2]'(by omega) = c[1]'(by omega) ^^^ 2 ^ e1 := by
      simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
    rw [h1, hc1_eq]
  have hc3_eq : c[3]'(by omega) = c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 ^^^ 2 ^ e2 := by
    have := congrArg (c[2]'(by omega) ^^^ ·) hstep2
    have h1 : c[3]'(by omega) = c[2]'(by omega) ^^^ 2 ^ e2 := by
      simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
    rw [h1, hc2_eq]
  have hc4_eq : c[4]'(by omega) = c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 ^^^ 2 ^ e2 ^^^ 2 ^ e3 := by
    have := congrArg (c[3]'(by omega) ^^^ ·) hstep3
    have h1 : c[4]'(by omega) = c[3]'(by omega) ^^^ 2 ^ e3 := by
      simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
    rw [h1, hc3_eq]
  -- Prove e0, e1, e2, e3 are pairwise distinct!
  have he01 : e0 ≠ e1 := fun h => by
    subst h
    have heq : c[2]'(by omega) = c[0]'(by omega) := by
      rw [hc2_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have := nodup_getElem_inj hcnd (by omega) (by omega) heq; omega
  have he12 : e1 ≠ e2 := fun h => by
    subst h
    have heq : c[3]'(by omega) = c[1]'(by omega) := by
      rw [hc3_eq, hc1_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have := nodup_getElem_inj hcnd (by omega) (by omega) heq; omega
  have he23 : e2 ≠ e3 := fun h => by
    subst h
    have heq : c[4]'(by omega) = c[2]'(by omega) := by
      rw [hc4_eq, hc2_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have := nodup_getElem_inj hcnd (by omega) (by omega) heq; omega
  have he02 : e0 ≠ e2 := fun h => by
    subst h
    have hadj03 : adjQ 8 (c[0]'(by omega)) (c[3]'(by omega)) := by
      unfold adjQ hammingDist
      rw [hc3_eq]
      have hx : c[0]'(by omega) ^^^ (c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 ^^^ 2 ^ e0) = 2 ^ e1 := by
        rw [Nat.xor_comm (c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1) (2 ^ e0),
            ← Nat.xor_assoc, ← Nat.xor_assoc, ← Nat.xor_assoc,
            Nat.xor_comm (c[0]'(by omega)) (2 ^ e0), Nat.xor_assoc (2 ^ e0) (c[0]'(by omega)) (c[0]'(by omega)),
            Nat.xor_self, Nat.xor_zero, Nat.xor_self, Nat.zero_xor]
      rw [hx]; exact popcount_two_pow he1
    have h31 := hdeg0 (c[3]'(by omega)) ((hciff _).mp (List.getElem_mem _)) hadj03
    have := nodup_getElem_inj hcnd (by omega) (by omega) h31; omega
  have he13 : e1 ≠ e3 := fun h => by
    subst h
    have hadj14 : adjQ 8 (c[1]'(by omega)) (c[4]'(by omega)) := by
      unfold adjQ hammingDist
      rw [hc4_eq, hc1_eq]
      have hx : (c[0]'(by omega) ^^^ 2 ^ e0) ^^^ (c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 ^^^ 2 ^ e2 ^^^ 2 ^ e1) = 2 ^ e2 := by
        have h1 : c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 ^^^ 2 ^ e2 ^^^ 2 ^ e1 =
                  (c[0]'(by omega) ^^^ 2 ^ e0) ^^^ 2 ^ e2 := by
          rw [Nat.xor_comm (c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1) (2 ^ e2),
              Nat.xor_assoc, Nat.xor_assoc (c[0]'(by omega) ^^^ 2 ^ e0) (2 ^ e1) (2 ^ e1),
              Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
        rw [h1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hx]; exact popcount_two_pow he2
    have h0in : 0 ∈ I (c[1]'(by omega)) := (hI_mem _ 0).mpr ⟨by omega, by rw [hcgetD 0 (by omega)]; exact adjQ_symm (hcadj 0 (by omega))⟩
    have h2in : 2 ∈ I (c[1]'(by omega)) := (hI_mem _ 2).mpr ⟨by omega, by rw [hcgetD 2 (by omega)]; exact hcadj 1 (by omega)⟩
    have h4in : 4 ∈ I (c[1]'(by omega)) := (hI_mem _ 4).mpr ⟨by omega, by rw [hcgetD 4 (by omega)]; exact hadj14⟩
    have hle := nodup_length_le_of_subset (by simp : [0, 2, 4].Nodup)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl; exact h0in; exact h2in; exact h4in)
    have hle2 : (I (c[1]'(by omega))).length ≤ 2 := (htight (c[1]'(by omega)) (hclt 1 (by omega))).1
    simp at hle; omega
  have he03 : e0 ≠ e3 := fun h => by
    subst h
    let z := c[0]'(by omega) ^^^ 2 ^ e1
    have hz_lt : z < 256 := xor_lt_256 (hclt 0 (by omega)) (Nat.pow_lt_pow_right (by omega) he1)
    have hz0 : adjQ 8 z (c[0]'(by omega)) := by
      unfold adjQ hammingDist
      have hx : z ^^^ c[0]'(by omega) = 2 ^ e1 := by
        show (c[0]'(by omega) ^^^ 2 ^ e1) ^^^ c[0]'(by omega) = 2 ^ e1
        rw [Nat.xor_comm (c[0]'(by omega)) (2 ^ e1), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [hx]; exact popcount_two_pow he1
    have hz4 : adjQ 8 z (c[4]'(by omega)) := by
      unfold adjQ hammingDist
      rw [hc4_eq]
      have h4s : c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 ^^^ 2 ^ e2 ^^^ 2 ^ e0 =
                 (c[0]'(by omega) ^^^ 2 ^ e1) ^^^ 2 ^ e2 := by
        have ha : c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 = (c[0]'(by omega) ^^^ 2 ^ e1) ^^^ 2 ^ e0 := by
          rw [Nat.xor_assoc, Nat.xor_comm (2 ^ e0) (2 ^ e1), ← Nat.xor_assoc]
        rw [ha, Nat.xor_assoc, Nat.xor_comm (2 ^ e2) (2 ^ e0), ← Nat.xor_assoc,
            Nat.xor_assoc (c[0]'(by omega) ^^^ 2 ^ e1) (2 ^ e0) (2 ^ e0), Nat.xor_self, Nat.xor_zero]
      rw [h4s]
      have hx : z ^^^ (z ^^^ 2 ^ e2) = 2 ^ e2 := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      change popcount 8 (z ^^^ (z ^^^ 2 ^ e2)) = 1
      rw [hx]; exact popcount_two_pow he2
    have h0in : 0 ∈ I z := (hI_mem z 0).mpr ⟨by omega, by rw [hcgetD 0 (by omega)]; exact hz0⟩
    have h4in : 4 ∈ I z := (hI_mem z 4).mpr ⟨by omega, by rw [hcgetD 4 (by omega)]; exact hz4⟩
    have h2in : 2 ∈ I z := (htight z hz_lt).2 0 h0in 4 h4in (by omega)
    have hle := nodup_length_le_of_subset (by simp : [0, 2, 4].Nodup)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl; exact h0in; exact h2in; exact h4in)
    have hle2 : (I z).length ≤ 2 := (htight z hz_lt).1
    simp at hle; omega
  -- Build the permutation `perm` of 0..7 starting with [e0, e1, e2, e3]
  let rest := (List.range 8).filter (fun b => b != e0 && b != e1 && b != e2 && b != e3)
  let perm := [e0, e1, e2, e3] ++ rest
  have hpref4_nd : [e0, e1, e2, e3].Nodup := by simp [he01, he02, he03, he12, he13, he23]
  have hpnd : perm.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hpref4_nd, nodup_filter _ List.nodup_range, ?_⟩
    intro a ha b hb heq; subst heq
    simp only [rest, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hb
    simp at ha; rcases ha with rfl | rfl | rfl | rfl
    · exact hb.2.1.1.1 rfl
    · exact hb.2.1.1.2 rfl
    · exact hb.2.1.2 rfl
    · exact hb.2.2 rfl
  have hplt_mem : ∀ x ∈ perm, x < 8 := by
    intro x hx
    simp only [perm, rest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_filter, List.mem_range] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | ⟨hx8, _⟩ <;> omega
  have hpmem_all : ∀ x, x < 8 -> x ∈ perm := by
    intro x hx
    simp only [perm, rest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne]
    by_cases h0 : x = e0
    · left; left; exact h0
    · by_cases h1 : x = e1
      · left; right; left; exact h1
      · by_cases h2 : x = e2
        · left; right; right; left; exact h2
        · by_cases h3 : x = e3
          · left; right; right; right; exact h3
          · right; exact ⟨hx, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩
  have hplen : perm.length = 8 := by
    have h1 := nodup_length_le_of_subset hpnd (l₂ := List.range 8) (fun x hx => List.mem_range.mpr (hplt_mem x hx))
    have h2 := nodup_length_le_of_subset (l₁ := List.range 8) List.nodup_range (fun x hx => hpmem_all x (List.mem_range.mp hx))
    simp at h1 h2; omega
  have hplt : ∀ i, i < 8 -> perm.getD i 0 < 8 := fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < perm.length), Option.getD_some]
    exact hplt_mem _ (List.getElem_mem _)
  -- Define automorphism psi(w) = permBits perm w ^^^ c[0] and indicator f(w) = decide (psi w ∈ S)
  let psi : Nat -> Nat := fun w => permBits perm w ^^^ c[0]'(by omega)
  have hpsi_lt : ∀ w, psi w < 256 := fun w =>
    xor_lt_256 (permBits_lt_256 hplt w) (hclt 0 (by omega))
  have hpsi_adj : ∀ u v, u < 256 -> v < 256 -> (adjQ 8 (psi u) (psi v) <-> adjQ 8 u v) := by
    intro u v hu hv
    unfold adjQ; rw [hammingDist_xor_right]
    exact permBits_adjQ hplen hpnd hplt hu hv
  have hpsi_inj : ∀ u v, u < 256 -> v < 256 -> psi u = psi v -> u = v := by
    intro u v hu hv heq
    exact permBits_inj hplen hpnd hplt hu hv (xor_cancel_right heq)
  have hpsi_sq : ∀ x a b, psi (x ^^^ a ^^^ b) = psi x ^^^ psi a ^^^ psi b := by
    intro x a b
    dsimp only [psi]
    rw [permBits_xor hplen hpnd hplt, permBits_xor hplen hpnd hplt]
    have h : (permBits perm x ^^^ c[0]'(by omega)) ^^^ (permBits perm a ^^^ c[0]'(by omega)) =
             permBits perm x ^^^ permBits perm a := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc (c[0]'(by omega)) (permBits perm a) (c[0]'(by omega)),
          Nat.xor_comm (c[0]'(by omega)) (permBits perm a),
          Nat.xor_assoc (permBits perm a) (c[0]'(by omega)) (c[0]'(by omega)),
          Nat.xor_self, Nat.xor_zero]
    rw [h, Nat.xor_assoc]
  have hp0 : perm.getD 0 0 = e0 := by simp [perm]
  have hp1 : perm.getD 1 0 = e1 := by simp [perm]
  have hp2 : perm.getD 2 0 = e2 := by simp [perm]
  have hp3 : perm.getD 3 0 = e3 := by simp [perm]
  have hpsi_0 : psi 0 = c[0]'(by omega) := by
    have h0 : permBits perm 0 = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.zero_testBit]
      by_cases hb : b < 8
      · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (hpmem_all b hb)
        have hpi : perm.getD i 0 = b := by simp [List.getD_eq_getElem?_getD, hplen, show i < 8 by omega, heq]
        rw [← hpi, permBits_testBit hplen hpnd hplt 0 i (by omega)]; exact Nat.zero_testBit i
      · exact testBit_ge8_of_lt_256 (permBits_lt_256 hplt 0) (by omega : 8 ≤ b)
    simp [psi, h0]
  have hpsi_1 : psi 1 = c[1]'(by omega) := by
    have h1 : permBits perm 1 = 2 ^ e0 := by
      rw [← hp0]; exact permBits_two_pow hplen hpnd hplt 0 (by omega)
    rw [hc1_eq]; dsimp only [psi]; rw [h1, Nat.xor_comm]
  have hpsi_3 : psi 3 = c[2]'(by omega) := by
    have h12 : (3 : Nat) = 2 ^ 0 ^^^ 2 ^ 1 := by decide
    rw [hc2_eq]; dsimp only [psi]
    rw [h12, permBits_xor hplen hpnd hplt,
        permBits_two_pow hplen hpnd hplt 0 (by omega),
        permBits_two_pow hplen hpnd hplt 1 (by omega), hp0, hp1]
    rw [Nat.xor_comm (2 ^ e0 ^^^ 2 ^ e1), ← Nat.xor_assoc]
  have hpsi_7 : psi 7 = c[3]'(by omega) := by
    have h123 : (7 : Nat) = 3 ^^^ 2 ^ 2 := by decide
    rw [hc3_eq]; dsimp only [psi]
    rw [h123, permBits_xor hplen hpnd hplt,
        permBits_two_pow hplen hpnd hplt 2 (by omega), hp2]
    have h3 : permBits perm 3 ^^^ c[0]'(by omega) = c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 := by
      rw [← hc2_eq]; exact hpsi_3
    have hcomm : (permBits perm 3 ^^^ 2 ^ e2) ^^^ c[0]'(by omega) =
                 (permBits perm 3 ^^^ c[0]'(by omega)) ^^^ 2 ^ e2 := by
      rw [Nat.xor_assoc, Nat.xor_comm (2 ^ e2) (c[0]'(by omega)), ← Nat.xor_assoc]
    rw [hcomm, h3]
  have hpsi_15 : psi 15 = c[4]'(by omega) := by
    have h1234 : (15 : Nat) = 7 ^^^ 2 ^ 3 := by decide
    rw [hc4_eq]; dsimp only [psi]
    rw [h1234, permBits_xor hplen hpnd hplt,
        permBits_two_pow hplen hpnd hplt 3 (by omega), hp3]
    have h7 : permBits perm 7 ^^^ c[0]'(by omega) = c[0]'(by omega) ^^^ 2 ^ e0 ^^^ 2 ^ e1 ^^^ 2 ^ e2 := by
      rw [← hc3_eq]; exact hpsi_7
    have hcomm : (permBits perm 7 ^^^ 2 ^ e3) ^^^ c[0]'(by omega) =
                 (permBits perm 7 ^^^ c[0]'(by omega)) ^^^ 2 ^ e3 := by
      rw [Nat.xor_assoc, Nat.xor_comm (2 ^ e3) (c[0]'(by omega)), ← Nat.xor_assoc]
    rw [hcomm, h7]
  -- Define f : Nat -> Bool and verify all 7 axioms of IsNormalizedTightQ8Path f!
  let f : Nat -> Bool := fun w => decide (psi w ∈ S)
  refine ⟨f, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- 1. closed_dom
    intro x hx
    obtain ⟨v, hvS, hdom⟩ := hS.dominating (psi x) (hpsi_lt x)
    rcases hdom with heq | hadj
    · left; exact decide_eq_true (heq.symm ▸ hvS)
    · right
      obtain ⟨q, hq, hxor⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow (hpsi_lt x) (hS.in_bounds v hvS)) hadj
      obtain ⟨b, hb, hpeq⟩ := List.getElem_of_mem (hpmem_all q hq)
      have hpb : perm.getD b 0 = q := by simp [List.getD_eq_getElem?_getD, hplen, show b < 8 by omega, hpeq]
      refine ⟨b, by omega, ?_⟩
      have hxb_eq : psi (x ^^^ (1 <<< b)) = v := by
        have hsh : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        dsimp only [psi]
        rw [hsh, permBits_xor hplen hpnd hplt, permBits_two_pow hplen hpnd hplt b (by omega), hpb]
        have hcomm : (permBits perm x ^^^ 2 ^ q) ^^^ c[0]'(by omega) = psi x ^^^ 2 ^ q := by
          dsimp only [psi]; rw [Nat.xor_assoc, Nat.xor_comm (2 ^ q), ← Nat.xor_assoc]
        rw [hcomm, ← hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      exact decide_eq_true (hxb_eq ▸ hvS)
  · -- 2. sel_nbr
    intro x hx hfx
    have hxS : psi x ∈ S := of_decide_eq_true hfx
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((hciff (psi x)).mpr hxS)
    have hex_nbr : ∃ v ∈ S, adjQ 8 (psi x) v := by
      by_cases hi0 : i = 0
      · subst hi0
        exact ⟨c[1]'(by omega), (hciff _).mp (List.getElem_mem _), heq ▸ hcadj 0 (by omega)⟩
      · have h1 := hcadj (i - 1) (by omega)
        have hsub : i - 1 + 1 = i := by omega
        exact ⟨c[i - 1]'(by omega), (hciff _).mp (List.getElem_mem _), by
          rw [← heq]; exact adjQ_symm (by simpa [hsub] using h1)⟩
    obtain ⟨v, hvS, hadj⟩ := hex_nbr
    obtain ⟨q, hq, hxor⟩ := popcount_eq_one_imp (Nat.xor_lt_two_pow (hpsi_lt x) (hS.in_bounds v hvS)) hadj
    obtain ⟨b, hb, hpeq⟩ := List.getElem_of_mem (hpmem_all q hq)
    have hpb : perm.getD b 0 = q := by simp [List.getD_eq_getElem?_getD, hplen, show b < 8 by omega, hpeq]
    refine ⟨b, by omega, ?_⟩
    have hxb_eq : psi (x ^^^ (1 <<< b)) = v := by
      have hsh : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      dsimp only [psi]
      rw [hsh, permBits_xor hplen hpnd hplt, permBits_two_pow hplen hpnd hplt b (by omega), hpb]
      have hcomm : (permBits perm x ^^^ 2 ^ q) ^^^ c[0]'(by omega) = psi x ^^^ 2 ^ q := by
        dsimp only [psi]; rw [Nat.xor_assoc, Nat.xor_comm (2 ^ q), ← Nat.xor_assoc]
      rw [hcomm, ← hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact decide_eq_true (hxb_eq ▸ hvS)
  · -- 3. pos_sq
    intro x a b hx ha hb hab hxa hxb hfa hfb
    have haS : psi a ∈ S := of_decide_eq_true hfa
    have hbS : psi b ∈ S := of_decide_eq_true hfb
    obtain ⟨i, hi, heqi⟩ := List.getElem_of_mem ((hciff (psi a)).mpr haS)
    obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem ((hciff (psi b)).mpr hbS)
    have hpx_a : adjQ 8 (psi x) (psi a) := (hpsi_adj x a hx ha).mpr hxa
    have hpx_b : adjQ 8 (psi x) (psi b) := (hpsi_adj x b hx hb).mpr hxb
    have hi_in : i ∈ I (psi x) := (hI_mem _ i).mpr ⟨by omega, by rw [hcgetD i (by omega), heqi]; exact hpx_a⟩
    have hj_in : j ∈ I (psi x) := (hI_mem _ j).mpr ⟨by omega, by rw [hcgetD j (by omega), heqj]; exact hpx_b⟩
    have hij_ne : i ≠ j := fun h => by
      subst h; exact hab (hpsi_inj a b ha hb (heqi.symm.trans heqj))
    have hi42 : i < 42 := by omega
    have hj42 : j < 42 := by omega
    -- Because |I(psi x)| <= 2 and consecutive parity interval, |i - j| = 2!
    have hmid : ∃ m, ∃ (_hm42 : m < 42), adjQ 8 (psi a) (c[m]'(by omega)) ∧ adjQ 8 (psi b) (c[m]'(by omega)) := by
      have hlen2 : (I (psi x)).length ≤ 2 := (htight (psi x) (hpsi_lt x)).1
      have hst2 : ∀ u ∈ I (psi x), ∀ v ∈ I (psi x), u < v -> u + 2 ∈ I (psi x) := (htight (psi x) (hpsi_lt x)).2
      by_cases hlt : i < j
      · have hi2 : i + 2 ∈ I (psi x) := hst2 i hi_in j hj_in hlt
        have hjeq : j = i + 2 := by
          apply Classical.byContradiction
          intro hne
          have hnd3 : [i, i + 2, j].Nodup := by simp [show i + 2 ≠ j from fun h => hne h.symm, show i ≠ j by omega]
          have h3 := nodup_length_le_of_subset hnd3
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl; exact hi_in; exact hi2; exact hj_in)
          simp at h3; omega
        refine ⟨i + 1, by omega, ?_, ?_⟩
        · rw [← heqi]; exact hcadj i (by omega)
        · rw [← heqj]; subst hjeq; exact adjQ_symm (hcadj (i + 1) (by omega))
      · have hlt' : j < i := by omega
        have hj2 : j + 2 ∈ I (psi x) := hst2 j hj_in i hi_in hlt'
        have hieq : i = j + 2 := by
          apply Classical.byContradiction
          intro hne
          have hnd3 : [j, j + 2, i].Nodup := by simp [show j + 2 ≠ i from fun h => hne h.symm, show j ≠ i by omega]
          have h3 := nodup_length_le_of_subset hnd3
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl; exact hj_in; exact hj2; exact hi_in)
          simp at h3; omega
        refine ⟨j + 1, by omega, ?_, ?_⟩
        · rw [← heqi]; subst hieq; exact adjQ_symm (hcadj (j + 1) (by omega))
        · rw [← heqj]; exact hcadj j (by omega)
    obtain ⟨m, hm42, hma, hmb⟩ := hmid
    have hcm_S : c[m]'(by omega) ∈ S := (hciff _).mp (List.getElem_mem _)
    have hne_ab : psi a ≠ psi b := fun h => hab (hpsi_inj a b ha hb h)
    rcases quad_common_nbr_unique (hpsi_lt a) (hpsi_lt x) (hpsi_lt b) (hclt m hm42)
        (adjQ_symm hpx_a) hpx_b hne_ab hma hmb with hcm_x | hcm_q
    · left; exact decide_eq_true (hcm_x ▸ hcm_S)
    · right
      have hq_eq : psi a ^^^ psi x ^^^ psi b = psi (x ^^^ a ^^^ b) := by
        rw [hpsi_sq x a b, Nat.xor_comm (psi x) (psi a)]
      rw [hq_eq] at hcm_q
      exact decide_eq_true (hcm_q ▸ hcm_S)
  · -- 4. neg_sq
    intro x a b hx ha hb hab hxa hxb hfa hfb
    cases hfx : f x
    · left; rfl
    · right
      cases hfq : f (x ^^^ a ^^^ b)
      · rfl
      · exfalso
        have haS : psi a ∈ S := of_decide_eq_true hfa
        have hbS : psi b ∈ S := of_decide_eq_true hfb
        have hxS : psi x ∈ S := of_decide_eq_true hfx
        have hqS : psi (x ^^^ a ^^^ b) ∈ S := of_decide_eq_true hfq
        obtain ⟨i, hi, heqi⟩ := List.getElem_of_mem ((hciff (psi a)).mpr haS)
        obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem ((hciff (psi b)).mpr hbS)
        obtain ⟨p, hp, heqp⟩ := List.getElem_of_mem ((hciff (psi x)).mpr hxS)
        obtain ⟨q, hq, heqq⟩ := List.getElem_of_mem ((hciff (psi (x ^^^ a ^^^ b))).mpr hqS)
        have hq_lt : x ^^^ a ^^^ b < 256 := xor_lt_256 (xor_lt_256 hx ha) hb
        have hpx_a : adjQ 8 (psi a) (psi x) := adjQ_symm ((hpsi_adj x a hx ha).mpr hxa)
        have hpx_b : adjQ 8 (psi b) (psi x) := adjQ_symm ((hpsi_adj x b hx hb).mpr hxb)
        have hqa : adjQ 8 (psi a) (psi (x ^^^ a ^^^ b)) := by
          rw [hpsi_adj a (x ^^^ a ^^^ b) ha hq_lt]
          unfold adjQ hammingDist
          have h : a ^^^ (x ^^^ a ^^^ b) = x ^^^ b := by
            rw [Nat.xor_comm x a, ← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [h]; exact hxb
        have hqb : adjQ 8 (psi b) (psi (x ^^^ a ^^^ b)) := by
          rw [hpsi_adj b (x ^^^ a ^^^ b) hb hq_lt]
          unfold adjQ hammingDist
          have h : b ^^^ (x ^^^ a ^^^ b) = x ^^^ a := by
            rw [Nat.xor_comm b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [h]; exact hxa
        have hne_pq : p ≠ q := fun h => by
          subst h
          have heqxq : x = x ^^^ a ^^^ b := hpsi_inj x (x ^^^ a ^^^ b) hx hq_lt (heqp.symm.trans heqq)
          have h0 : a ^^^ b = 0 := by
            have h1 := congrArg (x ^^^ ·) heqxq
            rw [Nat.xor_self, ← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
            exact h1.symm
          exact hab (xor_eq_zero_imp h0)
        have hne_ij : i ≠ j := fun h => by
          subst h; exact hab (hpsi_inj a b ha hb (heqi.symm.trans heqj))
        -- For ANY vertex c[k], its neighbors along P_42 are in I(c[k])!
        -- Since |I(c[i])| <= 2 and p != q are BOTH in I(c[i]), I(c[i]) = {p, q}!
        -- Similarly I(c[j]) = {p, q}!
        -- Every neighbor of c[i] on P_42 must be p or q, and similarly for c[j]!
        have hp_i : p ∈ I (psi a) := (hI_mem _ p).mpr ⟨by omega, by rw [hcgetD p (by omega), heqp]; exact hpx_a⟩
        have hq_i : q ∈ I (psi a) := (hI_mem _ q).mpr ⟨by omega, by rw [hcgetD q (by omega), heqq]; exact hqa⟩
        have hp_j : p ∈ I (psi b) := (hI_mem _ p).mpr ⟨by omega, by rw [hcgetD p (by omega), heqp]; exact hpx_b⟩
        have hq_j : q ∈ I (psi b) := (hI_mem _ q).mpr ⟨by omega, by rw [hcgetD q (by omega), heqq]; exact hqb⟩
        -- Because |I(psi a)| <= 2 and p != q are in I(psi a), every element of I(psi a) is p or q!
        have honly_a : ∀ r ∈ I (psi a), r = p ∨ r = q := by
          intro r hr
          by_cases hrp : r = p
          · exact Or.inl hrp
          · by_cases hrq : r = q
            · exact Or.inr hrq
            · exfalso
              have hnd3 : [p, q, r].Nodup := by simp [hne_pq, show p ≠ r from fun h => hrp h.symm, show q ≠ r from fun h => hrq h.symm]
              have h3 := nodup_length_le_of_subset hnd3
                (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl; exact hp_i; exact hq_i; exact hr)
              have hle2 : (I (psi a)).length ≤ 2 := (htight (psi a) (hpsi_lt a)).1
              simp at h3; omega
        have honly_b : ∀ r ∈ I (psi b), r = p ∨ r = q := by
          intro r hr
          by_cases hrp : r = p
          · exact Or.inl hrp
          · by_cases hrq : r = q
            · exact Or.inr hrq
            · exfalso
              have hnd3 : [p, q, r].Nodup := by simp [hne_pq, show p ≠ r from fun h => hrp h.symm, show q ≠ r from fun h => hrq h.symm]
              have h3 := nodup_length_le_of_subset hnd3
                (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl; exact hp_j; exact hq_j; exact hr)
              have hle2 : (I (psi b)).length ≤ 2 := (htight (psi b) (hpsi_lt b)).1
              simp at h3; omega
        -- Furthermore, I(psi a) has |p - q| = 2, and p, q are neighbors of c[i] AND of c[j]!
        -- Wait: c[i] has degree <= 1 only if i = 0 or i = 41; if i = 0, hdeg0 says ONLY c[1] is adjacent to c[0],
        -- contradicting that BOTH c[p] and c[q] are adjacent to c[0]!
        -- For 0 < i < 41, BOTH i-1 and i+1 are in I(c[i]), so {i-1, i+1} = {p, q}!
        -- Similarly, 0 < j < 41 (since c[41] cannot have 2 neighbors? Wait: let's check c[41] too:
        -- actually for ANY k, if p != q are in I(c[k]), then by htight, |p - q| = 2!
        -- Wait: if k = 41, then 40 ∈ I(c[41]), so 40 ∈ {p, q}, and the other is 38 or 42 (not < 42),
        -- so {p, q} = {38, 40}! Then c[38] is adjacent to c[41] AND c[39], so I(c[38]) contains 37, 39, 41 -> 3 elements!
        -- Even simpler: ANY k with {p, q} ⊆ I(c[k]) satisfies k + 1 ∈ {p, q} (if k < 41) AND k - 1 ∈ {p, q} (if k > 0)!
        -- Let's prove for BOTH k = i and k = j that 0 < k ∧ k < 41!
        have hmid_eq : ∀ (k : Nat) (hk : k < 42),
            (∀ r ∈ I (c[k]'(by omega)), r = p ∨ r = q) ->
            p ∈ I (c[k]'(by omega)) -> q ∈ I (c[k]'(by omega)) ->
            (p + q = 2 * k) := by
          intro k hk honly hpk hqk
          have hst2 : ∀ u ∈ I (c[k]'(by omega)), ∀ v ∈ I (c[k]'(by omega)), u < v -> u + 2 ∈ I (c[k]'(by omega)) :=
            (htight (c[k]'(by omega)) (hclt k hk)).2
          have hdiff2 : p + 2 = q ∨ q + 2 = p := by
            by_cases hlt : p < q
            · have hp2 := hst2 p hpk q hqk hlt
              rcases honly (p + 2) hp2 with h | h; omega; exact Or.inl h
            · have hq2 := hst2 q hqk p hpk (by omega)
              rcases honly (q + 2) hq2 with h | h; exact Or.inr h; omega
          by_cases hk0 : k = 0
          · exfalso; subst hk0
            have hp1 := hdeg0 (c[p]'(by omega)) ((hciff _).mp (List.getElem_mem _))
              (by have h := ((hI_mem _ p).mp hpk).2; rwa [hcgetD p (by omega)] at h)
            have hq1 := hdeg0 (c[q]'(by omega)) ((hciff _).mp (List.getElem_mem _))
              (by have h := ((hI_mem _ q).mp hqk).2; rwa [hcgetD q (by omega)] at h)
            have hpeq1 := nodup_getElem_inj hcnd (by omega) (by omega) hp1
            have hqeq1 := nodup_getElem_inj hcnd (by omega) (by omega) hq1
            omega
          · by_cases hk41 : k = 41
            · exfalso; subst hk41
              have h40in : 40 ∈ I (c[41]'(by omega)) := (hI_mem _ 40).mpr ⟨by omega, by
                rw [hcgetD 40 (by omega)]; exact adjQ_symm (hcadj 40 (by omega))⟩
              -- So 40 = p or 40 = q, hence the other is 38!
              have h38in : 38 ∈ I (c[41]'(by omega)) := by
                rcases honly 40 h40in with h40p | h40q
                · rcases hdiff2 with h | h
                  · have hq42 : q = 42 := by omega
                    have := ((hI_mem _ q).mp hqk).1; omega
                  · have : q = 38 := by omega
                    rwa [← this]
                · rcases hdiff2 with h | h
                  · have : p = 38 := by omega
                    rwa [← this]
                  · have hp42 : p = 42 := by omega
                    have := ((hI_mem _ p).mp hpk).1; omega
              -- Now 37, 39, 41 are ALL in I(c[38]) -> contradicts |I(c[38])| <= 2!
              have h37 : 37 ∈ I (c[38]'(by omega)) := (hI_mem _ 37).mpr ⟨by omega, by
                rw [hcgetD 37 (by omega)]; exact adjQ_symm (hcadj 37 (by omega))⟩
              have h39 : 39 ∈ I (c[38]'(by omega)) := (hI_mem _ 39).mpr ⟨by omega, by
                rw [hcgetD 39 (by omega)]; exact hcadj 38 (by omega)⟩
              have h41 : 41 ∈ I (c[38]'(by omega)) := (hI_mem _ 41).mpr ⟨by omega, by
                rw [hcgetD 41 (by omega)]
                have h := ((hI_mem _ 38).mp h38in).2
                rw [hcgetD 38 (by omega)] at h
                exact adjQ_symm h⟩
              have h3 := nodup_length_le_of_subset (by simp : [37, 39, 41].Nodup)
                (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl; exact h37; exact h39; exact h41)
              have hle2 : (I (c[38]'(by omega))).length ≤ 2 := (htight (c[38]'(by omega)) (hclt 38 (by omega))).1
              simp at h3; omega
            · -- 0 < k < 41: both k - 1 and k + 1 are in I(c[k]), hence {k - 1, k + 1} = {p, q}!
              have hm1 : k - 1 ∈ I (c[k]'(by omega)) := (hI_mem _ (k - 1)).mpr ⟨by omega, by
                rw [hcgetD (k - 1) (by omega)]
                have h := hcadj (k - 1) (by omega)
                have hs : k - 1 + 1 = k := by omega
                exact adjQ_symm (by simpa [hs] using h)⟩
              have hp1 : k + 1 ∈ I (c[k]'(by omega)) := (hI_mem _ (k + 1)).mpr ⟨by omega, by
                rw [hcgetD (k + 1) (by omega)]; exact hcadj k (by omega)⟩
              rcases honly (k - 1) hm1 with h1 | h1 <;> rcases honly (k + 1) hp1 with h2 | h2 <;> omega
        have hi_eq := hmid_eq i (by omega) (heqi ▸ honly_a) (heqi ▸ hp_i) (heqi ▸ hq_i)
        have hj_eq := hmid_eq j (by omega) (heqj ▸ honly_b) (heqj ▸ hp_j) (heqj ▸ hq_j)
        omega
  · -- 5. at_most_2_nbrs
    intro x a b c_v hx ha hb hc_v hab hac hbc hxa hxb hxc
    cases hfa : f a
    · left; rfl
    · cases hfb : f b
      · right; left; rfl
      · right
        cases hfc : f c_v
        · right; rfl
        · exfalso
          obtain ⟨i, hi, heqi⟩ := List.getElem_of_mem ((hciff (psi a)).mpr (of_decide_eq_true hfa))
          obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem ((hciff (psi b)).mpr (of_decide_eq_true hfb))
          obtain ⟨k, hk, heqk⟩ := List.getElem_of_mem ((hciff (psi c_v)).mpr (of_decide_eq_true hfc))
          have hij : i ≠ j := fun h => by subst h; exact hab (hpsi_inj a b ha hb (heqi.symm.trans heqj))
          have hik : i ≠ k := fun h => by subst h; exact hac (hpsi_inj a c_v ha hc_v (heqi.symm.trans heqk))
          have hjk : j ≠ k := fun h => by subst h; exact hbc (hpsi_inj b c_v hb hc_v (heqj.symm.trans heqk))
          have hi_in : i ∈ I (psi x) := (hI_mem _ i).mpr ⟨by omega, by rw [hcgetD i (by omega), heqi]; exact (hpsi_adj x a hx ha).mpr hxa⟩
          have hj_in : j ∈ I (psi x) := (hI_mem _ j).mpr ⟨by omega, by rw [hcgetD j (by omega), heqj]; exact (hpsi_adj x b hx hb).mpr hxb⟩
          have hk_in : k ∈ I (psi x) := (hI_mem _ k).mpr ⟨by omega, by rw [hcgetD k (by omega), heqk]; exact (hpsi_adj x c_v hx hc_v).mpr hxc⟩
          have h3 := nodup_length_le_of_subset (by simp [hij, hik, hjk] : [i, j, k].Nodup)
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl; exact hi_in; exact hj_in; exact hk_in)
          have hle2 : (I (psi x)).length ≤ 2 := (htight (psi x) (hpsi_lt x)).1
          simp at h3; omega
  · -- 6. seed_pos: 0, 1, 3, 7, 15 in S via psi
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact decide_eq_true (hpsi_0 ▸ (hciff _).mp (List.getElem_mem (by omega : 0 < c.length)))
    · exact decide_eq_true (hpsi_1 ▸ (hciff _).mp (List.getElem_mem (by omega : 1 < c.length)))
    · exact decide_eq_true (hpsi_3 ▸ (hciff _).mp (List.getElem_mem (by omega : 2 < c.length)))
    · exact decide_eq_true (hpsi_7 ▸ (hciff _).mp (List.getElem_mem (by omega : 3 < c.length)))
    · exact decide_eq_true (hpsi_15 ▸ (hciff _).mp (List.getElem_mem (by omega : 4 < c.length)))
  · -- 7. seed_neg: for 1 <= b < 8, psi (1 <<< b) ∉ S (since c[0] has unique S-neighbor c[1] = psi 1!)
    intro b hb1 hb8
    apply decide_eq_false
    intro hmem
    have hlt : 1 <<< b < 256 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hb8
    have hadj0b : adjQ 8 0 (1 <<< b) := by
      unfold adjQ hammingDist
      rw [Nat.zero_xor, Nat.shiftLeft_eq, Nat.one_mul]
      exact popcount_two_pow hb8
    have hpadj : adjQ 8 (c[0]'(by omega)) (psi (1 <<< b)) := by
      rw [← hpsi_0]; exact (hpsi_adj 0 (1 <<< b) (by omega) hlt).mpr hadj0b
    have heq1 : psi (1 <<< b) = c[1]'(by omega) := hdeg0 (psi (1 <<< b)) hmem hpadj
    rw [← hpsi_1] at heq1
    have h1eq := hpsi_inj (1 <<< b) 1 hlt (by omega) heq1
    have hsh : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh] at h1eq
    have : 2 ^ b = 2 ^ 0 := h1eq
    have := two_pow_inj this
    omega

/-- Headline Exact Lower Bound Theorem: `gamma_c(Q_8) >= 43` (improving the square-growth bound 42),
    proved end-to-end purely inside the Lean 4 kernel (0 sorry, 0 native_decide, standard axioms only). -/
theorem gamma_c_Q8_lower_43 {S : List Nat} (hS : IsCDS_Q 8 S) : 43 ≤ S.length := by
  have h42 := gamma_c_Q8_lower hS
  by_cases heq : S.length = 42
  · exfalso
    exact normalized_tight_q8_unsat (cds_Q8_42_to_normalized hS heq)
  · omega

end CircuitCodes
