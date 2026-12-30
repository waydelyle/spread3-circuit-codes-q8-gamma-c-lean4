-- CircuitCodes/Q8LRAT.lean
-- Pure Init-only LRAT proof verifier (10-bit binary trie + Nat bitmask RUP propagation)
-- and pure-kernel (rfl) certification that:
--   1. Every clause in `q8CompactCNF` (578 clauses) is an instance of `IsNormalizedTightQ8Path`.
--   2. `q8CompactLRAT` (229 RUP additions, 4,632 hints) derives the empty clause from `q8CompactCNF`.
--   3. Hence `¬ ∃ f : Nat -> Bool, IsNormalizedTightQ8Path f`.
-- Zero sorry, zero native_decide, standard axioms only.

import CircuitCodes.Defs
import CircuitCodes.Certificates
import CircuitCodes.Q8CompactData

namespace CircuitCodes

/-! ### Normalized Tight Q_8 Path Axioms (the 7 Clause Families) -/

/-- Mathematical specification satisfied by the membership indicator `f : Nat -> Bool`
    of any normalized tight size-42 connected dominating path in `Q_8`. -/
structure IsNormalizedTightQ8Path (f : Nat -> Bool) : Prop where
  closed_dom : ∀ x, x < 256 -> f x = true ∨ ∃ b, b < 8 ∧ f (x ^^^ (1 <<< b)) = true
  sel_nbr : ∀ x, x < 256 -> f x = true -> ∃ b, b < 8 ∧ f (x ^^^ (1 <<< b)) = true
  pos_sq : ∀ x a b, x < 256 -> a < 256 -> b < 256 -> a ≠ b ->
    adjQ 8 x a -> adjQ 8 x b -> f a = true -> f b = true ->
    f x = true ∨ f (x ^^^ a ^^^ b) = true
  neg_sq : ∀ x a b, x < 256 -> a < 256 -> b < 256 -> a ≠ b ->
    adjQ 8 x a -> adjQ 8 x b -> f a = true -> f b = true ->
    f x = false ∨ f (x ^^^ a ^^^ b) = false
  at_most_2_nbrs : ∀ x a b c, x < 256 -> a < 256 -> b < 256 -> c < 256 ->
    a ≠ b -> a ≠ c -> b ≠ c ->
    adjQ 8 x a -> adjQ 8 x b -> adjQ 8 x c ->
    f a = false ∨ f b = false ∨ f c = false
  seed_pos : f 0 = true ∧ f 1 = true ∧ f 3 = true ∧ f 7 = true ∧ f 15 = true
  seed_neg : ∀ b, 1 ≤ b -> b < 8 -> f (1 <<< b) = false

/-! ### Propositional Semantics (Nat-encoded literals: `2*v` = +v, `2*v + 1` = -v) -/

/-- Evaluate a Nat-encoded literal under truth assignment `f : Nat -> Bool`. -/
def evalLit (f : Nat -> Bool) (lit : Nat) : Bool :=
  if lit % 2 == 0 then f (lit / 2) else !(f (lit / 2))

theorem evalLit_pos (f : Nat -> Bool) (v : Nat) : evalLit f (2 * v) = f v := by
  unfold evalLit
  have h1 : (2 * v) % 2 = 0 := by omega
  have h2 : (2 * v) / 2 = v := by omega
  simp [h1, h2]

theorem evalLit_neg (f : Nat -> Bool) (v : Nat) : evalLit f (2 * v + 1) = !(f v) := by
  unfold evalLit
  have h1 : (2 * v + 1) % 2 = 1 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  simp [h1, h2]

theorem evalLit_xor_one (f : Nat -> Bool) (lit : Nat) :
    evalLit f (lit ^^^ 1) = !(evalLit f lit) := by
  have hdiv : (lit ^^^ 1) / 2 = lit / 2 := by
    have h1 : (lit ^^^ 1) >>> 1 = lit >>> 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_xor]
      have h0 : (1 : Nat).testBit (1 + i) = false := by
        have : (1 : Nat) = 2 ^ 0 := rfl
        rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      simp [h0]
    simpa [Nat.shiftRight_eq_div_pow] using h1
  have hmod : (lit ^^^ 1) % 2 = 1 - lit % 2 := by
    have htb : (lit ^^^ 1).testBit 0 = !(lit.testBit 0) := by
      rw [Nat.testBit_xor]
      cases lit.testBit 0 <;> decide
    simp only [Nat.testBit_zero] at htb
    have hlt1 : (lit ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : lit % 2 = 0
    · simp only [h] at htb
      have hne : (lit ^^^ 1) % 2 ≠ 0 := by
        intro hz; simp [hz] at htb
      omega
    · have h1 : lit % 2 = 1 := by omega
      simp only [h1, decide_true, Bool.not_true] at htb
      have hne1 : (lit ^^^ 1) % 2 ≠ 1 := by
        intro h1'; simp [h1'] at htb
      omega
  unfold evalLit
  rw [hdiv, hmod]
  by_cases h : lit % 2 = 0
  · simp [h]
  · have h1 : lit % 2 = 1 := by omega
    simp [h1]

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (f : Nat -> Bool) : List Nat -> Bool
  | [] => false
  | l :: ls => evalLit f l || evalClause f ls

theorem evalClause_nil (f : Nat -> Bool) : evalClause f [] = false := rfl

theorem evalClause_eq_true_iff (f : Nat -> Bool) (cl : List Nat) :
    evalClause f cl = true <-> ∃ l ∈ cl, evalLit f l = true := by
  induction cl with
  | nil => simp [evalClause]
  | cons l ls ih =>
    simp only [evalClause, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (hl | ⟨l', hl', hev⟩)
      · exact ⟨l, Or.inl rfl, hl⟩
      · exact ⟨l', Or.inr hl', hev⟩
    · rintro ⟨l', rfl | hl', hev⟩
      · exact Or.inl hev
      · exact Or.inr ⟨l', hl', hev⟩

/-- Evaluate a CNF formula (conjunction of clauses). -/
def evalCNF (f : Nat -> Bool) : List (List Nat) -> Bool
  | [] => true
  | cl :: cls => evalClause f cl && evalCNF f cls

theorem evalCNF_eq_true_iff (f : Nat -> Bool) (cnf : List (List Nat)) :
    evalCNF f cnf = true <-> ∀ cl ∈ cnf, evalClause f cl = true := by
  induction cnf with
  | nil => simp [evalCNF]
  | cons cl cls ih =>
    simp only [evalCNF, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ c (rfl | hc)
      · exact h1
      · exact h2 c hc
    · intro h
      exact ⟨h cl (Or.inl rfl), fun c hc => h c (Or.inr hc)⟩

/-! ### 10-Bit Binary Trie for O(log N) Pure-Kernel Clause Storage -/

inductive ClauseTrie where
  | empty : ClauseTrie
  | node : Option (List Nat) -> ClauseTrie -> ClauseTrie -> ClauseTrie

def trieGet : Nat -> Nat -> ClauseTrie -> Option (List Nat)
  | _, _, ClauseTrie.empty => none
  | 0, _, ClauseTrie.node v _ _ => v
  | d + 1, k, ClauseTrie.node _ l r =>
    if k % 2 == 0 then trieGet d (k / 2) l else trieGet d (k / 2) r

def trieSet : Nat -> Nat -> List Nat -> ClauseTrie -> ClauseTrie
  | 0, _, cl, ClauseTrie.empty => ClauseTrie.node (some cl) ClauseTrie.empty ClauseTrie.empty
  | 0, _, cl, ClauseTrie.node _ l r => ClauseTrie.node (some cl) l r
  | d + 1, k, cl, ClauseTrie.empty =>
    if k % 2 == 0 then
      ClauseTrie.node none (trieSet d (k / 2) cl ClauseTrie.empty) ClauseTrie.empty
    else
      ClauseTrie.node none ClauseTrie.empty (trieSet d (k / 2) cl ClauseTrie.empty)
  | d + 1, k, cl, ClauseTrie.node v l r =>
    if k % 2 == 0 then
      ClauseTrie.node v (trieSet d (k / 2) cl l) r
    else
      ClauseTrie.node v l (trieSet d (k / 2) cl r)

theorem trieGet_trieSet_sound {f : Nat -> Bool} :
    ∀ (d k : Nat) (cl : List Nat) (t : ClauseTrie),
      (∀ id c, trieGet d id t = some c -> evalClause f c = true) ->
      evalClause f cl = true ->
      ∀ id c, trieGet d id (trieSet d k cl t) = some c -> evalClause f c = true := by
  intro d
  induction d with
  | zero =>
    intro k cl t ht hcl id c hget
    cases t with
    | empty =>
      simp only [trieSet, trieGet, Option.some.injEq] at hget
      exact hget ▸ hcl
    | node v l r =>
      simp only [trieSet, trieGet, Option.some.injEq] at hget
      exact hget ▸ hcl
  | succ d ih =>
    intro k cl t ht hcl id c hget
    cases t with
    | empty =>
      simp only [trieSet] at hget
      by_cases hk : k % 2 == 0
      · simp only [hk, ↓reduceIte, trieGet] at hget
        by_cases hid : id % 2 == 0
        · simp only [hid, ↓reduceIte] at hget
          exact ih (k / 2) cl ClauseTrie.empty (fun _ _ h => by simp [trieGet] at h) hcl (id / 2) c hget
        · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hget
          cases hget
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, trieGet] at hget
        by_cases hid : id % 2 == 0
        · simp only [hid, ↓reduceIte] at hget
          cases hget
        · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hget
          exact ih (k / 2) cl ClauseTrie.empty (fun _ _ h => by simp [trieGet] at h) hcl (id / 2) c hget
    | node v l r =>
      have hl : ∀ idx c', trieGet d idx l = some c' -> evalClause f c' = true := by
        intro idx c' hidx
        have hd2 : (2 * idx) / 2 = idx := by omega
        apply ht (2 * idx) c'
        simp [trieGet, hd2, hidx]
      have hr : ∀ idx c', trieGet d idx r = some c' -> evalClause f c' = true := by
        intro idx c' hidx
        have hd2 : (2 * idx + 1) / 2 = idx := by omega
        apply ht (2 * idx + 1) c'
        simp [trieGet, hd2, hidx]
      simp only [trieSet] at hget
      by_cases hk : k % 2 == 0
      · simp only [hk, ↓reduceIte, trieGet] at hget
        by_cases hid : id % 2 == 0
        · simp only [hid, ↓reduceIte] at hget
          exact ih (k / 2) cl l hl hcl (id / 2) c hget
        · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hget
          exact hr (id / 2) c hget
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, trieGet] at hget
        by_cases hid : id % 2 == 0
        · simp only [hid, ↓reduceIte] at hget
          exact hl (id / 2) c hget
        · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hget
          exact ih (k / 2) cl r hr hcl (id / 2) c hget

def loadCNF (nextId : Nat) (t : ClauseTrie) : List (List Nat) -> ClauseTrie
  | [] => t
  | cl :: cls => loadCNF (nextId + 1) (trieSet 10 nextId cl t) cls

theorem loadCNF_sound {f : Nat -> Bool} :
    ∀ (cnf : List (List Nat)) (nextId : Nat) (t : ClauseTrie),
      evalCNF f cnf = true ->
      (∀ id c, trieGet 10 id t = some c -> evalClause f c = true) ->
      ∀ id c, trieGet 10 id (loadCNF nextId t cnf) = some c -> evalClause f c = true := by
  intro cnf
  induction cnf with
  | nil => intro _ _ _ ht; exact ht
  | cons cl cls ih =>
    intro nextId t hcnf ht
    simp only [evalCNF, Bool.and_eq_true] at hcnf
    exact ih (nextId + 1) (trieSet 10 nextId cl t) hcnf.2 (trieGet_trieSet_sound 10 nextId cl t ht hcnf.1)

/-! ### Bitmask-Based RUP Unit Propagation & LRAT Checker -/

/-- Set bit `l` in `falseMask` for every literal `l` in `cl`. -/
def markClauseFalse (falseMask : Nat) : List Nat -> Nat
  | [] => falseMask
  | l :: ls => markClauseFalse (falseMask ||| (1 <<< l)) ls

theorem markClauseFalse_sound {f : Nat -> Bool} :
    ∀ (cl : List Nat) (mask : Nat),
      (∀ l, mask.testBit l = true -> evalLit f l = false) ->
      evalClause f cl = false ->
      ∀ l, (markClauseFalse mask cl).testBit l = true -> evalLit f l = false := by
  intro cl
  induction cl with
  | nil => intro mask hm _; exact hm
  | cons a rest ih =>
    intro mask hm hcl
    simp only [evalClause, Bool.or_eq_false_iff] at hcl
    apply ih (mask ||| (1 <<< a)) _ hcl.2
    intro l hl
    rw [testBit_or_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq] at hl
    rcases hl with hm' | rfl
    · exact hm l hm'
    · exact hcl.1

/-- Result of scanning a hint clause under `falseMask`:
    - `0` = all literals falsified (CONFLICT!)
    - `1` = unit literal `u` (all other literals falsified)
    - `2` = non-unit (at least two un-falsified literals, invalid hint) -/
inductive ScanRes where
  | conflict : ScanRes
  | unit : Nat -> ScanRes
  | nonUnit : ScanRes

def scanClauseAux (falseMask : Nat) (cand : Option Nat) : List Nat -> ScanRes
  | [] =>
    match cand with
    | none => ScanRes.conflict
    | some u => ScanRes.unit u
  | l :: ls =>
    if falseMask.testBit l then
      scanClauseAux falseMask cand ls
    else
      match cand with
      | none => scanClauseAux falseMask (some l) ls
      | some _ => ScanRes.nonUnit

theorem scanClauseAux_conflict {f : Nat -> Bool} {falseMask : Nat}
    (hm : ∀ l, falseMask.testBit l = true -> evalLit f l = false) :
    ∀ (cl : List Nat), scanClauseAux falseMask none cl = ScanRes.conflict ->
      evalClause f cl = false := by
  intro cl
  induction cl with
  | nil => intro _; rfl
  | cons l ls ih =>
    intro h
    simp only [scanClauseAux] at h
    cases htb : falseMask.testBit l
    · rw [htb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      -- Starting from `some l`, scanClauseAux can never return `conflict`!
      have hne : ∀ (zs : List Nat) (u : Nat), scanClauseAux falseMask (some u) zs ≠ ScanRes.conflict := by
        intro zs
        induction zs with
        | nil => intro u hc; cases hc
        | cons z zs' ihz =>
          intro u hc
          simp only [scanClauseAux] at hc
          cases hzt : falseMask.testBit z
          · rw [hzt] at hc; simp at hc
          · rw [hzt] at hc; simp at hc; exact ihz u hc
      exact absurd h (hne ls l)
    · rw [htb] at h
      simp only [↓reduceIte] at h
      simp only [evalClause, hm l htb, ih h, Bool.false_or]

theorem scanClauseAux_unit_some {f : Nat -> Bool} {falseMask : Nat}
    (hm : ∀ l, falseMask.testBit l = true -> evalLit f l = false) :
    ∀ (cl : List Nat) (u w : Nat),
      scanClauseAux falseMask (some u) cl = ScanRes.unit w ->
      u = w ∧ evalClause f cl = false := by
  intro cl
  induction cl with
  | nil =>
    intro u w h
    simp only [scanClauseAux, ScanRes.unit.injEq] at h
    exact ⟨h, rfl⟩
  | cons l ls ih =>
    intro u w h
    simp only [scanClauseAux] at h
    cases htb : falseMask.testBit l
    · rw [htb] at h; simp at h
    · rw [htb] at h
      simp only [↓reduceIte] at h
      obtain ⟨heq, hrest⟩ := ih u w h
      exact ⟨heq, by simp [evalClause, hm l htb, hrest]⟩

theorem scanClauseAux_unit_none {f : Nat -> Bool} {falseMask : Nat}
    (hm : ∀ l, falseMask.testBit l = true -> evalLit f l = false) :
    ∀ (cl : List Nat) (u : Nat),
      scanClauseAux falseMask none cl = ScanRes.unit u ->
      evalClause f cl = true ->
      evalLit f u = true := by
  intro cl
  induction cl with
  | nil => intro u h; simp [scanClauseAux] at h
  | cons l ls ih =>
    intro u h hcl
    simp only [scanClauseAux] at h
    simp only [evalClause, Bool.or_eq_true] at hcl
    cases htb : falseMask.testBit l
    · rw [htb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨heq, hls_false⟩ := scanClauseAux_unit_some hm ls l u h
      subst heq
      rcases hcl with hl | hls
      · exact hl
      · rw [hls_false] at hls; exact Bool.noConfusion hls
    · rw [htb] at h
      simp only [↓reduceIte] at h
      have hlf := hm l htb
      rcases hcl with hl | hls
      · rw [hlf] at hl; exact Bool.noConfusion hl
      · exact ih u h hls

/-- Replay a list of hint clause IDs under `falseMask` until a conflict is derived. -/
def replayHints (t : ClauseTrie) : Nat -> List Nat -> Bool
  | _, [] => false
  | falseMask, hid :: rest =>
    match trieGet 10 hid t with
    | none => false
    | some cl =>
      match scanClauseAux falseMask none cl with
      | ScanRes.conflict => true
      | ScanRes.unit u => replayHints t (falseMask ||| (1 <<< (u ^^^ 1))) rest
      | ScanRes.nonUnit => false

theorem replayHints_sound {f : Nat -> Bool} {t : ClauseTrie}
    (ht : ∀ id c, trieGet 10 id t = some c -> evalClause f c = true) :
    ∀ (hints : List Nat) (falseMask : Nat),
      replayHints t falseMask hints = true ->
      (∀ l, falseMask.testBit l = true -> evalLit f l = false) ->
      False := by
  intro hints
  induction hints with
  | nil => intro _ h _; simp [replayHints] at h
  | cons hid rest ih =>
    intro falseMask h hm
    simp only [replayHints] at h
    cases hget : trieGet 10 hid t with
    | none => rw [hget] at h; exact Bool.noConfusion h
    | some cl =>
      rw [hget] at h
      dsimp only at h
      have hcl_true : evalClause f cl = true := ht hid cl hget
      cases hscan : scanClauseAux falseMask none cl with
      | conflict =>
        have hcl_false := scanClauseAux_conflict hm cl hscan
        rw [hcl_false] at hcl_true; exact Bool.noConfusion hcl_true
      | unit u =>
        rw [hscan] at h
        dsimp only at h
        have hu_true : evalLit f u = true := scanClauseAux_unit_none hm cl u hscan hcl_true
        have hneg_false : evalLit f (u ^^^ 1) = false := by
          rw [evalLit_xor_one, hu_true]; rfl
        apply ih (falseMask ||| (1 <<< (u ^^^ 1))) h
        intro l hl
        rw [testBit_or_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq] at hl
        rcases hl with hm' | rfl
        · exact hm l hm'
        · exact hneg_false
      | nonUnit => rw [hscan] at h; exact Bool.noConfusion h

/-- Verify a sequence of LRAT RUP addition steps `(stepId, newClause, hints)` ends by deriving `[]`. -/
def checkLRATSteps (t : ClauseTrie) : List (Nat × List Nat × List Nat) -> Bool
  | [] => false
  | (stepId, newCl, hints) :: rest =>
    let fm := markClauseFalse 0 newCl
    if replayHints t fm hints then
      if newCl.isEmpty then true
      else checkLRATSteps (trieSet 10 stepId newCl t) rest
    else false

theorem checkLRATSteps_sound {f : Nat -> Bool} :
    ∀ (steps : List (Nat × List Nat × List Nat)) (t : ClauseTrie),
      checkLRATSteps t steps = true ->
      (∀ id c, trieGet 10 id t = some c -> evalClause f c = true) ->
      False := by
  intro steps
  induction steps with
  | nil => intro _ h _; simp [checkLRATSteps] at h
  | cons st rest ih =>
    rcases st with ⟨stepId, newCl, hints⟩
    intro t h ht
    simp only [checkLRATSteps] at h
    cases hrep : replayHints t (markClauseFalse 0 newCl) hints
    · rw [hrep] at h; simp at h
    · rw [hrep] at h
      simp only [↓reduceIte] at h
      have hnew_true : evalClause f newCl = true := by
        cases hval : evalClause f newCl
        · exfalso
          exact replayHints_sound ht hints (markClauseFalse 0 newCl) hrep
            (markClauseFalse_sound newCl 0 (fun _ hb => by simp at hb) hval)
        · rfl
      cases hemp : newCl.isEmpty
      · rw [hemp] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ih (trieSet 10 stepId newCl t) h (trieGet_trieSet_sound 10 stepId newCl t ht hnew_true)
      · cases newCl with
        | nil => simp [evalClause] at hnew_true
        | cons _ _ => simp at hemp

/-- Top-level pure-kernel LRAT verifier: loads `cnf` with 1-based IDs and checks `steps`. -/
def checkLRAT (cnf : List (List Nat)) (steps : List (Nat × List Nat × List Nat)) : Bool :=
  checkLRATSteps (loadCNF 1 ClauseTrie.empty cnf) steps

theorem checkLRAT_sound {cnf : List (List Nat)} {steps : List (Nat × List Nat × List Nat)}
    (h : checkLRAT cnf steps = true) :
    ¬ ∃ f : Nat -> Bool, evalCNF f cnf = true := by
  rintro ⟨f, hcnf⟩
  exact checkLRATSteps_sound steps (loadCNF 1 ClauseTrie.empty cnf) h
    (loadCNF_sound cnf 1 ClauseTrie.empty hcnf (fun _ _ hg => by simp [trieGet] at hg))

/-! ### Pure-Kernel Clause Validity Checker for `q8CompactCNF` -/

def closedNbrLits (x : Nat) : List Nat :=
  [2 * x, 2 * (x ^^^ 1), 2 * (x ^^^ 2), 2 * (x ^^^ 4), 2 * (x ^^^ 8),
   2 * (x ^^^ 16), 2 * (x ^^^ 32), 2 * (x ^^^ 64), 2 * (x ^^^ 128)]

def selNbrLits (x : Nat) : List Nat :=
  [2 * x + 1, 2 * (x ^^^ 1), 2 * (x ^^^ 2), 2 * (x ^^^ 4), 2 * (x ^^^ 8),
   2 * (x ^^^ 16), 2 * (x ^^^ 32), 2 * (x ^^^ 64), 2 * (x ^^^ 128)]

/-- Check if `a, b, c < 256` are 3 pairwise distinct neighbors of some `x < 256`. -/
def hasCommonNbr3 (a b c : Nat) : Nat -> Bool
  | 0 => false
  | bit + 1 =>
    let x := a ^^^ (1 <<< bit)
    (decide (x < 256) && (fastPopcount 8 (x ^^^ b) == 1) && (fastPopcount 8 (x ^^^ c) == 1)) ||
    hasCommonNbr3 a b c bit

theorem hasCommonNbr3_sound {a b c : Nat} :
    ∀ k, k ≤ 8 -> hasCommonNbr3 a b c k = true ->
      ∃ x, x < 256 ∧ adjQ 8 x a ∧ adjQ 8 x b ∧ adjQ 8 x c := by
  intro k
  induction k with
  | zero => intro _ h; simp [hasCommonNbr3] at h
  | succ k ih =>
    intro hk h
    simp only [hasCommonNbr3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hx_lt, hxb⟩, hxc⟩ | hrec
    · refine ⟨a ^^^ (1 <<< k), hx_lt, ?_, ?_, ?_⟩
      · unfold adjQ hammingDist
        have h1 : (a ^^^ (1 <<< k)) ^^^ a = 2 ^ k := by
          rw [Nat.xor_comm a (1 <<< k), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.shiftLeft_eq, Nat.one_mul]
        rw [h1]
        exact popcount_two_pow (by omega)
      · unfold adjQ hammingDist; rw [← fastPopcount_eq_popcount]; exact hxb
      · unfold adjQ hammingDist; rw [← fastPopcount_eq_popcount]; exact hxc
    · exact ih (by omega) hrec

/-- Check whether a Nat-encoded clause `cl` is a valid instance of one of the 7 clause families
    guaranteed by `IsNormalizedTightQ8Path f`. -/
def isValidQ8Clause (cl : List Nat) : Bool :=
  match cl with
  | [l0] =>
    if l0 % 2 == 0 then
      let v := l0 / 2
      v == 0 || v == 1 || v == 3 || v == 7 || v == 15
    else
      let v := l0 / 2
      v == 2 || v == 4 || v == 8 || v == 16 || v == 32 || v == 64 || v == 128
  | [l0, l1, l2] =>
    let a := l0 / 2; let b := l1 / 2; let c := l2 / 2
    (l0 % 2 == 1) && (l1 % 2 == 1) && (l2 % 2 == 1) &&
    decide (a < 256) && decide (b < 256) && decide (c < 256) &&
    (a != b) && (a != c) && (b != c) &&
    hasCommonNbr3 a b c 8
  | [l0, l1, l2, l3] =>
    let a := l0 / 2; let b := l1 / 2; let x := l2 / 2; let q := l3 / 2
    (l0 % 2 == 1) && (l1 % 2 == 1) &&
    decide (x < 256) && decide (a < 256) && decide (b < 256) &&
    (a != b) && (fastPopcount 8 (x ^^^ a) == 1) && (fastPopcount 8 (x ^^^ b) == 1) &&
    (q == (x ^^^ a ^^^ b)) &&
    (((l2 % 2 == 0) && (l3 % 2 == 0)) || ((l2 % 2 == 1) && (l3 % 2 == 1)))
  | l0 :: _ =>
    let x := l0 / 2
    decide (x < 256) &&
    ((l0 % 2 == 0 && cl == closedNbrLits x) || (l0 % 2 == 1 && cl == selNbrLits x))
  | [] => false

private theorem closedNbrLits_true {f : Nat -> Bool} {x : Nat}
    (h : f x = true ∨ ∃ b, b < 8 ∧ f (x ^^^ (1 <<< b)) = true) :
    evalClause f (closedNbrLits x) = true := by
  simp only [closedNbrLits, evalClause, evalLit_pos, Bool.or_eq_true, Bool.or_false]
  rcases h with hx | ⟨b, hb, hfb⟩
  · exact Or.inl hx
  · right
    match b, hb with
    | 0, _ => exact Or.inl hfb
    | 1, _ => exact Or.inr (Or.inl hfb)
    | 2, _ => exact Or.inr (Or.inr (Or.inl hfb))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl hfb)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfb))))
    | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfb)))))
    | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfb))))))
    | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfb))))))

private theorem selNbrLits_true {f : Nat -> Bool} {x : Nat}
    (h : f x = true -> ∃ b, b < 8 ∧ f (x ^^^ (1 <<< b)) = true) :
    evalClause f (selNbrLits x) = true := by
  simp only [selNbrLits, evalClause, evalLit_neg, evalLit_pos, Bool.or_eq_true, Bool.or_false]
  cases hfx : f x
  · left; rfl
  · right
    obtain ⟨b, hb, hfb⟩ := h hfx
    match b, hb with
    | 0, _ => exact Or.inl hfb
    | 1, _ => exact Or.inr (Or.inl hfb)
    | 2, _ => exact Or.inr (Or.inr (Or.inl hfb))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl hfb)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfb))))
    | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfb)))))
    | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfb))))))
    | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfb))))))

theorem isValidQ8Clause_sound {f : Nat -> Bool} (hf : IsNormalizedTightQ8Path f)
    {cl : List Nat} (h : isValidQ8Clause cl = true) : evalClause f cl = true := by
  match cl with
  | [] => simp [isValidQ8Clause] at h
  | [l0] =>
    simp only [isValidQ8Clause] at h
    by_cases hp : l0 % 2 == 0
    · simp only [hp, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
      simp only [evalClause, evalLit, hp, ↓reduceIte, Bool.or_false]
      rcases h with (((h0 | h1) | h3) | h7) | h15
      · rw [h0]; exact hf.seed_pos.1
      · rw [h1]; exact hf.seed_pos.2.1
      · rw [h3]; exact hf.seed_pos.2.2.1
      · rw [h7]; exact hf.seed_pos.2.2.2.1
      · rw [h15]; exact hf.seed_pos.2.2.2.2
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
      simp only [evalClause, evalLit, hp, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.not_eq_true']
      rcases h with (((((h2 | h4) | h8) | h16) | h32) | h64) | h128
      · rw [h2]; exact hf.seed_neg 1 (by omega) (by omega)
      · rw [h4]; exact hf.seed_neg 2 (by omega) (by omega)
      · rw [h8]; exact hf.seed_neg 3 (by omega) (by omega)
      · rw [h16]; exact hf.seed_neg 4 (by omega) (by omega)
      · rw [h32]; exact hf.seed_neg 5 (by omega) (by omega)
      · rw [h64]; exact hf.seed_neg 6 (by omega) (by omega)
      · rw [h128]; exact hf.seed_neg 7 (by omega) (by omega)
  | [l0, l1] =>
    simp only [isValidQ8Clause, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨_, ⟨_, hc⟩ | ⟨_, hc⟩⟩
    · simp [closedNbrLits] at hc
    · simp [selNbrLits] at hc
  | [l0, l1, l2] =>
    simp only [isValidQ8Clause, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, ha⟩, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩, hcom⟩
    obtain ⟨x, hx, hxa, hxb, hxc⟩ := hasCommonNbr3_sound 8 (Nat.le_refl _) hcom
    have htrip := hf.at_most_2_nbrs x (l0 / 2) (l1 / 2) (l2 / 2) hx ha hb hc hab hac hbc hxa hxb hxc
    have hp0' : (l0 % 2 == 0) = false := by simp [hp0]
    have hp1' : (l1 % 2 == 0) = false := by simp [hp1]
    have hp2' : (l2 % 2 == 0) = false := by simp [hp2]
    simp only [evalClause, evalLit, hp0', hp1', hp2', Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_true, Bool.or_false, Bool.not_eq_true']
    rcases htrip with hfa | hfb | hfc
    · exact Or.inl hfa
    · exact Or.inr (Or.inl hfb)
    · exact Or.inr (Or.inr hfc)
  | [l0, l1, l2, l3] =>
    simp only [isValidQ8Clause, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hx⟩, ha⟩, hb⟩, hab⟩, hxa⟩, hxb⟩, hq⟩, hpol⟩
    have hadj_a : adjQ 8 (l2 / 2) (l0 / 2) := by
      unfold adjQ hammingDist; rw [← fastPopcount_eq_popcount]; exact hxa
    have hadj_b : adjQ 8 (l2 / 2) (l1 / 2) := by
      unfold adjQ hammingDist; rw [← fastPopcount_eq_popcount]; exact hxb
    have hp0' : (l0 % 2 == 0) = false := by simp [hp0]
    have hp1' : (l1 % 2 == 0) = false := by simp [hp1]
    simp only [evalClause, evalLit, hp0', hp1', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.or_false]
    cases hfa : f (l0 / 2)
    · left; rfl
    · cases hfb : f (l1 / 2)
      · right; left; rfl
      · right; right
        rcases hpol with ⟨hp2, hp3⟩ | ⟨hp2, hp3⟩
        · simp only [hp2, hp3, beq_self_eq_true, ↓reduceIte, hq]
          exact hf.pos_sq (l2 / 2) (l0 / 2) (l1 / 2) hx ha hb hab hadj_a hadj_b hfa hfb
        · have hp2' : (l2 % 2 == 0) = false := by simp [hp2]
          have hp3' : (l3 % 2 == 0) = false := by simp [hp3]
          simp only [hp2', hp3', Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', hq]
          exact hf.neg_sq (l2 / 2) (l0 / 2) (l1 / 2) hx ha hb hab hadj_a hadj_b hfa hfb
  | l0 :: l1 :: l2 :: l3 :: l4 :: rest =>
    simp only [isValidQ8Clause, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨hx, ⟨_, hcl⟩ | ⟨_, hcl⟩⟩
    · rw [hcl]; exact closedNbrLits_true (hf.closed_dom (l0 / 2) hx)
    · rw [hcl]; exact selNbrLits_true (hf.sel_nbr (l0 / 2) hx)

def checkAllValidQ8 : List (List Nat) -> Bool
  | [] => true
  | cl :: cls => isValidQ8Clause cl && checkAllValidQ8 cls

theorem checkAllValidQ8_sound {f : Nat -> Bool} (hf : IsNormalizedTightQ8Path f)
    {cnf : List (List Nat)} (h : checkAllValidQ8 cnf = true) : evalCNF f cnf = true := by
  induction cnf with
  | nil => rfl
  | cons cl cls ih =>
    simp only [checkAllValidQ8, Bool.and_eq_true] at h
    simp only [evalCNF, Bool.and_eq_true]
    exact ⟨isValidQ8Clause_sound hf h.1, ih h.2⟩

/-! ### Pure-Kernel (rfl) Certifications of Compact Q_8 CNF Validity & LRAT UNSAT -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_q8CompactCNF_valid : checkAllValidQ8 q8CompactCNF = true := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem check_q8CompactLRAT_ok : checkLRAT q8CompactCNF q8CompactLRAT = true := by rfl

/-- Pure-kernel LRAT UNSAT certificate for the compact 578-clause Q_8 formula. -/
theorem q8_compact_unsat : ¬ ∃ f : Nat -> Bool, evalCNF f q8CompactCNF = true :=
  checkLRAT_sound check_q8CompactLRAT_ok

/-- No membership function `f : Nat -> Bool` satisfies the normalized tight Q_8 path axioms. -/
theorem normalized_tight_q8_unsat : ¬ ∃ f : Nat -> Bool, IsNormalizedTightQ8Path f := by
  rintro ⟨f, hf⟩
  exact q8_compact_unsat ⟨f, checkAllValidQ8_sound hf check_q8CompactCNF_valid⟩

end CircuitCodes
