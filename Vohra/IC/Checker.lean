module

public import Vohra.IC.Floyd

@[expose] public section

/-! The finite checker. All decisions use exact rational arithmetic. The impossibility
certificate excludes even irrational payments, not just payments on a grid. -/

namespace Vohra.Checker
open Network IC Floyd
attribute [local instance] Network.complete
variable {n : ℕ}

abbrev Input (n : ℕ) := Table (Fin n) ℚ

inductive Answer (n : ℕ) where
  | payments (p : Fin n → ℚ)
  | cycle (start : Fin n) (moves : List (Move n)) (weight : ℚ)

def price (M : Matrix n) (i : Fin n) : ℚ := (M ⟨0, Nat.zero_lt_of_lt i.isLt⟩ i).weight

def solve (U : Input n) : Answer n :=
  let M := paths (arc U)
  match (List.finRange n).find? (fun i => decide ((M i i).weight < 0)) with
  | some i => .cycle i (M i i).moves (M i i).weight
  | none => .payments (price M)

def check {A : Type} (v : Fin n → A → ℚ) (g : Fin n → A) : Answer n :=
  solve (table v g)

def findLie (U : Input n) (p : Fin n → ℚ) (moves : List (Move n)) : Option (Move n) :=
  moves.find? fun m => decide (0 < gain U p m.1 m.2)

def allMoves (n : ℕ) : List (Move n) :=
  (List.finRange n).flatMap fun t => (List.finRange n).map fun s => (t,s)

def audit (U : Input n) (p : Fin n → ℚ) := findLie U p (allMoves n)

def optOut (U : Input n) (p : Fin n → ℚ) : Option (Fin n) :=
  (List.finRange n).find? fun t => decide (U t t - p t < 0)

/-- With other reports fixed, finitely many private types, rational charges and rational values
averaged over any lotteries, the participation check returns no type exactly when every type’s
truthful value minus charge is at least the outside option of zero. -/
theorem optOut_iff (U : Input n) (p : Fin n → ℚ) : optOut U p = none ↔ IR U p := by
  rw [optOut, List.find?_eq_none]
  constructor
  · intro h i
    exact not_lt.mp fun hn => h i (List.mem_finRange _) (decide_eq_true hn)
  exact fun h i _ hn => not_lt.mpr (h i) (of_decide_eq_true hn)

/-- With other reports fixed, finitely many private types, rational charges and rational values
averaged over any lotteries, each type named by the participation check gets a truthful value
minus charge below the outside option of zero. -/
theorem optOut_sound {U : Input n} {p : Fin n → ℚ} {t : Fin n} (h : optOut U p = some t) :
    U t t - p t < 0 := by
  unfold optOut at h
  have hh := List.find?_some h
  exact of_decide_eq_true hh

def realTable (U : Input n) : Table (Fin n) ℝ := fun i j => U i j

theorem real_honest {U : Input n} {p : Fin n → ℚ} (h : Honest U p) :
    Honest (realTable U) (fun i => (p i : ℝ)) := by
  intro t s
  simpa [realTable] using (Rat.cast_le (K := ℝ)).mpr (h t s)

theorem real_arc (U : Input n) :
    arc (realTable U) = fun i j => ((arc U i j : ℚ) : ℝ) := by
  funext i j
  simp [arc, realTable]

theorem prices_honest (U : Input n) (h : Regular (paths (arc U))) :
    Honest U (price (paths (arc U))) := by
  intro t s
  have hh := row_feasible (arc U) h ⟨0, Nat.zero_lt_of_lt t.isLt⟩ s t
  unfold arc at hh
  unfold price
  unfold arc
  linarith

/-- For a finite table of rational private values and fixed rational charges, any lie the search
returns belongs to the supplied list and strictly raises value minus charge. -/
theorem findLie_sound {U : Input n} {p : Fin n → ℚ} {moves : List (Move n)} {m : Move n}
    (h : findLie U p moves = some m) : m ∈ moves ∧ 0 < gain U p m.1 m.2 :=
  by
    unfold findLie at h
    have hh := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hh⟩

/-- For any finite rational table of private values and fixed rational charges, the audit finds no lie exactly when truthful reporting weakly maximizes value minus the charge for every type. -/
theorem audit_iff (U : Input n) (p : Fin n → ℚ) : audit U p = none ↔ Honest U p := by
  rw [audit, findLie, List.find?_eq_none]
  constructor
  · intro h t s
    exact sub_nonpos.mp (not_lt.mp fun hp => h (t,s) (by simp [allMoves]) (decide_eq_true hp))
  exact fun h m _ hp => not_lt.mpr (sub_nonpos.mpr (h m.1 m.2)) (of_decide_eq_true hp)

theorem reports_gain (U : Input n) (p : Fin n → ℝ) {a b : Fin n} (r : Route a b) :
    ((reports r).map fun m => gain (realTable U) p m.1 m.2).sum =
      cost (fun s t => gain (realTable U) p t s) r := by
  induction r with
  | nil => simp [reports]
  | cons r e ih => simp [reports, ih, add_comm]

private theorem findLie_exists (U : Input n) (p : Fin n → ℚ) {i : Fin n} (r : Route i i)
    (h : cost (arc (realTable U)) r < 0) : ∃ m, findLie U p (reports r) = some m := by
  cases he : findLie U p (reports r) with
  | some m => exact ⟨m, rfl⟩
  | none =>
    rw [findLie, List.find?_eq_none] at he
    have hsum : ((reports r).map fun m =>
        gain (realTable U) (fun j => (p j : ℝ)) m.1 m.2).sum ≤ 0 := by
      apply le_trans (List.sum_le_length_nsmul _ 0 _) (by simp)
      intro x hx
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
      have hh : gain U p m.1 m.2 ≤ 0 := not_lt.mp (fun h => he m hm (decide_eq_true h))
      simpa [gain, realTable] using (Rat.cast_nonpos (K := ℝ)).mpr hh
    rw [reports_gain, cycle_gain] at hsum
    linarith

/-- The semantics of both answers, including the actual reported moves. -/
def Correct (U : Input n) : Answer n → Prop
  | .payments p => Honest U p ∧ Honest (realTable U) (fun t => (p t : ℝ))
  | .cycle i moves w =>
      (∃ r : Route i i, reports r = moves ∧ cost (arc (realTable U)) r = (w : ℝ)) ∧
      w < 0 ∧ ¬ Implementable (realTable U) ∧
      (∀ p : Fin n → ℝ, (moves.map fun m => gain (realTable U) p m.1 m.2).sum = -(w : ℝ)) ∧
      ∀ p : Fin n → ℚ, ∃ m, findLie U p moves = some m ∧ m ∈ moves ∧ 0 < gain U p m.1 m.2

/-- On a rational table with payoff equal to value less price, any genuine
negative cycle of reports rules out all real truthful charges and the scan
finds a profitable deviation on it at every rational price vector. -/
theorem correct_cycle (U : Input n) {i : Fin n} (r : Route i i)
    {moves : List (Move n)} {w : ℚ} (hr : reports r = moves)
    (hc : cost (arc (realTable U)) r = (w : ℝ)) (hn : w < 0) :
    Correct U (.cycle i moves w) := by
  have hneg : cost (arc (realTable U)) r < 0 := by rw [hc]; exact Rat.cast_lt_zero.mpr hn
  refine ⟨⟨r,hr,hc⟩, hn, fun h => (not_lt.mpr ((rochet _).mp h i r)) hneg, ?_, ?_⟩
  · intro p
    rw [← hr, reports_gain, cycle_gain, hc]
  intro p
  rw [← hr]
  obtain ⟨m, hm⟩ := findLie_exists U p r hneg
  exact ⟨m,hm,findLie_sound hm⟩

/-- With other reports fixed and a finite table of rational private values, using expected values
for lotteries, the checker returns rational charges making honesty maximize value minus charge or
a negative cycle ruling out all truthful real charges and revealing a profitable listed lie at any
rational prices. -/
theorem solve_correct (U : Input n) : Correct U (solve U) := by
  unfold solve
  dsimp only
  split
  next i he =>
    have hnegBool := List.find?_some he
    have hn : (paths (arc U) i i).weight < 0 := of_decide_eq_true hnegBool
    obtain ⟨r, hr, hc⟩ := valid_paths (arc U) i i
    rw [← real_arc] at hc
    exact correct_cycle U r hr hc hn
  next he =>
    rw [List.find?_eq_none] at he
    have hh := prices_honest U (fun i => not_lt.mp fun h => he i (List.mem_finRange i)
      (decide_eq_true h))
    exact ⟨hh, real_honest hh⟩

/-- Given any finite list of private types, a rational value for each type and outcome and a deterministic allocation table, the checker certifies honest charges or returns a refuting cycle under quasilinear utility. -/
theorem check_correct {A : Type} (v : Fin n → A → ℚ) (g : Fin n → A) :
    Correct (table v g) (check v g) := solve_correct _

end Vohra.Checker
