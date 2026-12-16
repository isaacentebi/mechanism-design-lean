module

public import Vohra.ChoiceChecks.Choice

@[expose] public section

/-! A restricted common domain with two voters, four alternatives, and
three admissible strict ballots per voter. Every pair can be reversed,
but no ballot puts x first. -/

namespace Vohra.ChoiceChecks.Restricted
open Vohra.Arrow Vohra.Arrow.Choice

abbrev A := Fin 4
abbrev R := Fin 3
abbrev P := Bool → R

/-- Alternatives numbered x=0, y=1, z=2, w=3. Ballots are zxyw, wxyz, yxzw. -/
def position (r : R) (a : A) : ℕ :=
  if r = 0 then (if a = 2 then 0 else if a = 0 then 1 else if a = 1 then 2 else 3)
  else if r = 1 then (if a = 3 then 0 else if a = 0 then 1 else if a = 1 then 2 else 3)
  else if a = 1 then 0 else if a = 0 then 1 else if a = 2 then 2 else 3

/-- Each of the ballots zxyw, wxyz and yxzw lists the four alternatives in distinct positions.
-/
theorem position_injective : ∀ r : R, ∀ a b, position r a = position r b → a = b := by decide

def ballot (r : R) : Ranking A where
  pref x y := position r x < position r y
  irrefl _ := lt_irrefl _
  trans := fun h k => lt_trans h k
  total := fun e => lt_or_gt_of_ne (fun eq => e (position_injective r _ _ eq))

/-- The three ballots zxyw, wxyz and yxzw, read from best to worst, give different strict
rankings of the four alternatives. -/
theorem ballot_injective : Function.Injective ballot := by
  have check : ∀ r s : R, (∀ a b, position r a < position r b ↔
      position s a < position s b) → r = s := by decide
  intro r s h
  apply check r s
  intro a b
  change (ballot r).pref a b ↔ (ballot s).pref a b
  rw [h]

/-- Among the strict ballots zxyw, wxyz and yxzw, listed best first, each pair of distinct
options appears in both orders. -/
theorem reversible : ∀ x y : A, x ≠ y → ∃ r : R, (ballot r).pref x y := by
  change ∀ x y : A, x ≠ y → ∃ r : R, position r x < position r y
  decide

/-- The symmetric table of winners in ballot order is zxx / xwy / xyy. -/
def out (a b : R) : A :=
  if a = b then (if a = 0 then 2 else if a = 1 then 3 else 1)
  else if a = 0 ∨ b = 0 then 0 else 1

def f (p : P) := out (p false) (p true)

/-- When two voters each choose among zxyw, wxyz and yxzw (best first) and the winner rows in
that ballot order are zxx, xwy and xyy, no winner is unanimously beaten by a rival. -/
theorem pareto : ParetoOn ballot f := by
  have check : ∀ (a b : R) (x y : A), x ≠ y → position a x < position a y →
      position b x < position b y → out a b ≠ y := by decide
  intro p x y ne h
  exact check _ _ _ _ ne (h false) (h true)

/-- When two voters each choose among zxyw, wxyz and yxzw (best first) and the winner rows in
that ballot order are zxx, xwy and xyy, the winner stays chosen whenever both voters preserve
all comparisons in its favor. -/
theorem monotone : MonotoneOn ballot f := by
  have check : ∀ a b c d : R, (∀ y, position a (out a b) < position a y →
        position c (out a b) < position c y) →
      (∀ y, position b (out a b) < position b y →
        position d (out a b) < position d y) → out c d = out a b := by decide
  intro p q h
  exact check (p false) (p true) (q false) (q true) (h false) (h true)

def p : P := fun i => if i then 2 else 0
def q : P := fun i => if i then 2 else 1

/-- When two voters each choose among zxyw, wxyz and yxzw (best first) and the winner rows in
that ballot order are zxx, xwy and xyy, holding the second ballot at yxzw and changing the
first from zxyw to wxyz leaves only the first voter preferring x to y and changes the winner
from x to y. -/
theorem witness :
    f p = 0 ∧ f q = 1 ∧ votes ballot p 0 1 = {false} ∧ votes ballot q 0 1 = {false} := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> ext i <;> cases i <;>
    simp only [votes, Set.mem_ofPred_eq, Set.mem_singleton_iff, ballot] <;> decide

noncomputable abbrev g := excludedDecision ballot f

/-- When two voters each choose among zxyw, wxyz and yxzw (best first) and the winner rows in
that ballot order are zxx, xwy and xyy, both x and y can win when only the first voter prefers
x to y, so the two exclusion scores in (2.9) sum to zero. -/
theorem complement_fails :
    g 0 1 {false} + g 1 0 ({false} : Set Bool)ᶜ = 0 := by
  obtain ⟨a, b, u, v⟩ := witness
  have e : votes ballot p 1 0 = ({false} : Set Bool)ᶜ := by
    rw [votes_reverse ballot p (by decide : (0 : A) ≠ 1), u]
  unfold g excludedDecision
  rw [ite_eq_right (fun k => k.2 q v b), ite_eq_right (fun k => k.2 p e a)]

/-- When two voters each choose among zxyw, wxyz and yxzw (best first) and the winner rows in
that ballot order are zxx, xwy and xyy, the rule rejects unanimously beaten options and keeps
winners who lose no favorable comparisons, yet both x and y can win when only the first voter
prefers x to y, violating (2.9). -/
theorem counterexample :
    ParetoOn ballot f ∧ MonotoneOn ballot f ∧ votes ballot p 0 1 = {false} ∧
      g 0 1 {false} + g 1 0 ({false} : Set Bool)ᶜ ≠ 1 :=
  ⟨pareto, monotone, witness.2.2.1, by rw [complement_fails]; decide⟩

/-- When each of two voters chooses among zxyw, wxyz and yxzw (best first), no allowed profile
puts x and y in the top two places on both ballots with only the first voter preferring x to
y. -/
theorem missing_top : ¬∃ r : P, TopPair {false} 0 1 (joint ballot r) := by
  rintro ⟨r, hr⟩
  exact counterexample.2.2.2 (top_pair_complement pareto monotone (by decide) hr)

end Vohra.ChoiceChecks.Restricted
