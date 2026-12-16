module

public import Vohra.Profiles.Basic
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Section 5.1. The declared outcomes are the full feasible set.
Starting the search at the rule's chosen outcome needs no default outcome
and preserves any efficient tie breaking supplied by the rule. -/

namespace Vohra.Profiles
open Efficiency
variable {m n k : ℕ}

namespace Welfare

/-- Scan all outcomes, replacing the incumbent only on a strict gain. -/
def pick (v : Fin k → ℚ) (a : Fin k) : Fin k :=
  (List.finRange k).foldl (fun x y => if v x < v y then y else x) a

private theorem scan (v : Fin k → ℚ) (xs : List (Fin k)) (a : Fin k) :
    let b := xs.foldl (fun x y => if v x < v y then y else x) a
    v a ≤ v b ∧ (∀ t ∈ xs, v t ≤ v b) ∧ (v b ≤ v a → b = a) := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.forall_mem_cons]
    by_cases h : v a < v y
    · rw [ite_eq_left h]
      obtain ⟨le, all, _⟩ := ih y
      exact ⟨h.le.trans le, ⟨le, all⟩, fun back => (h.not_ge (le.trans back)).elim⟩
    rw [ite_eq_right h]
    obtain ⟨le, all, keep⟩ := ih a
    exact ⟨le, ⟨(le_of_not_gt h).trans le, all⟩, keep⟩

/-- For a finite nonempty set of outcomes with rational scores, the search from any initial
outcome returns an outcome scoring at least as high as every alternative. -/
theorem pick_max (v : Fin k → ℚ) (a t : Fin k) : v t ≤ v (pick v a) :=
  (scan v (List.finRange k) a).2.1 t (List.mem_finRange t)

/-- For a finite nonempty set of outcomes with rational scores, the search keeps its initial
outcome exactly when no alternative scores higher. -/
theorem pick_eq_iff (v : Fin k → ℚ) (a : Fin k) :
    pick v a = a ↔ ∀ t, v t ≤ v a := by
  constructor
  · intro h t
    exact (pick_max v a t).trans_eq (congrArg v h)
  · intro h
    exact (scan v (List.finRange k) a).2.2 (h _)

end Welfare

variable (M : Market m n k)

/-- Total reported value of a declared outcome, computed exactly. -/
def total (r : Profile m n) (a : Fin k) : ℚ := ∑ i, M.value i (r i) a

/-- The efficient rule retains the submitted choice when it maximizes welfare. -/
def efficientRule (r : Profile m n) : Fin k := Welfare.pick (total M r) (M.give r)

/-- Return the first inefficient profile together with a welfare maximizer. -/
def inefficient : Option (Profile m n × Fin k) :=
  ((profiles m n).find? fun r => decide (efficientRule M r ≠ M.give r)).map
    fun r => (r, efficientRule M r)

/-- In a finite market with rational private values, the computed total for any report profile
and outcome equals the sum of the reported values interpreted as real numbers. -/
theorem total_real (r : Profile m n) (a : Fin k) :
    (total M r a : ℝ) = welfare M.realValue r a := by
  simp [total, welfare, Market.realValue]

/-- For a finite table listing all feasible outcomes and all combinations of a shared report set
for bidders with rational private values of either sign, the computed rule maximizes total
reported value over the listed outcomes at every profile. -/
theorem efficientRule_efficient : Efficient M.realValue (efficientRule M) := by
  intro r a
  rw [← total_real, ← total_real, Rat.cast_le]
  exact Welfare.pick_max _ _ _

/-- For a finite table listing all feasible outcomes and all combinations of a shared report set
for bidders with rational private values of either sign, the search keeps the submitted choice
at a profile exactly when it ties or beats every alternative in total value. -/
theorem efficientRule_eq_iff (r : Profile m n) :
    efficientRule M r = M.give r ↔
      ∀ a, welfare M.realValue r a ≤ welfare M.realValue r (M.give r) := by
  simp only [efficientRule, Welfare.pick_eq_iff, ← total_real, Rat.cast_le]

/-- For a finite table listing all feasible outcomes and all combinations of a shared report set
for bidders with rational private values of either sign, the search reports no improvement
exactly when the submitted rule maximizes total value at every profile. -/
theorem inefficient_iff :
    inefficient M = none ↔ Efficient M.realValue M.give := by
  rw [inefficient, Option.map_eq_none_iff, List.find?_eq_none]
  simp [efficientRule_eq_iff, Efficient]

/-- An efficient finite rational market is exactly a fixed point of the
computed allocation rule, including profiles with welfare ties. -/
theorem efficientRule_fixed :
    efficientRule M = M.give ↔ Efficient M.realValue M.give := by
  rw [funext_iff]
  simp only [efficientRule_eq_iff, Efficient]

/-- For a finite table listing all feasible outcomes and all combinations of a shared report set
for bidders with rational private values of either sign, any profile and alternative the search
returns strictly improve on the submitted choice at that profile and attain the greatest total
value there. -/
theorem inefficient_some {r : Profile m n} {a : Fin k}
    (h : inefficient M = some (r,a)) :
    total M r (M.give r) < total M r a ∧
    welfare M.realValue r (M.give r) < welfare M.realValue r a ∧
    ∀ b, welfare M.realValue r b ≤ welfare M.realValue r a := by
  obtain ⟨s,hs,eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have found := List.find?_some hs
  have ne : efficientRule M s ≠ M.give s := of_decide_eq_true found
  have best := efficientRule_efficient M s
  have lt : welfare M.realValue s (M.give s) < welfare M.realValue s (efficientRule M s) :=
    lt_of_not_ge fun back => ne ((efficientRule_eq_iff M s).mpr fun b => (best b).trans back)
  exact ⟨by rwa [← Rat.cast_lt (K := ℝ), total_real, total_real], lt, best⟩

/-- The returned profile and alternative have strictly higher rational
total value than the submitted choice in that same profile. -/
theorem inefficient_sound {r : Profile m n} {a : Fin k}
    (h : inefficient M = some (r,a)) : total M r (M.give r) < total M r a :=
  (inefficient_some M h).1

/-- Whenever a finite rational rule is inefficient the executable search
returns a profile and an improving outcome. -/
theorem inefficient_complete :
    (∃ r a, inefficient M = some (r,a)) ↔ ¬Efficient M.realValue M.give := by
  rw [← inefficient_iff]
  cases inefficient M with
  | none => simp
  | some z => rcases z with ⟨r,a⟩; simp

end Vohra.Profiles
