module

public import Vohra.LatticeMenu.Repair
public import Mathlib.Topology.UnitInterval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The remark after OPT2 on page 118 leaves the lattice hypotheses unspecified.
Here each higher type values every strict increase in the product order strictly more.
One buyer has equally likely types 0, 1, 2 and a separate outside option worth zero.
Bundles give the shares of goods A and B, each in the closed interval from zero to one. -/

namespace Vohra.LatticeMenu
open IC Optimal Finset
noncomputable section

abbrev T := Fin 3
abbrev Bundle := unitInterval × unitInterval
abbrev Rule := T → Bundle

def mass (_ : T) : ℝ := 1/3

def itemA : T → ℝ := ![3,4,9]
def itemB : T → ℝ := ![2,7,13]

def value (t : T) (x : Bundle) : ℝ :=
  itemA t * (x.1 : ℝ) + itemB t * (x.2 : ℝ)

def revenue (p : T → ℝ) : ℝ := ∑ t, mass t * p t

def Whole (q : Rule) : Prop :=
  ∀ t, ((q t).1 = 0 ∨ (q t).1 = 1) ∧ ((q t).2 = 0 ∨ (q t).2 = 1)

/-- The three types all have strictly positive probability under the uniform law. -/
theorem positive (t : T) : 0 < mass t := by norm_num [mass]

/-- The uniform probabilities on the three types sum to one. -/
theorem total : ∑ t, mass t = 1 := by norm_num [Fin.sum_univ_three, mass]

/-- A positive weighted sum of the two shares strictly increases along every strict comparison of
bundles in the product order. -/
theorem weighted_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (fun x : Bundle => a * (x.1 : ℝ) + b * (x.2 : ℝ)) := by
  intro x y h
  have h₁ : (x.1 : ℝ) ≤ y.1 := h.le.1
  have h₂ : (x.2 : ℝ) ≤ y.2 := h.le.2
  rcases h₁.eq_or_lt with he | lt
  · have lt : (x.2 : ℝ) < y.2 := h₂.lt_of_ne fun e => h.ne (Prod.ext (Subtype.ext he) (Subtype.ext e))
    exact add_lt_add_of_le_of_lt (by rw [he]) (mul_lt_mul_of_pos_left lt hb)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt ha) (mul_le_mul_of_nonneg_left h₂ hb.le)

private theorem increasing_items {s t : T} (hst : s < t) :
    itemA s < itemA t ∧ itemB s < itemB t := by
  fin_cases s <;> fin_cases t <;> norm_num [Fin.lt_def, itemA, itemB] at *

/-- In the two-good example every type values the empty bundle at zero. -/
theorem value_zero (t : T) : value t 0 = 0 := by simp [value]

/-- In the two-good example every type strictly prefers a larger bundle in the coordinatewise order
at equal prices. -/
theorem increasing_bundles (t : T) : StrictMono (value t) := by
  apply weighted_strict
  · fin_cases t <;> norm_num [itemA]
  · fin_cases t <;> norm_num [itemB]

/-- On the full square of two-good allocations every higher type values every strict coordinatewise
increase strictly more. -/
theorem differences : StrictDifferences value := by
  intro s t hst x y hxy
  obtain ⟨ha,hb⟩ := increasing_items hst
  have h := weighted_strict (sub_pos.mpr ha) (sub_pos.mpr hb) hxy
  unfold value
  linarith

/-- Each fractional two-good bundle has nondecreasing value in the three ordered types. -/
theorem increasing_types (x : Bundle) : Monotone fun t => value t x := by
  intro s t hst
  have h := differences.weak hst (show (0 : Bundle) ≤ x from ⟨x.1.property.1,x.2.property.1⟩)
  simpa only [value_zero, sub_zero] using h

/-- At each type the values of any two bundles sum to the values of their coordinatewise minimum and
maximum. -/
theorem modular (t : T) (x y : Bundle) :
    value t (x ⊓ y) + value t (x ⊔ y) = value t x + value t y := by
  have split (a b : unitInterval) :
      ((a ⊓ b : unitInterval) : ℝ) + ((a ⊔ b : unitInterval) : ℝ) = (a : ℝ) + b := by
    rcases le_total a b with h | h
    · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
    · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]
  unfold value
  change itemA t * ((x.1 ⊓ y.1 : unitInterval) : ℝ) + itemB t * ((x.2 ⊓ y.2 : unitInterval) : ℝ) +
    (itemA t * ((x.1 ⊔ y.1 : unitInterval) : ℝ) + itemB t * ((x.2 ⊔ y.2 : unitInterval) : ℝ)) = _
  linarith [congrArg (fun z => itemA t * z) (split x.1 y.1),
    congrArg (fun z => itemB t * z) (split x.2 y.2)]

private theorem next0 : nextType (0 : T) = 1 := by
  have a := next_le (show (0 : T) < 1 by decide)
  have b := lt_next (show (0 : T) < 1 by decide)
  exact (show ∀ x : T, x ≤ 1 → 0 < x → x = 1 by decide) _ a b

private theorem next1 : nextType (1 : T) = 2 := by
  have a := next_le (show (1 : T) < 2 by decide)
  have b := lt_next (show (1 : T) < 2 by decide)
  exact (show ∀ x : T, x ≤ 2 → 1 < x → x = 2 by decide) _ a b

private theorem next2 : nextType (2 : T) = 2 := by
  have a := le_next (2 : T)
  exact (show ∀ x : T, 2 ≤ x → x = 2 by decide) _ a

/-- For any values on the three equally likely ordered types, three times the OPT2 objective equals
the sum of truthful values minus twice the first increase in value on the first award and the second
increase on the second award. -/
theorem objective_three {A : Type} (v : T → A → ℝ) (q : T → A) :
    3 * objective v mass q = v 0 (q 0) + v 1 (q 1) + v 2 (q 2) -
      2 * (v 1 (q 0) - v 0 (q 0)) - (v 2 (q 1) - v 1 (q 1)) := by
  rw [objective_eq positive, payment_identity]
  have tail : tailMass mass = ![2/3,1/3,0] := by
    funext t
    simp only [tailMass, sum_filter, Fin.sum_univ_three]
    fin_cases t <;> norm_num [Fin.lt_def, mass]
  rw [Fin.sum_univ_three]
  simp [tail, increment, next0, next1, next2, mass]
  ring

/-- With the three equally likely additive types, three times the OPT2 objective weights their
shares of A and B by (1,−8), (−1,1) and (9,13) respectively. -/
theorem objective_formula (q : Rule) :
    3 * objective value mass q =
      (q 0).1.val - 8 * (q 0).2.val - (q 1).1.val + (q 1).2.val +
      9 * (q 2).1.val + 13 * (q 2).2.val := by
  rw [objective_three]
  simp [value, itemA, itemB]
  ring

/-- The two-good OPT2 objective before imposing monotonicity is at most 8 for every fractional
assignment. -/
theorem upper (q : Rule) : objective value mass q ≤ 8 := by
  linarith [objective_formula q, (q 0).1.property.2, (q 0).2.property.1, (q 1).1.property.1,
    (q 1).2.property.2, (q 2).1.property.2, (q 2).2.property.2]

/-- In the two-good example even requiring only the first two reports to receive nondecreasing
shares of A bounds the OPT2 objective by 23/3. -/
theorem chain_upper {q : Rule} (h : (q 0).1 ≤ (q 1).1) : objective value mass q ≤ 23/3 := by
  have hh : (q 0).1.val ≤ (q 1).1.val := h
  linarith [objective_formula q, (q 0).2.property.1, (q 1).2.property.2,
    (q 2).1.property.2, (q 2).2.property.2]

end
end Vohra.LatticeMenu
