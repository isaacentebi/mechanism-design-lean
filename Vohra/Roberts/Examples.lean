module

public import Vohra.Roberts.Affine
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Vohra.Roberts
open Function Finset IC
noncomputable section

namespace Binary

open Classical in
def choose (r : Bool → Values Bool) := if ∀ i, (r i).val false ≤ (r i).val true then true else false

theorem yes (r : Bool → Values Bool) : choose r = true ↔ ∀ i, (r i).val false ≤ (r i).val true := by
  classical
  simp [choose]

theorem truthful : DSIC (full Bool Bool) choose (fun _ _ => 0) := by
  intro i r t s
  simp only [slice, table, full, sub_zero]
  by_cases a : choose (update r i t) = true
  · have k := (yes _).mp a i
    rw [update_self] at k
    rw [a]
    cases choose (update r i s)
    · exact k
    · exact le_rfl
  · rw [Bool.eq_false_iff.mpr a]
    by_cases b : choose (update r i s) = true
    · rw [b]
      by_contra! better
      apply a
      apply (yes _).mpr
      intro j
      by_cases ji : j = i
      · subst j
        simpa using better.le
      simpa [ji] using (yes _).mp b j
    rw [Bool.eq_false_iff.mpr b]

def zero (_ : Bool) : Values Bool := ⟨fun _ => 0, fun _ => le_rfl⟩

def profile (j i : Bool) : Values Bool :=
  ⟨fun a => if i = j then (if a then 0 else 1) else (if a then 2 else 0),
    by intro a; cases a <;> split <;> norm_num⟩

theorem unanimous : choose zero = true := (yes _).mpr fun _ => le_rfl

theorem veto (j : Bool) : choose (profile j) = false := by
  rw [Bool.eq_false_iff]
  intro k
  have bad := (yes _).mp k j
  norm_num [profile] at bad

/-- In Example 7, with two quasilinear agents and all nonnegative private values for two outcomes,
choosing the first exactly when both weakly prefer it and charging nothing reaches both outcomes and
makes truth a dominant strategy, yet no nonnegative agent weights summing to one and fixed outcome
offsets make the rule maximize weighted value minus the offset. -/
theorem binary_counterexample :
    Surjective choose ∧ DSIC (full Bool Bool) choose (fun _ _ => 0) ∧
      ¬AffineMaximizer (full Bool Bool) choose := by
  refine ⟨?_, truthful, ?_⟩
  · rintro (_|_)
    · exact ⟨_, veto true⟩
    exact ⟨_, unanimous⟩
  · rintro ⟨w, d, _, one, best⟩
    have a := best zero false
    have b := best (profile true) true
    have c := best (profile false) true
    rw [unanimous] at a
    rw [veto] at b c
    norm_num [aggregate, Fintype.sum_bool, full, profile, zero] at a b c one
    linarith

end Binary

namespace Restricted

abbrev Bid := ↥(Set.Icc (0:ℝ) 1)

def value (i : Bool) (t : Bid) (a : Option Bool) := if a = some i then t.val else (0 : ℝ)

/-- The only possible winning tie is at two half bids. Give it to the first buyer. -/
def sale (r : Bool → Bid) : Option Bool :=
  if 1/2 ≤ (r false).val ∧ (r true).val ≤ 1/2 then some false
  else if 1/2 ≤ (r true).val ∧ (r false).val ≤ 1/2 then some true
  else none

def fee (i : Bool) (r : Bool → Bid) : ℝ := if sale r = some i then 1/2 else 0

theorem winner {i : Bool} {r : Bool → Bid} (h : sale r = some i) :
    1/2 ≤ (r i).val ∧ (r (!i)).val ≤ 1/2 := by
  unfold sale at h
  split_ifs at h with a b
  · cases h
    exact a
  · cases h
    exact b

theorem wins {i : Bool} {r : Bool → Bid} (high : 1/2 < (r i).val)
    (low : (r (!i)).val ≤ 1/2) : sale r = some i := by
  cases i
  · exact ite_eq_left ⟨high.le, low⟩
  · unfold sale
    rw [ite_eq_right (fun k => high.not_ge k.2), ite_eq_left ⟨high.le, low⟩]

theorem truthful : DSIC value sale fee := by
  intro i r t s
  simp only [slice, table, value, fee]
  by_cases a : sale (update r i t) = some i
  · have k := (winner a).1
    rw [update_self] at k
    split_ifs <;> linarith
  by_cases b : sale (update r i s) = some i
  · have k : t.val ≤ 1/2 := by
      by_contra! high
      apply a
      apply wins
      · simpa using high
      simpa [update_of_ne (show (!i) ≠ i by cases i <;> decide)] using (winner b).2
    rw [ite_eq_right a, ite_eq_right a, ite_eq_left b, ite_eq_left b]
    linarith
  simp [a, b]

def bothHigh (_ : Bool) : Bid := ⟨1, by norm_num⟩

def single (i j : Bool) : Bid :=
  ⟨if i = j then 3/4 else 0, by split <;> norm_num⟩

theorem no_sale : sale bothHigh = none := by norm_num [sale, bothHigh]

theorem sold (i : Bool) : sale (single i) = some i := by
  cases i <;> norm_num [sale, single]

/-- In Example 8, for two quasilinear buyers with private values in [0,1] for winning one good and
zero otherwise, selling to the higher bidder exactly when 1/2 lies between the bids inclusively,
giving ties at 1/2 to buyer one and charging only the winner 1/2 reaches all three outcomes and
makes truth a dominant strategy, yet no nonnegative agent weights summing to one and fixed outcome
offsets explain the choices. -/
theorem restricted_counterexample : Surjective sale ∧ DSIC value sale fee ∧
    ¬AffineMaximizer value sale := by
  refine ⟨?_, truthful, ?_⟩
  · rintro (_ | i)
    · exact ⟨_, no_sale⟩
    · exact ⟨_, sold i⟩
  · rintro ⟨w, d, _, one, best⟩
    have a (i : Bool) := best bothHigh (some i)
    have b (i : Bool) := best (single i) none
    have x := a false
    have y := a true
    have z := b false
    have t := b true
    rw [no_sale] at x y
    rw [sold] at z t
    norm_num [aggregate, Fintype.sum_bool, value, bothHigh, single] at x y z t one
    linarith

end Restricted
end
end Vohra.Roberts
