module

public import Vohra.LatticeMenu.Sharp

@[expose] public section

/-! A stronger reading of the lattice remark might require strict supermodularity
for every incomparable pair in the product of types and bundles, even at a fixed
type. A second example adds a complementarity term equal to the product of the
two shares. It gives the same loss with a single buyer and deterministic bundles. -/

namespace Vohra.LatticeMenu.Complements
open IC
noncomputable section

def first : T → ℝ := ![7/3,3,8]
def worth (t : T) (x : Bundle) : ℝ :=
  first t * (x.1 : ℝ) + itemB t * (x.2 : ℝ) + (x.1 : ℝ) * (x.2 : ℝ)

def joint (z : T × Bundle) := worth z.1 z.2
def charges : T → ℝ := ![7/3,19/3,46/3]

/-- With the product bonus, each type values the empty bundle at zero and strictly values every
coordinatewise increase. -/
theorem increasing_bundles (t : T) : worth t 0 = 0 ∧ StrictMono (worth t) := by
  refine ⟨by simp [worth],?_⟩
  have ha : 0 < first t := by fin_cases t <;> norm_num [first]
  have hb : 0 < itemB t := by fin_cases t <;> norm_num [itemB]
  intro x y h
  exact add_lt_add_of_lt_of_le (weighted_strict ha hb h)
    (mul_le_mul h.le.1 h.le.2 x.2.property.1 y.1.property.1)

/-- The three complementary valuations have strict increasing differences in type and bundle on the
full square. -/
theorem differences : StrictDifferences worth := by
  intro s t hst x y hxy
  have hi : first s < first t ∧ itemB s < itemB t := by
    fin_cases s <;> fin_cases t <;> norm_num [Fin.lt_def, first, itemB] at *
  have h := weighted_strict (sub_pos.mpr hi.1) (sub_pos.mpr hi.2) hxy
  unfold worth
  linarith

/-- Each complementary bundle has nondecreasing value in the three ordered types. -/
theorem increasing_types (x : Bundle) : Monotone fun t => worth t x := by
  intro s t hst
  have h := differences.weak hst (show (0 : Bundle) ≤ x from ⟨x.1.property.1,x.2.property.1⟩)
  simpa only [(increasing_bundles s).1, (increasing_bundles t).1, sub_zero] using h

private theorem split (t : T) {x y : Bundle} (hx : ¬ x ≤ y) (hy : ¬ y ≤ x)
    (le : x.1 ≤ y.1) : worth t x + worth t y < worth t (x ⊓ y) + worth t (x ⊔ y) := by
  have lt₂ : (y.2 : ℝ) < x.2 := lt_of_not_ge fun h => hx ⟨le,h⟩
  have lt₁ : (x.1 : ℝ) < y.1 := lt_of_not_ge fun h => hy ⟨h,lt₂.le⟩
  have le₂ : y.2 ≤ x.2 := lt₂.le
  have inf : x ⊓ y = (x.1, y.2) := Prod.ext (inf_eq_left.mpr le) (inf_eq_right.mpr le₂)
  have sup : x ⊔ y = (y.1, x.2) := Prod.ext (sup_eq_right.mpr le) (sup_eq_left.mpr le₂)
  rw [inf, sup]
  simp only [worth]
  linarith [mul_pos (sub_pos.mpr lt₁) (sub_pos.mpr lt₂)]

private theorem ordered {s t : T} {x y : Bundle} (le : s ≤ t)
    (hx : ¬ (s,x) ≤ (t,y)) (hy : ¬ (t,y) ≤ (s,x)) :
    joint (s,x) + joint (t,y) < joint ((s,x) ⊓ (t,y)) + joint ((s,x) ⊔ (t,y)) := by
  change worth s x + worth t y < worth (s ⊓ t) (x ⊓ y) + worth (s ⊔ t) (x ⊔ y)
  rw [inf_eq_left.mpr le, sup_eq_right.mpr le]
  have hxy : ¬ x ≤ y := fun h => hx ⟨le,h⟩
  by_cases hyx : y ≤ x
  · have st : s < t := lt_of_le_not_ge le (fun h => hy ⟨h,hyx⟩)
    rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
    linarith [differences st (lt_of_le_not_ge hyx hxy)]
  have strict : worth s x + worth s y < worth s (x ⊓ y) + worth s (x ⊔ y) := by
    rcases le_total x.1 y.1 with h | h
    · exact split s hxy hyx h
    · rw [add_comm (worth s x), inf_comm, sup_comm]
      exact split s hyx hxy h
  linarith [differences.weak le (show y ≤ x ⊔ y from le_sup_right)]

/-- For any incomparable pair of type and bundle combinations, including two incomparable bundles at
one type, their combined value strictly rises when replaced by their meet and join. -/
theorem strict_supermodular (z w : T × Bundle) (hz : ¬ z ≤ w) (hw : ¬ w ≤ z) :
    joint z + joint w < joint (z ⊓ w) + joint (z ⊔ w) := by
  rcases le_total z.1 w.1 with h | h
  · exact ordered h hz hw
  rw [add_comm (joint z), inf_comm, sup_comm]
  exact ordered h hw hz

/-- For any fractional assignment, the complementary example raises three times the additive OPT2
objective by at most the lowest report's share of B. -/
theorem comparison (q : Rule) :
    3 * objective worth mass q ≤ 3 * objective value mass q + (q 0).2.val := by
  rw [objective_three, objective_formula]
  have h₀ := mul_le_of_le_one_left (q 0).2.property.1 (q 0).1.property.2
  have h₁ := mul_le_of_le_one_right (q 1).1.property.1 (q 1).2.property.2
  have h₂ := mul_le_of_le_one_right (q 2).1.property.1 (q 2).2.property.2
  simp only [worth, first, itemB]
  norm_num
  linarith

/-- Even adding one third of the lowest report's B share to the additive OPT2 objective leaves it at
most 8, or 23/3 for a nondecreasing assignment. -/
theorem bonus_bounds (q : Rule) {z : ℝ} (hz : 3 * z ≤ 3 * objective value mass q + (q 0).2.val) :
    z ≤ 8 ∧ (Monotone q → z ≤ 23/3) := by
  constructor
  · linarith [objective_formula q, (q 0).1.property.2, (q 0).2.property.1,
      (q 1).1.property.1, (q 1).2.property.2, (q 2).1.property.2, (q 2).2.property.2]
  · intro hm
    have hh : (q 0).1.val ≤ (q 1).1.val := (hm (show (0 : T) ≤ 1 by decide)).1
    linarith [objective_formula q, (q 0).2.property.1,
      (q 1).2.property.2, (q 2).1.property.2, (q 2).2.property.2]

/-- With the product bonus, offering A, B and both at 7/3, 19/3 and 46/3 is truthful and voluntary
at nonnegative prices and earns 8. -/
theorem crossing_menu :
    (∀ t, 0 ≤ charges t) ∧ Honest (table worth crossing) charges ∧
    IR (table worth crossing) charges ∧ revenue charges = 8 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    fin_cases t <;> norm_num [charges]
  · intro t r
    fin_cases t <;> fin_cases r <;>
      norm_num [table, worth, first, itemB, crossing, charges]
  · intro t
    fin_cases t <;> norm_num [table, worth, first, itemB, crossing, charges]
  · norm_num [revenue, mass, Fin.sum_univ_three, charges]

/-- With the product bonus, offering nothing, B and both for 0, 7 and 16 is truthful and voluntary
and attains its OPT2 objective of 23/3. -/
theorem nested_menu :
    Honest (table worth nested) nestedPrices ∧ IR (table worth nested) nestedPrices ∧
    revenue nestedPrices = 23/3 ∧ objective worth mass nested = 23/3 := by
  refine ⟨?_,?_,LatticeMenu.nested_menu.2.2.2.2.2,?_⟩
  · intro t r
    fin_cases t <;> fin_cases r <;>
      norm_num [table, worth, first, itemB, nested, nestedPrices]
  · intro t
    fin_cases t <;> norm_num [table, worth, first, itemB, nested, nestedPrices]
  · have h := objective_three worth nested
    norm_num [worth, first, itemB, nested] at h
    change 3 * objective worth mass nested = 23 at h
    linarith

/-- For one buyer with the three equally likely strictly supermodular valuations, truthful voluntary
revenue peaks at 8 and OPT2 peaks at 23/3 over deterministic bundles in the full square. -/
theorem sharp_loss :
    IsGreatest {z | ∃ q p, Honest (table worth q) p ∧ IR (table worth q) p ∧ revenue p = z} 8 ∧
    IsGreatest {z | ∃ q, Monotone q ∧ objective worth mass q = z} (23/3) := by
  obtain ⟨_,hp,hr,he⟩ := crossing_menu
  refine ⟨⟨⟨crossing,charges,hp,hr,he⟩,?_⟩,
    ⟨⟨nested,LatticeMenu.nested_menu.2.1,nested_menu.2.2.2⟩,?_⟩⟩
  · rintro _ ⟨q,p,ht,hi,rfl⟩
    exact (revenue_le_objective positive ht hi).trans (bonus_bounds q (comparison q)).1
  · rintro _ ⟨q,hm,rfl⟩
    exact (bonus_bounds q (comparison q)).2 hm

end
end Vohra.LatticeMenu.Complements
