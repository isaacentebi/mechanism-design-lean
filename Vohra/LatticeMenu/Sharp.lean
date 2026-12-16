module

public import Vohra.LatticeMenu.Example

@[expose] public section

/-! A is worth 3, 4 or 9 and B is worth 2, 7 or 13.
Both optima can be achieved with whole goods and nonnegative prices. -/

namespace Vohra.LatticeMenu
open IC Optimal
noncomputable section

def crossing : Rule := ![(1,0),(0,1),(1,1)]
def prices : T → ℝ := ![3,6,15]

def nested : Rule := ![(0,0),(0,1),(1,1)]
def nestedPrices : T → ℝ := ![0,7,16]

/-- For the three equally likely additive types, offering A, B and both for 3, 6 and 15 is truthful
and voluntary at nonnegative prices and earns 8 using only whole goods. -/
theorem crossing_menu :
    Whole crossing ∧ (∀ t, 0 ≤ prices t) ∧ Honest (table value crossing) prices ∧
    IR (table value crossing) prices ∧ revenue prices = 8 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t
    fin_cases t <;> simp [crossing]
  · intro t
    fin_cases t <;> norm_num [prices]
  · intro t r
    fin_cases t <;> fin_cases r <;>
      norm_num [table, value, itemA, itemB, crossing, prices]
  · intro t
    fin_cases t <;> norm_num [table, value, itemA, itemB, crossing, prices]
  · norm_num [revenue, mass, Fin.sum_univ_three, prices]

/-- The two-good example has strict increasing differences and strictly increasing bundle values but
a truthful, voluntary assignment whose first two bundles are incomparable. -/
theorem crossing_failure :
    StrictDifferences value ∧ (∀ t, StrictMono (value t)) ∧
    Honest (table value crossing) prices ∧ IR (table value crossing) prices ∧
    ¬ crossing 0 ≤ crossing 1 ∧ ¬ crossing 1 ≤ crossing 0 ∧ ¬ Monotone crossing := by
  have hn : ¬ crossing 0 ≤ crossing 1 := fun h => (show ¬ (1 : ℝ) ≤ 0 by norm_num) h.1
  have hr : ¬ crossing 1 ≤ crossing 0 := fun h => (show ¬ (1 : ℝ) ≤ 0 by norm_num) h.2
  exact ⟨differences,increasing_bundles,crossing_menu.2.2.1,crossing_menu.2.2.2.1,
    hn,hr,fun hm => hn (hm (show (0 : T) ≤ 1 by decide))⟩

/-- For the three equally likely additive types, offering nothing, B and both goods for 0, 7 and 16
is nondecreasing, truthful and voluntary at nonnegative prices and earns 23/3 using only whole
goods. -/
theorem nested_menu :
    Whole nested ∧ Monotone nested ∧ (∀ t, 0 ≤ nestedPrices t) ∧
    Honest (table value nested) nestedPrices ∧ IR (table value nested) nestedPrices ∧
    revenue nestedPrices = 23/3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t
    fin_cases t <;> simp [nested]
  · intro s t hst
    fin_cases s <;> fin_cases t <;> norm_num [Fin.le_def] at hst <;>
      simp [nested, Prod.le_def]
  · intro t
    fin_cases t <;> norm_num [nestedPrices]
  · intro t r
    fin_cases t <;> fin_cases r <;>
      norm_num [table, value, itemA, itemB, nested, nestedPrices]
  · intro t
    fin_cases t <;> norm_num [table, value, itemA, itemB, nested, nestedPrices]
  · norm_num [revenue, mass, Fin.sum_univ_three, nestedPrices]

/-- Revenue earned by truthful, voluntary menus whose allocation belongs to the specified class. -/
def revenues (allowed : Rule → Prop) : Set ℝ :=
  {z | ∃ q p, allowed q ∧ Honest (table value q) p ∧ IR (table value q) p ∧ revenue p = z}

/-- Values of the printed OPT2 program for the specified class of allocations. -/
def program (allowed : Rule → Prop) : Set ℝ :=
  {z | ∃ q, allowed q ∧ Monotone q ∧ objective value mass q = z}

/-- With equally likely additive values (3,2), (4,7) and (9,13), any class of fractional assignments
allowing A, B and both in that order has maximum truthful, voluntary revenue 8. -/
theorem optimum {allowed : Rule → Prop} (hc : allowed crossing) :
    IsGreatest (revenues allowed) 8 := by
  obtain ⟨_,_,hp,hr,he⟩ := crossing_menu
  refine ⟨⟨crossing,prices,hc,hp,hr,he⟩,?_⟩
  rintro _ ⟨q,p,_,h,r,rfl⟩
  exact (revenue_le_objective positive h r).trans (upper q)

/-- For the three equally likely additive types, allowing the assignment of nothing, B and both
goods in that order makes 23/3 the maximum of OPT2 and of truthful voluntary revenue with
nondecreasing bundles. -/
theorem nested_optimum {allowed : Rule → Prop} (hn : allowed nested) :
    IsGreatest (program allowed) (23/3) ∧
    IsGreatest (revenues (fun q => allowed q ∧ Monotone q)) (23/3) := by
  obtain ⟨_,hm,_,hp,hr,he⟩ := nested_menu
  have bound (q : Rule) (mono : Monotone q) : objective value mass q ≤ 23/3 :=
    chain_upper (mono (show (0 : T) ≤ 1 by decide)).1
  have eq : objective value mass nested = 23/3 :=
    le_antisymm (bound _ hm) (he ▸ (show revenue nestedPrices ≤ objective value mass nested from
      revenue_le_objective positive hp hr))
  refine ⟨⟨⟨nested,hn,hm,eq⟩,?_⟩,⟨⟨nested,nestedPrices,⟨hn,hm⟩,hp,hr,he⟩,?_⟩⟩
  · rintro _ ⟨q,_,h,rfl⟩
    exact bound q h
  · rintro _ ⟨q,p,⟨_,h⟩,h₁,h₂,rfl⟩
    exact (revenue_le_objective positive h₁ h₂).trans (bound q h)

/-- For one buyer with equally likely additive values (3,2), (4,7) and (9,13), truthful voluntary
revenue peaks at 8 and OPT2 peaks at 23/3 both for whole goods and on the entire fractional square. -/
theorem sharp_loss :
    IsGreatest (revenues Whole) 8 ∧ IsGreatest (program Whole) (23/3) ∧
    IsGreatest (revenues (fun _ => True)) 8 ∧ IsGreatest (program (fun _ => True)) (23/3) ∧
    (23/3 : ℝ) < 8 :=
  ⟨optimum crossing_menu.1,(nested_optimum nested_menu.1).1,
    optimum trivial,(nested_optimum (allowed := fun _ => True) trivial).1,by norm_num⟩

end
end Vohra.LatticeMenu
