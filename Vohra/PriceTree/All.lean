module

public import Vohra.PriceTree.Interim
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Page 111. A single buyer receives as many units as reported, with zero the dummy.
The three genuine types have strictly increasing values and weakly increasing differences. -/

namespace Vohra.PriceTree
open Network Quiver IC
attribute [local instance] Network.complete
noncomputable section

abbrev TypeId := Fin 4

def values : Table TypeId ℕ :=
  ![![0,0,0,0], ![0,2,3,4], ![0,5,7,9], ![0,8,10,14]]

def gross (t i : TypeId) : ℝ := values t i
def prices : TypeId → ℝ := ![0,2,4,8]

/-- Giving a single buyer the reported number of units in this four-type table gives
a zero dummy row and column, nine distinct positive remaining entries, strictly rising
values in each argument when the other is positive and weakly increasing differences. -/
theorem table_properties :
    (∀ i, gross 0 i = 0 ∧ gross i 0 = 0) ∧
    (∀ i j, i ≠ 0 → j ≠ 0 → 0 < gross i j) ∧
    (∀ i j k l, i ≠ 0 → j ≠ 0 → gross i j = gross k l → i = k ∧ j = l) ∧
    (∀ i, i ≠ 0 → StrictMono (gross i) ∧ StrictMono (fun j => gross j i)) ∧
    (∀ i j k l, i ≤ j → k ≤ l → gross i l - gross i k ≤ gross j l - gross j k) := by
  have zero : ∀ i, values 0 i = 0 ∧ values i 0 = 0 := by decide
  have pos : ∀ i j, i ≠ 0 → j ≠ 0 → 0 < values i j := by decide
  have uniq : ∀ i j k l, i ≠ 0 → j ≠ 0 → values i j = values k l → i = k ∧ j = l := by
    decide
  have mono : ∀ i j k, i ≠ 0 → j < k → values i j < values i k ∧ values j i < values k i := by
    decide
  have dif : ∀ i j k l, i ≤ j → k ≤ l → values i l + values j k ≤ values j l + values i k := by
    decide
  unfold gross
  refine ⟨fun i => ?_, fun i j hi hj => ?_, fun i j k l hi hj h => ?_, fun i hi => ?_,
    fun i j k l hij hkl => ?_⟩
  · exact_mod_cast zero i
  · exact_mod_cast pos i j hi hj
  · exact uniq i j k l hi hj (Nat.cast_injective h)
  · exact ⟨fun {j k} h => Nat.cast_lt.mpr (mono i j k hi h).1,
      fun {j k} h => Nat.cast_lt.mpr (mono i j k hi h).2⟩
  · have le : (values i l : ℝ) + values j k ≤ (values j l : ℝ) + values i k := by
      exact_mod_cast dif i j k l hij hkl
    linarith

/-- For the four-type buyer maximizing value minus charge with a zero outside option,
charges of zero, two, four and eight make truth and participation optimal for every type,
so the incentive network has no negative cycle. -/
theorem truthful : Honest gross prices ∧ IR gross prices ∧ NoNegative (arc gross) := by
  have hp : Honest gross prices := by
    intro t i
    fin_cases t <;> fin_cases i <;> norm_num [gross, values, prices]
  refine ⟨hp, ?_, (honest_iff.mp hp).noNegative⟩
  intro t
  fin_cases t <;> norm_num [gross, values, prices]

def one : Route (0 : TypeId) 1 := .cons .nil ()
def two : Route (0 : TypeId) 2 := one.cons ()
def short : Route (0 : TypeId) 3 := one.cons ()
def long : Route (0 : TypeId) 3 := two.cons ()

/-- For the four-type table the source distances are exactly zero, two, four and eight,
and the simple paths from zero through one to three with and without a stop at two
both attain the distance eight. -/
theorem tied_paths :
    charge gross 0 = prices ∧
    short.vertices = [0,1,3] ∧ long.vertices = [0,1,2,3] ∧
    short.vertices.Nodup ∧ long.vertices.Nodup ∧
    cost (arc gross) short = dist (arc gross) 0 3 ∧
    cost (arc gross) long = dist (arc gross) 0 3 ∧ dist (arc gross) 0 3 = 8 := by
  have actual : charge gross 0 = prices := by
    funext i
    have h := truthful.2.2
    apply le_antisymm
    · change dist (arc gross) 0 i ≤ prices i
      have via (p : Route (0 : TypeId) i) := dist_le (h.bdd (.cons .nil ())) p
      fin_cases i
      · simpa [prices] using via .nil
      · simpa [prices, one, arc, gross, values] using via one
      · have tmp := via two
        norm_num [prices, two, one, arc, gross, values] at tmp ⊢
        exact tmp
      · have tmp := via short
        norm_num [prices, short, one, arc, gross, values] at tmp ⊢
        exact tmp
    · simpa [prices, charge] using
        (potential_bounds (connected_complete TypeId) h 0).2.2 prices (honest_iff.mp truthful.1) i |>.2
  have hd : dist (arc gross) 0 3 = 8 := congrFun actual 3
  refine ⟨actual, rfl, rfl, by decide, by decide, ?_, ?_, hd⟩ <;>
    rw [hd] <;> norm_num [short, long, one, two, arc, gross, values]

/-- In this truthful four-type table with a zero dummy, the union of all simple shortest
paths gives type three both one and two as immediate predecessors, so it cannot be a rooted tree. -/
theorem union_not_tree :
    OnShortest (arc gross) 0 1 3 ∧ OnShortest (arc gross) 0 2 3 ∧
    (∃ i j, i ≠ j ∧ OnShortest (arc gross) 0 i 3 ∧ OnShortest (arc gross) 0 j 3) ∧
    ¬ ∃ L, Tree (arc gross) 0 (OnShortest (arc gross) 0) L := by
  obtain ⟨_, _, _, hs, hl, cs, cl, _⟩ := tied_paths
  have h1 : OnShortest (arc gross) 0 1 3 := ⟨3, one, .nil, hs, cs⟩
  have h2 : OnShortest (arc gross) 0 2 3 := ⟨3, two, .nil, hl, cl⟩
  have ne : (1 : TypeId) ≠ 2 := by decide
  refine ⟨h1, h2, ⟨1, 2, ne, h1, h2⟩, ?_⟩
  rintro ⟨_, tree⟩
  exact ne ((tree.parent 3 (by decide)).unique h1 h2)

/-- In the four-type example every shortest-path tree rooted at the dummy omits at least
one of type three’s binding comparisons against reports one and two at the highest charges. -/
theorem omitted_binding {E : TypeId → TypeId → Prop} {L : TypeId → ℕ}
    (tree : Tree (arc gross) 0 E L) :
    ∃ i, (i = 1 ∨ i = 2) ∧ ¬ E i 3 ∧ gross 3 i - prices i = gross 3 3 - prices 3 := by
  have bind (i : TypeId) (ha : OnShortest (arc gross) 0 i 3) :
      gross 3 i - prices i = gross 3 3 - prices 3 := by
    rw [← tied_paths.1]
    exact (tight_iff_binding _ _ _ _).mp (ha.tight truthful.2.2)
  by_cases h : E 1 3
  · refine ⟨2, Or.inr rfl, ?_, bind 2 union_not_tree.2.1⟩
    exact fun h' => (by decide : (1 : TypeId) ≠ 2) ((tree.parent 3 (by decide)).unique h h')
  · exact ⟨1, Or.inl rfl, h, bind 1 union_not_tree.1⟩

end
end Vohra.PriceTree
