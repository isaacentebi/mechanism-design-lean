module

public import Vohra.IC.Connected
public import Vohra.Examples
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Example 9, p. 65. At exactly one half the value of a has already
dropped to zero, so the efficient choice is b. -/

namespace Vohra.Examples.Jump
open IC Set
noncomputable section

abbrev Bid := ↥(Icc (0 : ℝ) 1)

def low : Bid := ⟨0, by norm_num⟩
def half : Bid := ⟨1/2, by norm_num⟩

def value (t : Bid) : Outcome → ℝ
  | .a => if t.val < 1/2 then 1 else 0
  | .b => 1/2

def allocation (t : Bid) : Outcome := if t.val < 1/2 then .a else .b

def region (t : Bid) : Fin 2 := if t.val < 1/2 then 0 else 1

/-- Every pair of true and reported types has the value recorded for its two regions in Example 9. -/
theorem agrees (t r : Bid) :
    table value allocation t r = (ex9 (region t) (region r) : ℝ) := by
  simp only [table, allocation, region]
  split_ifs <;> norm_num [ex9, table, ex9Value, ex9Alloc, value, *]

/-- The rule with a cutoff at one half gives each outcome to some report in the unit interval. -/
theorem onto : Function.Surjective allocation := by
  rintro (_ | _)
  · exact ⟨low, by norm_num [allocation, low]⟩
  · exact ⟨half, by norm_num [allocation, half]⟩

/-- At each type in the unit interval the cutoff selects a highest-valued outcome. -/
theorem efficient (t : Bid) (o : Outcome) : value t o ≤ value t (allocation t) := by
  cases o <;> by_cases h : t.val < 1/2 <;> norm_num [allocation, value, h]

/-- On the connected unit interval with both outcomes offered efficiently,
the value of b is constant and the value of a is discontinuous at one half. -/
theorem discontinuity :
    ConnectedSpace Bid ∧ Finite Outcome ∧ Function.Surjective allocation ∧
    (∀ t o, value t o ≤ value t (allocation t)) ∧ Continuous (fun t => value t .b) ∧
    ¬ContinuousAt (fun t => value t .a) half := by
  have fin : Finite Outcome := Finite.of_surjective ex9Alloc (by
    rintro (_ | _)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩)
  refine ⟨Subtype.connectedSpace ⟨nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩,
    fin, onto, efficient, continuous_const, ?_⟩
  intro h
  obtain ⟨δ, pos, near⟩ := Metric.continuousAt_iff.mp h (1/2) (by norm_num)
  obtain ⟨d, hd, small⟩ := exists_between (lt_min pos (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨lt, bound⟩ := lt_min_iff.mp small
  let t : Bid := ⟨1/2 - d, by constructor <;> linarith⟩
  have close : dist t half < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |1/2 - d - 1/2| < δ
    rw [abs_lt]
    constructor <;> linarith
  have left : t.val < 1/2 := by change 1/2 - d < (1/2 : ℝ); linarith
  have k := near close
  norm_num [Real.dist_eq, value, left, half] at k

/-- For private types in [0,1] assigned the better outcome, with a worth 1 below 1/2 and zero
otherwise and b worth 1/2, honesty maximizes value minus outcome price exactly when the two prices
differ by at most 1/2 (Example 9). -/
theorem price_iff (p : Outcome → ℝ) :
    Honest (table value allocation) (p ∘ allocation) ↔ |p .a - p .b| ≤ 1/2 := by
  rw [abs_le]
  constructor
  · intro h
    have l := h low half
    have r := h half low
    norm_num [table, value, allocation, low, half] at l r
    constructor <;> linarith
  · rintro ⟨l, r⟩ t s
    simp only [table, Function.comp_apply, allocation]
    split_ifs <;> simp only [value] <;> (try split_ifs) <;> linarith

/-- For private types in [0,1], with a worth 1 below 1/2 and zero otherwise, b worth 1/2 and the
higher value assigned, honesty maximizes value minus charge exactly when each outcome has one
price and the two prices differ by at most 1/2 (Example 9). -/
theorem charges_iff (q : Bid → ℝ) :
    Honest (table value allocation) q ↔
      ∃ p : Outcome → ℝ, q = p ∘ allocation ∧ |p .a - p .b| ≤ 1/2 := by
  constructor
  · intro h
    obtain ⟨p, rfl, _⟩ := menu_of_honest onto h
    exact ⟨p, rfl, (price_iff p).mp h⟩
  · rintro ⟨p, rfl, gap⟩
    exact (price_iff p).mpr gap

def premium : Outcome → ℝ
  | .a => 1/2
  | .b => 0

/-- For private types in [0,1], with a worth 1 below 1/2 and zero otherwise and b worth 1/2,
assigning the better outcome makes honesty maximize value minus charge both for free and with a
charge of 1/2 for a alone, so truthful price differences are not unique (Example 9). -/
theorem example9 :
    Honest (table value allocation) (fun _ => 0) ∧
    Honest (table value allocation) (premium ∘ allocation) ∧
    (¬∃ c : ℝ, ∀ t, 0 = premium (allocation t) + c) ∧
    ¬RevenueEquivalent (table value allocation) := by
  have free := (price_iff (fun _ => 0)).mpr (by norm_num)
  have paid := (price_iff premium).mpr (by norm_num [premium])
  suffices ne : ¬∃ c : ℝ, ∀ t, 0 = premium (allocation t) + c from
    ⟨free, paid, ne, fun h => ne (h _ _ free paid)⟩
  rintro ⟨c, eq⟩
  have a := eq low
  have b := eq half
  norm_num [premium, allocation, low, half] at a b
  linarith

end
end Vohra.Examples.Jump
