module

public import Vohra.PriceDiscovery.Ties

@[expose] public section

/-! The timing of the sign condition matters. On page 108 a buyer
pays the final quote. We can make even unused final quotes nonnegative
by raising each negative initial quote continuously to zero. -/

namespace Vohra.PriceDiscovery
open Efficiency.TwoGoods Efficiency.Packages Finset
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]

def initial (v : Profile I) := ties (fun _ => 0) v finish

def liftToZero : Auction I := fun v t i x =>
  initial v i x + t.val * max 0 (-initial v i x)

theorem at_start (v : Profile I) : liftToZero v start = initial v := by
  funext i x
  simp [liftToZero,start]

theorem at_finish (v : Profile I) (i : I) (x : Bundle) :
    liftToZero v finish i x = max 0 (initial v i x) := by
  simp only [liftToZero,finish,one_mul]
  rcases le_total (initial v i x) 0 with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]
  rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]

/-- Raising each negative initial quote linearly to zero yields a nondecreasing path satisfying
Equation 5.6 on all real profiles. -/
theorem lift_path : PathOn Set.univ (liftToZero (I := I)) := by
  constructor
  · intro v _ i x t s h
    exact add_le_add_right (mul_le_mul_of_nonneg_right (show t.val ≤ s.val from h)
      (le_max_left 0 _)) _
  intro v _ v' _ h
  have hh : sameReports (ties (fun _ => 0)) v v' := by
    intro t i x
    have e := h start i x
    rw [at_start] at e
    exact e
  have he : initial v' = initial v := congrFun
    ((path_on Set.univ monotone_const).observed v (Set.mem_univ _) v' (Set.mem_univ _) hh) finish
  funext t i x
  rw [liftToZero,liftToZero,he]

/-- Every efficient sale still maximizes each buyer's net payoff after negative final quotes
are raised to zero, since an assigned bundle's VCG charge is always nonnegative. -/
theorem lift_implements (v : Profile I) {r : Allocation I} (h : EfficientAt v r) :
    PostedVCG liftToZero v r := by
  refine ⟨h,fun i => ?_⟩
  have e : initial v i (bundle r i) = charge v r i := by
    rw [initial,ties,add_zero,efficient_charge h]
  have hc : 0 ≤ charge v r i := sub_nonneg.mpr (assignment_le bundle v _ r)
  have he : liftToZero v finish i (bundle r i) = charge v r i := by
    rw [at_finish,e,max_eq_right hc]
  refine ⟨fun y => ?_,he⟩
  have hh : v i y - initial v i y ≤ v i (bundle r i) - initial v i (bundle r i) :=
    all_demanded (fun _ => 0) v finish i (bundle r i) y
  rw [he,at_finish]
  linarith [le_max_right 0 (initial v i y)]

/-- For two goods and finitely many buyers maximizing real private value minus price, continuous
nondecreasing personalized prices can start negative, satisfy the rule that matching full
demands along one path force identical paths and implement VCG by maximizing opening receipts,
with nonnegative final prices and the empty bundle finally free whenever values are nonnegative
and zero for nothing. -/
theorem terminal_nonnegative :
    ∃ P : Auction I, PathOn Set.univ P ∧
      (∀ v i x, Continuous (fun t => P v t i x) ∧ 0 ≤ P v finish i x) ∧
      (∀ v, (∀ i x, 0 ≤ v i x) → (∀ i, v i noneB = 0) → ∀ i, P v finish i noneB = 0) ∧
      ∀ v, PostedVCG P v (sellerChoice (P v start)) := by
  refine ⟨liftToZero,lift_path,?_,?_,?_⟩
  · intro v i x
    refine ⟨continuous_const.add (continuous_subtypeVal.mul continuous_const),?_⟩
    rw [at_finish]
    exact le_max_left _ _
  · intro v hv h0 i
    rw [at_finish,initial,empty_price h0 rfl]
    exact max_eq_left (neg_nonpos.mpr (marginal_nonneg bundle hv i))
  · intro v
    rw [at_start]
    exact lift_implements v (efficient_of_posted
      (sellerChoice_efficient (ties (fun _ => 0) v finish)))

end
end Vohra.PriceDiscovery
