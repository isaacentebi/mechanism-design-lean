module

public import Vohra.IC.Subgradient
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Section 6.5. We use the dot product, avoiding division by a vector.
The derivative along a path pairs the allocation with the path velocity. -/

namespace Vohra.Wilson
open IC.Geometry Set Filter Topology MeasureTheory
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
  {g : (K → ℝ) → (K → ℝ)} {u p : (K → ℝ) → ℝ}

/-- The linear functional represented by an allocation vector. -/
def differential (z : K → ℝ) : (K → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t => t ⬝ᵥ z
    map_add' := fun x y => add_dotProduct x y z
    map_smul' := fun c x => smul_dotProduct c x z }

@[simp] theorem differential_apply (z t : K → ℝ) : differential z t = t ⬝ᵥ z := rfl

/-- For finite-dimensional private types with payoff equal to the dot product of type and bundle
minus price, honesty against every report holds exactly when each utility change is at least the
dot product of the type change with the starting bundle and at most its dot product with the
ending bundle (6.31–6.34). -/
theorem directional_bounds :
    Obeys S dot g p ↔ ∀ s ∈ S, ∀ t ∈ S,
      (t - s) ⬝ᵥ g s ≤ rent dot g p t - rent dot g p s ∧
      rent dot g p t - rent dot g p s ≤ (t - s) ⬝ᵥ g t := by
  rw [supports_iff, ← subgradients_iff]
  constructor
  · intro h s hs t ht
    have hu := h t ht s hs
    rw [← neg_sub t s, neg_dotProduct] at hu
    constructor <;> linarith [h s hs t ht]
  · intro h s hs t ht
    linarith [(h s hs t ht).1]

/-- On any finite-dimensional type set, if every assigned bundle supports utility from below at
its type and the allocation is continuous at a given type within the set, taking the dot product
with that type’s bundle gives a derivative of utility there within the set. -/
theorem derivative_of_continuous (h : Subgradients S g u) {s : K → ℝ} (hs : s ∈ S)
    (hc : ContinuousWithinAt g S s) : HasFDerivWithinAt u (differential (g s)) S s := by
  rw [hasFDerivWithinAt_iff_tendsto]
  have htend : Tendsto (fun t => ∑ k, |g t k - g s k|) (𝓝[S] s) (𝓝 0) := by
    have H : Continuous (fun z : K → ℝ => ∑ k, |z k - g s k|) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).abs
    simpa only [Function.comp_def, sub_self, abs_zero, Finset.sum_const_zero] using
      (H.tendsto (g s)).comp hc
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ htend
  filter_upwards [self_mem_nhdsWithin] with t ht
  by_cases he : t = s
  · simp [he]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rw [inv_mul_le_iff₀ hn, Real.norm_eq_abs, differential_apply,
    abs_of_nonneg (by linarith [h s hs t ht])]
  have hu := h t ht s hs
  rw [← neg_sub t s, neg_dotProduct] at hu
  calc
    _ ≤ (t - s) ⬝ᵥ (g t - g s) := by rw [dotProduct_sub]; linarith
    _ ≤ _ := by
      rw [dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply (le_abs_self _).trans
      rw [abs_mul]
      have hn := norm_le_pi_norm (t - s) i
      rw [Real.norm_eq_abs] at hn
      exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

/-- For finite-dimensional private types with payoff equal to the dot product of type and bundle
minus price, if honesty is optimal against every report and the allocation is continuous
throughout the domain, integrating the dot product of bundle and velocity along any continuously
differentiable path in the domain gives the utility change and, given starting utility, the final
price (6.35–6.36). -/
theorem path_envelope (h : Obeys S dot g p) (hc : ContinuousOn g S)
    {l dl : ℝ → K → ℝ} {a b : ℝ} (hab : a ≤ b) (hl : MapsTo l (Icc a b) S)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt l (dl x) (Icc a b) x)
    (hdc : ContinuousOn dl (Icc a b)) :
    rent dot g p (l b) = rent dot g p (l a) + ∫ x in a..b, dl x ⬝ᵥ g (l x) ∧
    p (l b) = l b ⬝ᵥ g (l b) - (∫ x in a..b, dl x ⬝ᵥ g (l x)) - rent dot g p (l a) := by
  have hs := subgradients_iff.mpr (supports_iff.mp h)
  have he (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (rent dot g p ∘ l) (dl x ⬝ᵥ g (l x)) (Icc a b) x :=
    (derivative_of_continuous hs (hl hx) (hc _ (hl hx))).comp_hasDerivWithinAt x (hd x hx) hl
  have hc' : ContinuousOn l (Icc a b) := fun x hx => (hd x hx).continuousWithinAt
  have hcont : ContinuousOn (fun x => dl x ⬝ᵥ g (l x)) (Set.uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hdc).mul
        ((continuous_apply i).comp_continuousOn (hc.comp hc' hl))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (show ContinuousOn (rent dot g p ∘ l) (Icc a b) from fun x hx =>
      (he x hx).continuousWithinAt)
    (fun x hx => (he x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    hcont.intervalIntegrable
  simp only [Function.comp_apply] at hi
  constructor
  · linarith
  · unfold rent dot at *
    linarith

end
end Vohra.Wilson
