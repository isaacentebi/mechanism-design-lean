module

public import Vohra.IC.Subgradient
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-! Section 4.4. The integral is an interval integral of the allocation paired
with the actual velocity. Absolute continuity is needed only along the path.
No derivative or measurability assumption on the allocation enters the proof. -/

namespace Vohra.Contour
open IC IC.Geometry Set Filter MeasureTheory
open scoped NNReal Topology
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
  {g : (K → ℝ) → K → ℝ} {u p : (K → ℝ) → ℝ} {x : ℝ → K → ℝ} {a b : ℝ}

def density (g : (K → ℝ) → K → ℝ) (x : ℝ → K → ℝ) (r : ℝ) : ℝ :=
  deriv x r ⬝ᵥ g (x r)

def lineIntegral (g : (K → ℝ) → K → ℝ) (x : ℝ → K → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, density g x r

def BoundedOnCompacts (S : Set (K → ℝ)) (g : (K → ℝ) → K → ℝ) : Prop :=
  ∀ C ⊆ S, IsCompact C → ∃ M : ℝ, ∀ s ∈ C, ∀ k, |g s k| ≤ M

omit [Fintype K] in
/-- A common absolute bound on every allocation coordinate over a type set also bounds every
coordinate on each compact subset. -/
theorem boundedOnCompacts_of_bound {M : ℝ} (hb : ∀ s ∈ S, ∀ k, |g s k| ≤ M) :
    BoundedOnCompacts S g :=
  fun _ sub _ => ⟨M, fun s hs => hb s (sub hs)⟩

/-- On any set of finite-dimensional types, bounded assigned subgradients
make the supported utility Lipschitz on that set. -/
theorem utility_lipschitz (h : Subgradients S g u) {M : ℝ}
    (hb : ∀ s ∈ S, ∀ k, |g s k| ≤ M) :
    LipschitzOnWith ((Fintype.card K : ℝ≥0) * ‖M‖₊) u S := by
  have one (s t : K → ℝ) (hs : s ∈ S) (ht : t ∈ S) :
      u s - u t ≤ ↑((Fintype.card K : ℝ≥0) * ‖M‖₊) * dist s t := by
    calc
      _ ≤ ∑ k, |s k - t k| * |M| :=
        h.bound (fun z hz k => (hb z hz k).trans (le_abs_self M)) hs ht
      _ ≤ ∑ _ : K, dist s t * |M| := by
        apply Finset.sum_le_sum
        intro k _
        rw [← Real.dist_eq]
        exact mul_le_mul_of_nonneg_right (dist_le_pi_dist s t k) (abs_nonneg _)
      _ = _ := by simp; ring
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [dist_comm t s ▸ one t s ht hs], one s t hs ht⟩

/-- If a path in a finite-dimensional real coordinate space has velocity v at a given time,
its dot product with any fixed vector has derivative equal to the dot product of v with that
vector at that time. -/
theorem hasDerivAt_dot_const {r : ℝ} {v : K → ℝ} (hx : HasDerivAt x v r) (z : K → ℝ) :
    HasDerivAt (fun t => x t ⬝ᵥ z) (v ⬝ᵥ z) r := by
  unfold dotProduct
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.mp hx k).mul_const (z k)

/-- At a point where both the path and its utility are differentiable,
each locally supporting vector gives the same derivative along the path. -/
theorem derivative_of_support {r : ℝ} {z : K → ℝ}
    (hx : DifferentiableAt ℝ x r) (hu : DifferentiableAt ℝ (u ∘ x) r)
    (support : ∀ᶠ t in 𝓝 r, u (x r) + (x t - x r) ⬝ᵥ z ≤ u (x t)) :
    deriv (u ∘ x) r = deriv x r ⬝ᵥ z := by
  have localMin : IsLocalMin (fun t => (u ∘ x) t - x t ⬝ᵥ z) r := by
    filter_upwards [support] with t ht
    rw [sub_dotProduct] at ht
    simp only [Function.comp_apply]
    linarith
  exact sub_eq_zero.mp (localMin.hasDerivAt_eq_zero
    (hu.hasDerivAt.sub (hasDerivAt_dot_const hx.hasDerivAt z)))

/-- If both the path and supported utility along it are absolutely continuous,
then velocity dotted with the assigned subgradient equals the utility derivative almost everywhere. -/
theorem derivative_ae (h : Subgradients S g u) (hs : MapsTo x (uIcc a b) S)
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hu : AbsolutelyContinuousOnInterval (u ∘ x) a b) :
    deriv (u ∘ x) =ᵐ[volume.restrict (uIoc a b)] density g x := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hu.ae_differentiableAt,
      hx.boundedVariationOn.ae_differentiableAt_of_mem_uIcc, volume.ae_ne (max a b)]
    with r hur hxr hne hr
  have hr' : r ∈ uIcc a b := uIoc_subset_uIcc hr
  apply derivative_of_support (hxr hr') (hur hr')
  filter_upwards [Icc_mem_nhds hr.1 (lt_of_le_of_ne hr.2 hne)] with t ht
  exact h _ (hs hr') _ (hs ht)

/-- If an allocation supplies a subgradient of utility at every type in a finite-dimensional
set, utility is absolutely continuous along any absolutely continuous path on a closed
interval in that set where all allocation coordinates share an absolute bound. -/
theorem utility_ac (h : Subgradients S g u) (hs : MapsTo x (uIcc a b) S)
    (hx : AbsolutelyContinuousOnInterval x a b) {M : ℝ}
    (hb : ∀ r ∈ uIcc a b, ∀ k, |g (x r) k| ≤ M) :
    AbsolutelyContinuousOnInterval (u ∘ x) a b := by
  have hc : Subgradients (x '' uIcc a b) g u :=
    fun s hs' t ht => h s (hs.image_subset hs') t (hs.image_subset ht)
  have bd : ∀ s ∈ x '' uIcc a b, ∀ k, |g s k| ≤ M := by
    rintro _ ⟨r, hr, rfl⟩
    exact hb r hr
  exact (utility_lipschitz hc bd).comp_absolutelyContinuousOnInterval
    (mapsTo_image x (uIcc a b)) hx

/-- For an absolutely continuous path of reports with an assigned
subgradient at each report, absolute continuity of utility along the path
suffices for the integral formula even without an allocation bound. -/
theorem formula_of_ac (h : Subgradients S g u) (hs : MapsTo x (uIcc a b) S)
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hu : AbsolutelyContinuousOnInterval (u ∘ x) a b) :
    IntervalIntegrable (density g x) volume a b ∧
    (∫ r in a..b, density g x r) = u (x b) - u (x a) := by
  have e := derivative_ae h hs hx hu
  exact ⟨hu.intervalIntegrable_deriv.congr_ae e,
    (intervalIntegral.integral_congr_ae_restrict e.symm).trans hu.integral_deriv_eq_sub⟩

/-- For truthful quasilinear dot-product prices and an absolutely continuous
path of reports, bounded allocations along the path give an integrable
velocity pairing whose integral equals the change in truthful utility. -/
theorem envelope (hp : Obeys S dot g p) (hs : MapsTo x (uIcc a b) S)
    (hx : AbsolutelyContinuousOnInterval x a b) {M : ℝ}
    (hb : ∀ r ∈ uIcc a b, ∀ k, |g (x r) k| ≤ M) :
    IntervalIntegrable (density g x) volume a b ∧
    (∫ r in a..b, density g x r) = rent dot g p (x b) - rent dot g p (x a) := by
  have h := subgradients_iff.mpr (supports_iff.mp hp)
  exact formula_of_ac h hs hx (utility_ac h hs hx hb)

end
end Vohra.Contour
