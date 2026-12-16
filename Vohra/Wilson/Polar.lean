module

public import Vohra.Wilson.Geometry
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Page 143. Transport the actual area integral on the closed quarter
disk. Only the origin is lost in these coordinates, a null set. -/

namespace Vohra.Wilson.Disk
open Real Set MeasureTheory
noncomputable section

def radius (t : ℝ × ℝ) : ℝ := √(t.1 ^ 2 + t.2 ^ 2)
def domain := {t : ℝ × ℝ | 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ t.1 ^ 2 + t.2 ^ 2 ≤ 1}
abbrev angles := Icc (0 : ℝ) (π / 2)
def box := Ioc (0 : ℝ) 1 ×ˢ angles
def coordinates (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) := x.1 * f (ray x.2 x.1)

theorem radius_mem {t : ℝ × ℝ} (ht : t ∈ domain) : radius t ∈ Icc (0 : ℝ) 1 :=
  ⟨sqrt_nonneg _, sqrt_le_one.mpr ht.2.2⟩

theorem radius_ray {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : radius (ray a r) = r := by
  simp only [radius, ray, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr]

theorem ray_mem {r a : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ha : a ∈ angles) :
    ray a r ∈ domain := by
  refine ⟨mul_nonneg hr.1 (cos_nonneg_of_mem_Icc ⟨?_,ha.2⟩),
    mul_nonneg hr.1 (sin_nonneg_of_nonneg_of_le_pi ha.1 ?_), ?_⟩
  · linarith [ha.1,pi_pos]
  · linarith [ha.2,pi_pos]
  · exact sqrt_le_one.mp (show radius (ray a r) ≤ 1 by rw [radius_ray hr.1]; exact hr.2)

private theorem subset_target : box ⊆ polarCoord.target := by
  rintro ⟨r,a⟩ ⟨hr,ha⟩
  change r ∈ Ioc (0 : ℝ) 1 at hr
  change a ∈ angles at ha
  exact ⟨hr.1, by linarith [ha.1, pi_pos], by linarith [ha.2, pi_pos]⟩

private theorem to_box {x : ℝ × ℝ} (hx : x ∈ polarCoord.target)
    (ht : polarCoord.symm x ∈ domain) : x ∈ box := by
  obtain ⟨r,a⟩ := x
  change 0 < r ∧ -π < a ∧ a < π at hx
  change ray a r ∈ domain at ht
  have hr := (radius_mem ht).2
  rw [radius_ray hx.1.le] at hr
  refine ⟨⟨hx.1,hr⟩, ?_, ?_⟩
  · change 0 ≤ a
    by_contra! h
    exact (not_lt.mpr ht.2.1) (mul_neg_of_pos_of_neg hx.1 (sin_neg_of_neg_of_neg_pi_lt h hx.2.1))
  · change a ≤ π / 2
    by_contra! h
    have hc := cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hx.2.2, pi_pos])
    exact (not_lt.mpr ht.1) (mul_neg_of_pos_of_neg hx.1 hc)

/-- Positive radii up to one and angles from zero through π/2 cover exactly the part of the quarter disk in the polar chart. -/
theorem polar_image : polarCoord.symm '' box = domain ∩ polarCoord.source := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨ray_mem (Ioc_subset_Icc_self hx.1) hx.2, polarCoord.map_target (subset_target hx)⟩
  · rintro ⟨ht,hs⟩
    refine ⟨polarCoord t, to_box (polarCoord.map_source hs) ?_, polarCoord.left_inv hs⟩
    rwa [polarCoord.left_inv hs]

theorem polar_representation {t : ℝ × ℝ} (ht : t ∈ domain) :
    ∃ a ∈ angles, ray a (radius t) = t := by
  by_cases hs : t ∈ polarCoord.source
  · obtain ⟨x,hx,rfl⟩ := (show t ∈ polarCoord.symm '' box by rw [polar_image]; exact ⟨ht,hs⟩)
    refine ⟨x.2,hx.2,?_⟩
    change ray x.2 (radius (ray x.2 x.1)) = ray x.2 x.1
    rw [radius_ray hx.1.1.le]
  · have h1 : t.1 = 0 := (le_of_not_gt fun h => hs (.inl h)).antisymm ht.1
    have h2 : t.2 = 0 := by_contra fun h => hs (.inr h)
    refine ⟨0,⟨le_rfl,by positivity⟩,?_⟩
    ext <;> simp [radius,ray,h1,h2]

private theorem box_measurable : MeasurableSet box := measurableSet_Ioc.prod measurableSet_Icc

private theorem image_ae : polarCoord.symm '' box =ᵐ[volume] domain := by
  rw [polar_image]
  exact inter_ae_eq_left_of_ae_eq_univ polarCoord_source_ae_eq_univ

private theorem jacobian (f : ℝ × ℝ → ℝ) :
    EqOn (fun x => |(fderivPolarCoordSymm x).det| • f (polarCoord.symm x))
      (coordinates f) box := by
  intro x hx
  dsimp only
  rw [det_fderivPolarCoordSymm, abs_of_pos hx.1.1, smul_eq_mul]
  rfl

/-- A real payoff is area-integrable over the quarter disk exactly when its polar form multiplied by radius is integrable under the product of the radial and angular Lebesgue measures. -/
theorem polar_integrable (f : ℝ × ℝ → ℝ) :
    IntegrableOn f domain ↔ Integrable (coordinates f)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict angles)) := by
  rw [Measure.prod_restrict]
  change IntegrableOn f domain ↔ IntegrableOn (coordinates f) box
  have h : IntegrableOn f domain ↔ IntegrableOn f (polarCoord.symm '' box) := by
    unfold IntegrableOn
    rw [Measure.restrict_congr_set image_ae]
  rw [h, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume box_measurable
    (fun x _ => (hasFDerivAt_polarCoord_symm x).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono subset_target)]
  exact integrableOn_congr_fun (jacobian f) box_measurable

/-- For any real payoff integrable by area on the closed unit quarter disk, its area integral
equals the integral over angles from 0 to π/2 of the payoff along a ray integrated from radius 0
to 1 with weight equal to the radius. -/
theorem polar_integral {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f domain) :
    (∫ t in domain, f t) = ∫ a in angles, ∫ r in Ioc (0 : ℝ) 1, r * f (ray a r) := by
  rw [← setIntegral_congr_set image_ae, integral_image_eq_integral_abs_det_fderiv_smul
    volume box_measurable (fun x _ => (hasFDerivAt_polarCoord_symm x).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono subset_target), setIntegral_congr_fun box_measurable (jacobian f)]
  have he := integral_prod_symm (coordinates f) ((polar_integrable f).mp hf)
  rw [Measure.prod_restrict] at he
  exact he

end
end Vohra.Wilson.Disk
