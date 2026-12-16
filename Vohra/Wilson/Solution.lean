module

public import Vohra.Wilson.Polar
public import Vohra.Wilson.Quantity
public import Vohra.IC.Chords

@[expose] public section

/-! Page 143, OPT-W. A seller can add a constant to all charges if
participation is omitted. With a zero outside option, Wilson's allocation
and the envelope tariff maximize the actual area integral of profit. -/

namespace Vohra.Wilson.Disk
open IC IC.Geometry Set MeasureTheory Real
noncomputable section

def allocation (t : ℝ × ℝ) := scale (radius t) • t
def payment (t : ℝ × ℝ) := charge quantity (radius t)

def voluntary (q : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ → ℝ) :=
  ∀ t ∈ domain, 0 ≤ gross t (q t) - p t

def net (q : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ → ℝ) (t : ℝ × ℝ) := p t - expense (q t)
def profit (q : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ → ℝ) := ∫ t in domain, net q p t

theorem compact_domain : IsCompact domain := by
  have hc : IsClosed domain :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const))
  apply (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)).of_isClosed_subset hc
  intro t ht
  exact ⟨⟨ht.1,ht.2.1⟩, ⟨by change t.1 ≤ 1; nlinarith [sq_nonneg t.2,ht.2.2],
    by change t.2 ≤ 1; nlinarith [sq_nonneg t.1,ht.2.2]⟩⟩

/-- The closed unit quarter disk in the first quadrant has area π/4, so multiplying its area
integral by 4/π gives the expectation under the uniform law. -/
theorem area : volume.real domain = π / 4 := by
  have hi : (∫ r in Ioc (0 : ℝ) 1, r) = 1 / 2 := by
    have hd (r : ℝ) : HasDerivAt (fun x => x ^ 2 / 2) r r := by
      convert (hasDerivAt_pow 2 r).div_const 2 using 1
      norm_num
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (continuous_id.intervalIntegrable _ _)]
    norm_num
  have h := polar_integral (show IntegrableOn (fun _ => (1 : ℝ)) domain from
    continuousOn_const.integrableOn_compact compact_domain)
  simp only [mul_one,hi, setIntegral_const, smul_eq_mul] at h
  have he : volume.real angles = π / 2 := by
    simp [angles, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (show 0 ≤ π / 2 by positivity)]
  rw [he] at h
  linarith

/-- For one buyer with private values uniform on the closed unit quarter disk, two goods, payoff
equal to the dot product of type and bundle minus price and cost equal to half the squared bundle
length, unrestricted prices without a participation constraint let a constant charge for the zero
bundle keep honesty optimal and raise the area integral of profit above any target. -/
theorem unbounded (b : ℝ) :
    ∃ q p, Obeys domain gross q p ∧ IntegrableOn (net q p) domain ∧ b < profit q p := by
  let c := (b + 1) * 4 / π
  refine ⟨fun _ => 0, fun _ => c, fun _ _ _ _ => le_rfl, ?_, ?_⟩
  · exact continuousOn_const.integrableOn_compact compact_domain
  · have hπ := Real.pi_pos
    simp only [profit, net, expense, Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_div, sub_zero, setIntegral_const,
      smul_eq_mul, area, c]
    field_simp
    linarith

/-- For any two-dimensional type, Wilson’s allocation gives zero at the origin and elsewhere
multiplies the type by half the positive part of (3 − 1/r²), where r is its distance from the
origin (6.38). -/
theorem formula (t : ℝ × ℝ) :
    allocation t = (1 / 2 * max 0 (3 - 1 / (t.1 ^ 2 + t.2 ^ 2))) • t := by
  by_cases ht : t = 0
  · simp [ht,allocation]
  have hs : 0 < t.1 ^ 2 + t.2 ^ 2 := by
    by_contra! h
    apply ht
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg t.1,sq_nonneg t.2]
  rw [allocation, radius, scale_eq (sqrt_pos.mpr hs), sq_sqrt hs.le]

theorem allocation_ray (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    allocation (ray a r) = ray a (quantity r) := by
  rw [allocation, radius_ray hr]
  ext <;> simp [ray,quantity,mul_assoc]

theorem payment_ray (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    payment (ray a r) = charge quantity r := by rw [payment, radius_ray hr]

/-- For one buyer with private values anywhere on the closed unit quarter disk and payoff equal to
the dot product of type and two-good bundle minus price, Wilson’s radial allocation and envelope
price make honesty optimal against every report and give at least zero payoff even at the origin. -/
theorem feasible :
    Obeys domain gross allocation payment ∧ voluntary allocation payment := by
  have h : HonestOn radii quantity (charge quantity) :=
    envelope_honest ordConnected_Icc (left_mem_Icc.mpr zero_le_one) quantity_mono _
  constructor
  · intro t ht s hs
    obtain ⟨a,_,hat⟩ := polar_representation ht
    obtain ⟨b,_,hbs⟩ := polar_representation hs
    have hr := radius_mem ht
    have hr' := radius_mem hs
    generalize radius t = r at hat hr
    generalize radius s = v at hbs hr'
    rw [← hat, ← hbs, payment_ray _ hr.1, payment_ray _ hr'.1,
      allocation_ray _ hr.1, allocation_ray _ hr'.1, gross_ray, gross_ray, project_self]
    exact (sub_le_sub (mul_le_mul_of_nonneg_left
      (project_le a b (quantity_nonneg v hr')) hr.1) le_rfl).trans (h r hr v hr')
  · intro t ht
    obtain ⟨a,_,hat⟩ := polar_representation ht
    have hr := radius_mem ht
    generalize radius t = r at hat hr
    rw [← hat, allocation_ray _ hr.1, payment_ray _ hr.1, gross_ray, project_self]
    have hzero := h r hr 0 (left_mem_Icc.mpr zero_le_one)
    simpa [charge, envelope, quantity] using hzero

theorem integrable : IntegrableOn (net allocation payment) domain := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have hq : Continuous allocation := (continuous_scale.comp hr).smul continuous_id
  have hu : ContinuousOn (surplus quantity) radii := by
    have h := (surplus_ac (continuous_quantity.intervalIntegrable 0 1)).continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  have hc : ContinuousOn (charge quantity) radii := by
    exact (continuousOn_id.mul continuous_quantity.continuousOn).sub hu |>.sub continuousOn_const
  have hp : ContinuousOn payment domain := hc.comp hr.continuousOn (fun _ ht => radius_mem ht)
  have he : Continuous (expense ∘ allocation) := by
    exact (show Continuous expense by unfold expense; fun_prop).comp hq
  exact (hp.sub he.continuousOn).integrableOn_compact compact_domain

theorem ray_net (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r * net allocation payment (ray a r) = weighted quantity r := by
  rw [net, payment_ray a hr, allocation_ray a hr, expense_ray, weighted]

/-- For one buyer with private values uniform on the closed unit quarter disk, two goods, payoff
equal to the dot product of type and bundle minus price and cost equal to half the squared bundle
length, Wilson’s radial allocation and envelope price maximize the area integral of profit among
all menus with signed bundles, unrestricted prices, integrable net profit, honesty against every
report and voluntary participation at zero (6.38). -/
theorem optimal :
    Obeys domain gross allocation payment ∧ voluntary allocation payment ∧
    IntegrableOn (net allocation payment) domain ∧
    ∀ q p, Obeys domain gross q p → voluntary q p → IntegrableOn (net q p) domain →
      profit q p ≤ profit allocation payment := by
  refine ⟨feasible.1, feasible.2, integrable, fun q p hh hu hi => ?_⟩
  have hc := (polar_integrable _).mp hi
  have ho := (polar_integrable _).mp integrable
  unfold profit
  rw [polar_integral hi, polar_integral integrable]
  apply integral_mono_ae hc.integral_prod_right ho.integral_prod_right
  filter_upwards [hc.prod_left_ae, ae_restrict_mem measurableSet_Icc] with a ha ha'
  have h1 : HonestOn radii (project a ∘ (q ∘ ray a)) (p ∘ ray a) := by
    intro r hr s hs
    simpa only [Function.comp_apply, gross_ray] using hh _ (ray_mem hr ha') _ (ray_mem hs ha')
  have h2 : ∀ r ∈ radii, 0 ≤ r * project a ((q ∘ ray a) r) - (p ∘ ray a) r := by
    intro r hr
    simpa only [Function.comp_apply, gross_ray] using hu _ (ray_mem hr ha')
  have h3 : IntervalIntegrable (fun r => r * ((p ∘ ray a) r - expense ((q ∘ ray a) r)))
      volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ha
  have hb := ray_optimum a h1 h2 h3
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at hb
  exact hb.trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc
    (fun r hr => (ray_net a hr.1.le).symm)))

end
end Vohra.Wilson.Disk
