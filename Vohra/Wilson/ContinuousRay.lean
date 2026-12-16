module

public import Vohra.IC.Envelope
public import Vohra.Wilson.Geometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! Page 143. The uniform area element gives weight r to a radius r.
On a ray we remove negative projections using participation. Integration
by parts then expresses profit through the radial virtual value. -/

namespace Vohra.Wilson.Disk
open IC Set MeasureTheory intervalIntegral
noncomputable section

abbrev radii := Icc (0 : ℝ) 1
def charge (y : ℝ → ℝ) := envelope y 0 0
def surplus (y : ℝ → ℝ) (r : ℝ) := ∫ t in (0 : ℝ)..r, y t
def remaining (r : ℝ) := (1 - r ^ 2) / 2
def weighted (y : ℝ → ℝ) (r : ℝ) := r * (charge y r - y r ^ 2 / 2)
def virtualNet (r x : ℝ) := (3 * r ^ 2 - 1) / 2 * x - r * x ^ 2 / 2

variable {x y p : ℝ → ℝ}

/-- On the unit ray, participation and truth bound every price by the envelope of the positive part of the signed allocation. -/
theorem signed_envelope (h : HonestOn radii x p) (hu : ∀ s ∈ radii, 0 ≤ s * x s - p s)
    {r : ℝ} (hr : r ∈ radii) : p r ≤ charge (fun t => max 0 (x t)) r := by
  let S := insert 0 {t ∈ Icc 0 r | x t ≤ 0}
  let c := sSup S
  let z := fun t => max 0 (x t)
  have hz : MonotoneOn z radii := monotoneOn_const.max h.monotone
  have hb : ∀ t ∈ S, t ≤ r := by
    rintro t (rfl | h')
    · exact hr.1
    exact h'.1.2
  have h0 : (0 : ℝ) ∈ S := mem_insert _ _
  have hn : S.Nonempty := ⟨0,h0⟩
  have hc : 0 ≤ c := le_csSup ⟨r,hb⟩ h0
  have hcr : c ≤ r := csSup_le hn hb
  have hci : c ∈ radii := ⟨hc, hcr.trans hr.2⟩
  have hzero : (∫ t in (0 : ℝ)..c, z t) = 0 := by
    refine Eq.trans ?_ (show (∫ _t in (0 : ℝ)..c, (0 : ℝ)) = 0 by simp)
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hc]
    intro t ht
    obtain ⟨s,hs,hts⟩ := exists_lt_of_lt_csSup hn ht.2
    rcases hs with rfl | ⟨hs,hsx⟩
    · exact (not_lt.mpr ht.1.le hts).elim
    have hsi : s ∈ radii := ⟨hs.1, hs.2.trans hr.2⟩
    exact max_eq_left ((h.monotone ⟨ht.1.le,hts.le.trans hsi.2⟩ hsi hts.le).trans hsx)
  have heq : (∫ t in c..r, z t) = ∫ t in c..r, x t := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hcr]
    intro t ht
    apply max_eq_right
    by_contra! hneg
    have htS : t ∈ S := .inr ⟨⟨hc.trans ht.1.le,ht.2.le⟩,hneg.le⟩
    exact (not_lt.mpr (le_csSup ⟨r,hb⟩ htS)) ht.1
  have hint {s t : ℝ} (hs : s ∈ radii) (ht : t ∈ radii) :
      IntervalIntegrable z volume s t :=
    (hz.mono (ordConnected_Icc.uIcc_subset hs ht)).intervalIntegrable
  have hsplit := integral_add_adjacent_intervals
    (hint (left_mem_Icc.mpr zero_le_one) hci) (hint hci hr)
  rw [hzero, heq, zero_add] at hsplit
  have hf := ((payment_formula ordConnected_Icc hci).mp h).2 r hr
  change p r ≤ r * z r - (∫ t in (0 : ℝ)..r, z t) - 0
  have hxz : x r ≤ z r := le_max_right _ _
  linarith [hu c hci, mul_le_mul_of_nonneg_left hxz hr.1]

theorem surplus_ac (hy : IntervalIntegrable y volume 0 1) :
    AbsolutelyContinuousOnInterval (surplus y) 0 1 :=
  hy.absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem remaining_deriv (r : ℝ) : deriv remaining r = -r := by
  have h : HasDerivAt remaining (-r) r := by
    convert ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).div_const 2 using 1
    · rfl
    norm_num
    ring
  exact h.deriv

/-- For any integrable allocation on the unit ray, total rent weighted by radius equals allocation weighted by the remaining radial mass. -/
theorem rent_identity (hy : IntervalIntegrable y volume 0 1) :
    (∫ r in (0 : ℝ)..1, r * surplus y r) = ∫ r in (0 : ℝ)..1, remaining r * y r := by
  have ha : AbsolutelyContinuousOnInterval remaining 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold remaining
    simp only [div_eq_mul_inv]
    fun_prop
  have h := ha.integral_mul_deriv_eq_deriv_mul (surplus_ac hy)
  have h0 : surplus y 0 = 0 := by simp [surplus]
  have h1 : remaining 1 = 0 := by norm_num [remaining]
  simp only [remaining_deriv, h0, h1, zero_mul, mul_zero, sub_zero, neg_mul,
    intervalIntegral.integral_neg, zero_sub, neg_neg] at h
  rw [← h]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hy.ae_hasDerivAt_integral] with r hdr hr
  rw [show deriv (surplus y) r = y r from
    (hdr (uIoc_subset_uIcc hr) 0 (by simp)).deriv]

private theorem pieces (hm : MonotoneOn y radii) (hy0 : ∀ r ∈ radii, 0 ≤ y r) :
    IntervalIntegrable (fun r => r * (r * y r - y r ^ 2 / 2)) volume 0 1 ∧
    IntervalIntegrable (fun r => r * surplus y r) volume 0 1 ∧
    IntervalIntegrable (fun r => remaining r * y r) volume 0 1 := by
  have hy : IntervalIntegrable y volume 0 1 :=
    (hm.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hsq : IntervalIntegrable (fun t => y t ^ 2) volume 0 1 := by
    simp only [pow_two]
    exact ((hm.mul hm hy0 hy0).mono
      (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hId : ContinuousOn (fun r : ℝ => r) (uIcc 0 1) := continuousOn_id
  exact ⟨((hy.continuousOn_mul hId).sub (hsq.div_const 2)).continuousOn_mul hId,
    (surplus_ac hy).continuousOn.intervalIntegrable.continuousOn_mul hId,
    hy.continuousOn_mul (by unfold remaining; fun_prop)⟩

private theorem pieces_eq (y : ℝ → ℝ) (r : ℝ) :
    weighted y r = r * (r * y r - y r ^ 2 / 2) - r * surplus y r ∧
    virtualNet r (y r) = r * (r * y r - y r ^ 2 / 2) - remaining r * y r := by
  unfold weighted charge envelope surplus virtualNet remaining
  constructor <;> ring

/-- On a ray of radii r in [0, 1] with private dot-product values, quasilinear payoffs,
nonnegative nondecreasing bundle lengths x, envelope prices giving zero utility at the origin and
cost equal to half the squared length, profit weighted by radius integrates to the same amount as
((3r²−1)x−rx²)/2. -/
theorem virtual_identity (hm : MonotoneOn y radii) (hy0 : ∀ r ∈ radii, 0 ≤ y r) :
    IntervalIntegrable (weighted y) volume 0 1 ∧
    IntervalIntegrable (fun r => virtualNet r (y r)) volume 0 1 ∧
    (∫ r in (0 : ℝ)..1, weighted y r) = ∫ r in (0 : ℝ)..1, virtualNet r (y r) := by
  obtain ⟨h0,h1,h2⟩ := pieces hm hy0
  have hy : IntervalIntegrable y volume 0 1 :=
    (hm.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [show weighted y = _ from funext (fun r => (pieces_eq y r).1),
    show (fun r => virtualNet r (y r)) = _ from funext (fun r => (pieces_eq y r).2)]
  refine ⟨h0.sub h1, h0.sub h2, ?_⟩
  rw [intervalIntegral.integral_sub h0 h1, intervalIntegral.integral_sub h0 h2,
    rent_identity hy]

end
end Vohra.Wilson.Disk
