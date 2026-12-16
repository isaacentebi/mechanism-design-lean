module

public import Vohra.Wilson.AlmostEverywhere

@[expose] public section

/-! Page 142. Removing a null set of true types is different from also
removing those reports from the menu. -/

namespace Vohra.Wilson.Exceptional
open IC.Geometry Set MeasureTheory
noncomputable section

abbrev Point := Unit → ℝ
def domain : Set Point := Icc 0 1
def offer (x : Point) : Point := if x = 0 then 1 else 0
def fee (x : Point) : ℝ := if x = 0 then 1 else 0

private theorem full : ∀ᵐ t ∂volume.restrict domain, t ∈ domain ∧ t ≠ 0 := by
  have h : ∀ᵐ t ∂volume, t ∉ ({0} : Set Point) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  exact (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae h)

/-- For one good and a buyer with private value in [0, 1] and payoff equal to value received minus
price, charging nothing and delivering only at report zero gives zero honest utility and makes
honesty optimal when zero is excluded from both types and reports, yet almost every type gains if
that report is allowed. -/
theorem excluded_report :
    rent dot offer 0 = 0 ∧ HonestAE domain offer 0 ∧
    ∀ᵐ t ∂volume.restrict domain, 0 ∈ domain ∧
      rent dot offer 0 t < t ⬝ᵥ offer 0 - (0 : Point → ℝ) 0 := by
  have hu : rent dot offer 0 = 0 := by
    funext t
    by_cases h : t = 0 <;> simp [rent, dot, offer, h]
  refine ⟨hu, ⟨{t ∈ domain | t ≠ 0}, fun _ ht => ht.1, full, ?_⟩, ?_⟩
  · intro t ht s hs
    simp [dot,offer,ht.2,hs.2]
  · filter_upwards [full] with t ht
    have hne : t () ≠ 0 := fun h => ht.2 (by funext k; cases k; exact h)
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa [hu,offer,dotProduct] using lt_of_le_of_ne (show 0 ≤ t () from ht.1.1 ()) hne.symm

/-- For one good and a buyer with private value in [0, 1] and payoff equal to value received minus
price, delivering nothing and charging 1 only at report zero makes honesty optimal against every
report for Lebesgue almost every type, yet honest utility is nonconvex on the full interval. -/
theorem exceptional_payment :
    (∀ᵐ t ∂volume.restrict domain, ∀ s ∈ domain,
      t ⬝ᵥ (0 : Point → Point) s - fee s ≤ rent dot 0 fee t) ∧
    ¬ ConvexOn ℝ domain (rent dot 0 fee) := by
  constructor
  · filter_upwards [full] with t ht s _
    by_cases he : s = 0 <;> simp [rent, dot, fee, he, ht.2]
  · intro h
    have he : (1 / 2 : ℝ) • (0 : Point) + (1 / 2 : ℝ) • (1 : Point) ≠ 0 := by
      intro he
      have hh := congrFun he ()
      norm_num at hh
    have hbad := h.2 (show (0 : Point) ∈ domain from ⟨le_rfl,zero_le_one⟩)
      (show (1 : Point) ∈ domain from ⟨zero_le_one,le_rfl⟩)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [rent, dot, Pi.zero_apply, dotProduct_zero, fee, ite_eq_right he] at hbad
    norm_num at hbad

/-- Quantity grows without bound below one. At one the report is excluded and the assigned quantity is zero. -/
def growing (s : Point) : Point := fun _ => if s () < 1 then 1 / (1 - s ()) ^ 2 else 0

private theorem growth_support {s t : ℝ} (hs : s < 1) (ht : t < 1) :
    1 / (1 - s) + (t - s) * (1 / (1 - s) ^ 2) ≤ 1 / (1 - t) := by
  have h1 := sub_pos.mpr hs
  have h2 := sub_pos.mpr ht
  have he : 1 / (1 - t) - (1 / (1 - s) + (t - s) * (1 / (1 - s) ^ 2)) =
      (t - s) ^ 2 / ((1 - t) * (1 - s) ^ 2) := by
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

private theorem growing_honest : ∃ p, HonestAE domain growing p := by
  let T := {s ∈ domain | s () < 1}
  let U := fun s : Point => 1 / (1 - s ())
  let p := fun s => s ⬝ᵥ growing s - U s
  refine ⟨p,T,fun _ hs => hs.1,?_,?_⟩
  · have h : ∀ᵐ s ∂volume, s ∉ ({1} : Set Point) :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae h] with s hs hne
    refine ⟨hs,lt_of_le_of_ne (hs.2 ()) ?_⟩
    intro he
    exact hne (show s = 1 by funext k; cases k; exact he)
  · apply supports_iff.mpr
    apply subgradients_iff.mp
    have hu : rent dot growing p = U := funext fun _ => sub_sub_cancel _ _
    rw [hu]
    intro s hs t ht
    simpa [U,dotProduct,growing,hs.2] using growth_support hs.2 ht.2

/-- For one good and a buyer with private unit value t in [0, 1] and quasilinear payoffs,
delivering 1/(1−t)² units below 1 and zero at 1 admits prices making honesty optimal when 1 is
excluded from both types and reports, yet no continuous convex utility on the closed interval has
this quantity as its derivative Lebesgue almost everywhere. -/
theorem no_continuous_representative :
    (∃ p, HonestAE domain growing p) ∧
    ¬ ∃ U, ContinuousOn U domain ∧ ConvexOn ℝ domain U ∧
      ∀ᵐ s ∂volume.restrict domain, HasFDerivAt U (differential (growing s)) s := by
  refine ⟨growing_honest,?_⟩
  rintro ⟨U,hc,hconv,hd⟩
  have h1 : (1 : Point) ∈ domain := ⟨zero_le_one,le_rfl⟩
  obtain ⟨m,_,hmin⟩ := (show IsCompact domain from isCompact_Icc).exists_isMinOn ⟨1,h1⟩ hc
  let B := U 1 - U m + 1
  have hb : 1 ≤ B := by unfold B; linarith [show U m ≤ U 1 from hmin h1]
  have hb0 := zero_lt_one.trans_le hb
  let a := 1 - 1 / B
  have ha0 : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hb |>.trans
    (by norm_num))
  have ha1 : a < 1 := sub_lt_self _ (by positivity)
  rw [ae_restrict_iff' (show MeasurableSet domain from measurableSet_Icc)] at hd
  let V := (fun s : Point => s ()) ⁻¹' Ioo a 1
  have hv : V.Nonempty := ⟨fun _ => (a + 1)/2, show (a + 1)/2 ∈ Ioo a 1 by
    constructor <;> linarith⟩
  obtain ⟨s,hs,hds⟩ := (Measure.dense_of_ae hd).inter_open_nonempty V
    (isOpen_Ioo.preimage (continuous_apply ())) hv
  change a < s () ∧ s () < 1 at hs
  have hsS : s ∈ domain := by
    constructor
    · intro k
      cases k
      exact ha0.trans hs.1.le
    · intro k
      cases k
      exact hs.2.le
  have hsupport := derivative_support hconv hsS (hds hsS) h1
  simp [differential_apply, dotProduct, growing, hs.2] at hsupport
  have hs0 := sub_pos.mpr hs.2
  have he : (1 - s ()) * ((1 - s ()) ^ 2)⁻¹ = 1 / (1 - s ()) := by field_simp
  rw [he] at hsupport
  have hh : B < 1 / (1 - s ()) := by
    rw [lt_div_iff₀ hs0]
    have hsmall : 1 - s () < 1 / B := by unfold a at hs; linarith [hs.1]
    linarith [(lt_div_iff₀ hb0).mp hsmall]
  unfold B at hh
  linarith [show U m ≤ U s from hmin hsS]

end
end Vohra.Wilson.Exceptional
