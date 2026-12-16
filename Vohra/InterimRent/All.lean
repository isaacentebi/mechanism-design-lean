module

public import Vohra.Bargain.Minimum

@[expose] public section

/-! Page 3.  Compare the two parties' interim gains using the payment
formula at their respective participation endpoints. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous Vohra.IC
noncomputable section

variable {a b c d : ℝ} (B : Law a b) (S : Law c d) {x p z y u w : Rule}
  (hx : Voluntary B S x p z) (hy : Voluntary B S y u w)

include hx hy in
/-- For two voluntary Bayesian truthful schemes with independent interval
densities and integrable transfers, increasing or preserving interim trade
at almost every buyer value weakly raises every buyer's gain if the
buyer density is positive almost everywhere and the buyer with the
lowest value originally earns zero. -/
theorem buyer_rent_mono (hb : B.Positive) (h0 : bottomRent S a y u = 0)
    (hle : ∀ᵐ v ∂B.μ, buy S y v ≤ buy S x v) {v : ℝ} (hv : v ∈ Icc a b) :
    v * buy S y v - buy S u v ≤ v * buy S x v - buy S p v := by
  have ha := left_mem_Icc.mpr B.le
  obtain ⟨mx, fx⟩ := (payment_formula ordConnected_Icc ha).mp hx.buyer
  obtain ⟨my, fy⟩ := (payment_formula ordConnected_Icc ha).mp hy.buyer
  have hac : volume.restrict (Ioc a b) ≪ B.μ := by
    refine withDensity_absolutelyContinuous'
      B.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hb] with t ht ht'
    exact (ENNReal.ofReal_pos.mpr (ht (Ioc_subset_Icc_self ht'))).ne'
  have hi : (∫ t in a..v, buy S y t) ≤ ∫ t in a..v, buy S x t := by
    have hsub : Icc a v ⊆ Icc a b := Icc_subset_Icc le_rfl hv.2
    have hv' : volume.restrict (Ioc a v) ≪ B.μ :=
      (Measure.restrict_mono_set _ (Ioc_subset_Ioc le_rfl hv.2)).absolutelyContinuous.trans hac
    rw [intervalIntegral.integral_of_le hv.1, intervalIntegral.integral_of_le hv.1]
    exact integral_mono_ae (integrable_mono hv.1 (my.mono hsub)).1
      (integrable_mono hv.1 (mx.mono hsub)).1 (hle.filter_mono hv'.ae_le)
  unfold bottomRent at h0
  linarith only [fx v hv, fy v hv, hx.buyerIR a ha, h0, hi]

include hx hy in
/-- For two voluntary Bayesian truthful schemes with independent interval
densities and integrable transfers, increasing or preserving interim trade
at almost every seller cost weakly raises every seller's gain if the
seller density is positive almost everywhere and the seller with the
highest cost originally earns zero. -/
theorem seller_rent_mono (hs : S.Positive) (h0 : topRent B d y w = 0)
    (hle : ∀ᵐ s ∂S.μ, sell B y s ≤ sell B x s) {s : ℝ} (ht : s ∈ Icc c d) :
    sell B w s - s * sell B y s ≤ sell B z s - s * sell B x s := by
  have hd := right_mem_Icc.mpr S.le
  obtain ⟨mx, fx⟩ := (payment_formula ordConnected_Icc hd).mp hx.seller
  obtain ⟨my, fy⟩ := (payment_formula ordConnected_Icc hd).mp hy.seller
  have hac : volume.restrict (Ioc c d) ≪ S.μ := by
    refine withDensity_absolutelyContinuous'
      S.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hs] with t ht ht'
    exact (ENNReal.ofReal_pos.mpr (ht (Ioc_subset_Icc_self ht'))).ne'
  have hi : (∫ t in s..d, -sell B x t) ≤ ∫ t in s..d, -sell B y t := by
    have hsub : Icc s d ⊆ Icc c d := Icc_subset_Icc ht.1 le_rfl
    have hs' : volume.restrict (Ioc s d) ≪ S.μ :=
      (Measure.restrict_mono_set _ (Ioc_subset_Ioc ht.1 le_rfl)).absolutelyContinuous.trans hac
    rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    exact integral_mono_ae (integrable_mono ht.2 (mx.mono hsub)).1
      (integrable_mono ht.2 (my.mono hsub)).1
      ((hle.filter_mono hs'.ae_le).mono fun _ h => neg_le_neg h)
  have ex := fx s ht
  have ey := fy s ht
  rw [intervalIntegral.integral_symm] at ex ey
  unfold topRent at h0
  linarith only [ex, ey, hx.sellerIR d hd, h0, hi]

end
end Vohra.Bargain
