module

public import Vohra.Overlap.All

@[expose] public section

/-! Chapter 1, p. 3 and §6.4.1. The buyer's value is the railroad's
saving from transferring liability. The seller's cost is the farmer's
expense if it accepts liability. All payoffs are relative to no transfer.
The two charges are recorded as money paid by the buyer and money received
by the seller. A difference between them accrues to the intermediary. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

abbrev Rule := ℝ × ℝ → ℝ

variable {a b c d : ℝ} (B : Law a b) (S : Law c d) {x p z : Rule}

def Box (a b c d : ℝ) (r : ℝ × ℝ) : Prop := r.1 ∈ Icc a b ∧ r.2 ∈ Icc c d

structure Efficient (a b c d : ℝ) (x : Rule) : Prop where
  measurable : Measurable x
  prob : ∀ r, Box a b c d r → x r ∈ Icc (0 : ℝ) 1
  trade : ∀ r, Box a b c d r → r.2 < r.1 → x r = 1
  keep : ∀ r, Box a b c d r → r.1 < r.2 → x r = 0

def buy (f : Rule) (v : ℝ) : ℝ := ∫ s, f (v,s) ∂S.μ
def sell (f : Rule) (s : ℝ) : ℝ := ∫ v, f (v,s) ∂B.μ

/-- Payments have means on the full product and for each allowed
report of the party who makes or receives that payment. -/
structure Transfers (p z : Rule) : Prop where
  left : Integrable p (B.μ.prod S.μ)
  right : Integrable z (B.μ.prod S.μ)
  atBuy : ∀ v ∈ Icc a b, Integrable (fun s => p (v,s)) S.μ
  atSell : ∀ s ∈ Icc c d, Integrable (fun v => z (v,s)) B.μ

/-- Bayesian truth and interim participation for independent types.
The seller's utility is receipt minus cost times probability of trade,
so the linear menu uses the negatives of probability and receipt. -/
structure Voluntary (x p z : Rule) : Prop extends Transfers B S p z where
  buyer : IC.HonestOn (Icc a b) (buy S x) (buy S p)
  seller : IC.HonestOn (Icc c d) (fun s => -sell B x s) (fun s => -sell B z s)
  buyerIR : ∀ v ∈ Icc a b, buy S p v ≤ v * buy S x v
  sellerIR : ∀ s ∈ Icc c d, s * sell B x s ≤ sell B z s

def deficit (p z : Rule) : ℝ := ∫ r, z r - p r ∂(B.μ.prod S.μ)

/-- Under independent interval laws, both coordinates lie in their
respective report intervals with probability one. -/
theorem ae_box : ∀ᵐ r ∂(B.μ.prod S.μ), Box a b c d r := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae B.ae_mem,
    Measure.quasiMeasurePreserving_snd.ae S.ae_mem] with r h k using ⟨h,k⟩

/-- For every admissible buyer report, a measurable efficient trade probability is integrable
over seller costs drawn from a density on the seller’s interval. -/
theorem Efficient.atBuy (hx : Efficient a b c d x) {v : ℝ} (hv : v ∈ Icc a b) :
    Integrable (fun s => x (v,s)) S.μ := by
  refine .of_bound (hx.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 ?_
  filter_upwards [S.ae_mem] with s hs
  have hh := hx.prob (v,s) ⟨hv,hs⟩
  rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact hh.2

/-- For every admissible seller report, a measurable efficient trade probability is
integrable over buyer values drawn from a density on the buyer’s interval. -/
theorem Efficient.atSell (hx : Efficient a b c d x) {s : ℝ} (hs : s ∈ Icc c d) :
    Integrable (fun v => x (v,s)) B.μ := by
  refine .of_bound (hx.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1 ?_
  filter_upwards [B.ae_mem] with v hv
  have hh := hx.prob (v,s) ⟨hv,hs⟩
  rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact hh.2

/-- For independent values and costs, integrable transfers give the
same expected deficit whether averaging jointly or by each party's report. -/
theorem Transfers.deficit_eq (h : Transfers B S p z) :
    deficit B S p z = (∫ s, sell B z s ∂S.μ) - ∫ v, buy S p v ∂B.μ := by
  rw [deficit, integral_sub h.right h.left, integral_prod_symm z h.right,
    integral_prod p h.left]
  rfl

end
end Vohra.Bargain
