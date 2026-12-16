module

public import Vohra.Bargain.Endpoints

@[expose] public section

/-! Page 3. Accounting for arbitrary measurable lotteries, including
rules that transfer liability even when doing so raises costs. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {a b c d : ℝ} (B : Law a b) (S : Law c d) {x p z : Rule}

structure Feasible (a b c d : ℝ) (x : Rule) : Prop where
  measurable : Measurable x
  prob : ∀ r, Box a b c d r → x r ∈ Icc (0 : ℝ) 1

/-- A measurable trade rule that trades for sure on strict gains, never on losses and with
any probability at ties gives a valid trade probability throughout the report rectangle. -/
theorem Efficient.feasible (hx : Efficient a b c d x) : Feasible a b c d x :=
  ⟨hx.measurable,hx.prob⟩

/-- For independent types with densities on bounded intervals, a measurable trade probability
is integrable jointly and over the other type at every admissible report by either party. -/
theorem Feasible.means (hx : Feasible a b c d x) : Transfers B S x x := by
  have hb : ∀ r, Box a b c d r → ‖x r‖ ≤ 1 := by
    intro r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (hx.prob r hr).1]
    exact (hx.prob r hr).2
  exact bounded_transfers B S hx.measurable hx.measurable 1 1 hb hb

/-- For independent types with densities on bounded intervals, buyer value times any
measurable trade probability is jointly integrable. -/
theorem Feasible.value (hx : Feasible a b c d x) :
    Integrable (fun r => r.1 * x r) (B.μ.prod S.μ) := by
  refine .of_bound (measurable_fst.mul hx.measurable).aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [ae_box B S] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.prob r hr).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hx.prob r hr).2).trans
    (abs_le_max_abs_abs hr.1.1 hr.1.2)

/-- For independent types with densities on bounded intervals, seller cost times any
measurable trade probability is jointly integrable. -/
theorem Feasible.cost (hx : Feasible a b c d x) :
    Integrable (fun r => r.2 * x r) (B.μ.prod S.μ) := by
  refine .of_bound (measurable_snd.mul hx.measurable).aestronglyMeasurable (max |c| |d|) ?_
  filter_upwards [ae_box B S] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.prob r hr).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hx.prob r hr).2).trans
    (abs_le_max_abs_abs hr.2.1 hr.2.2)

/-- For independent types with densities on bounded intervals, any measurable trade
probability multiplied by the difference between buyer value and seller cost is jointly
integrable. -/
theorem Feasible.gains (hx : Feasible a b c d x) :
    Integrable (fun r => (r.1 - r.2) * x r) (B.μ.prod S.μ) := by
  simp only [sub_mul]
  exact (hx.value B S).sub (hx.cost B S)

def surplus (x : Rule) := ∫ r, (r.1 - r.2) * x r ∂(B.μ.prod S.μ)

/-- Under independent interval densities no measurable trade lottery
saves more in expected real costs than transferring exactly on strict gains. -/
theorem Feasible.best (hx : Feasible a b c d x) :
    surplus B S x ≤ surplus B S strictTrade := by
  apply integral_mono_ae (hx.gains B S) (strict_efficient.feasible.gains B S)
  filter_upwards [ae_box B S] with r hr
  by_cases h : r.2 < r.1
  · rw [strictTrade,ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (hx.prob r hr).2 (sub_nonneg.mpr h.le)
  rw [strictTrade,ite_eq_right h,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) (hx.prob r hr).1

/-- For independent types with densities on bounded intervals and a measurable trade rule,
buyer value times the trade probability averaged over seller costs is integrable and has the
same mean as buyer value times the original trade probability. -/
theorem Feasible.buyer_mean (hx : Feasible a b c d x) :
    Integrable (fun v => v * buy S x v) B.μ ∧
    (∫ v, v * buy S x v ∂B.μ) = ∫ r, r.1 * x r ∂(B.μ.prod S.μ) := by
  have he : (fun v => v * buy S x v) = (fun v => ∫ s, v * x (v,s) ∂S.μ) := by
    funext v
    rw [integral_const_mul,buy]
  rw [he]
  exact ⟨(hx.value B S).integral_prod_left, (integral_prod _ (hx.value B S)).symm⟩

/-- For independent types with densities on bounded intervals and a measurable trade rule,
seller cost times the trade probability averaged over buyer values is integrable and has the
same mean as seller cost times the original trade probability. -/
theorem Feasible.seller_mean (hx : Feasible a b c d x) :
    Integrable (fun s => s * sell B x s) S.μ ∧
    (∫ s, s * sell B x s ∂S.μ) = ∫ r, r.2 * x r ∂(B.μ.prod S.μ) := by
  have he : (fun s => s * sell B x s) = (fun s => ∫ v, s * x (v,s) ∂B.μ) := by
    funext s
    rw [integral_const_mul,sell]
  rw [he]
  exact ⟨(hx.cost B S).integral_prod_right, (integral_prod_symm _ (hx.cost B S)).symm⟩

/-- Under independent interval densities, quasilinear payoffs, a
measurable trade lottery and integrable transfers, the two parties'
expected gains sum to expected cost savings plus the intermediary's deficit. -/
theorem accounting (hx : Feasible a b c d x) (h : Transfers B S p z) :
    (∫ v, v * buy S x v - buy S p v ∂B.μ) + (∫ s, sell B z s - s * sell B x s ∂S.μ) =
      surplus B S x + deficit B S p z := by
  have hp : Integrable (buy S p) B.μ := h.left.integral_prod_left
  have hz : Integrable (sell B z) S.μ := h.right.integral_prod_right
  rw [integral_sub (hx.buyer_mean B S).1 hp, integral_sub hz (hx.seller_mean B S).1,
    (hx.buyer_mean B S).2, (hx.seller_mean B S).2, h.deficit_eq B S, surplus]
  simp only [sub_mul]
  rw [integral_sub (hx.value B S) (hx.cost B S)]
  ring

end
end Vohra.Bargain
