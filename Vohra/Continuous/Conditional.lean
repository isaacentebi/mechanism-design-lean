module

public import Vohra.Continuous.Signal
public import Vohra.Continuous.Interim

@[expose] public section

/-! Section 6.2.7.  The conditional laws depend only on opponents' signals.
Their defining averaging property is stated explicitly for integrable
functions and proved from the product measure in the independent case. -/

namespace Vohra.Continuous.Signal
open MeasureTheory Set Function
open Vohra.Optimal (Rule offers)
noncomputable section

variable {a b : ℝ} {I : Type} [DecidableEq I]

structure Model (I : Type) [DecidableEq I] (a b : ℝ) where
  μ : Measure (I → ℝ)
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ r ∂μ, InBox a b r
  law : I → (I → ℝ) → Law a b
  fixed : ∀ i r t, law i (update r i t) = law i r
  average : ∀ i (g : (I → ℝ) → ℝ), Integrable g μ →
    Integrable (fun r => ∫ t, g (update r i t) ∂(law i r).μ) μ ∧
    (∫ r, g r ∂μ) = ∫ r, ∫ t, g (update r i t) ∂(law i r).μ ∂μ

attribute [instance] Model.prob

/-- Independent densities on a common compact interval give a conditional model whose own-signal laws are unchanged when opponents' signals are fixed. -/
def independent [Fintype I] (F : I → Law a b) : Model I a b where
  μ := joint F
  prob := inferInstance
  support := ae_box F
  law := fun i _ => F i
  fixed := fun _ _ _ => rfl
  average := by
    intro i g hg
    have hi := (replace_preserving F i).integrable_comp_of_integrable hg
    refine ⟨hi.integral_prod_right, ?_⟩
    exact (resample F i hg).trans ((integral_prod _ hi).symm.trans (integral_prod_symm _ hi))

def Ordered (a b : ℝ) (v : Rule I ℝ) : Prop :=
  ∀ i r, InBox a b r →
    AbsolutelyContinuousOnInterval (offers v i r) a b ∧ StrictMonoOn (offers v i r) (Icc a b)

def EPIC (a b : ℝ) (v x p : Rule I ℝ) : Prop :=
  ∀ i r, InBox a b r → Truthful a b (offers v i r) (offers x i r) (offers p i r)

def Voluntary (a b : ℝ) (v x p : Rule I ℝ) : Prop :=
  ∀ i r, InBox a b r → ∀ t ∈ Icc a b, 0 ≤ offers v i r t * offers x i r t - offers p i r t

def MonotoneRule (a b : ℝ) (x : Rule I ℝ) : Prop :=
  ∀ i r, InBox a b r → MonotoneOn (offers x i r) (Icc a b)

namespace Model
variable (M : Model I a b) {v x p : Rule I ℝ}

def score (v : Rule I ℝ) : Rule I ℝ :=
  fun r i => virtual (M.law i r) (offers v i r) (r i)

def Positive : Prop := ∀ i, ∀ᵐ r ∂M.μ, (M.law i r).Positive

def FiniteMean (p : Rule I ℝ) : Prop := ∀ i, Integrable (fun r => p r i) M.μ

theorem offers_score (v : Rule I ℝ) (i : I) (r : I → ℝ) :
    offers (M.score v) i r = virtual (M.law i r) (offers v i r) := by
  funext t
  change virtual (M.law i (update r i t)) (offers v i (update r i t)) (update r i t i) = _
  rw [M.fixed, Optimal.offers_update, update_self]

variable [Fintype I]

def revenue (p : Rule I ℝ) := ∫ r, ∑ i, p r i ∂M.μ

def surplus (v x : Rule I ℝ) := ∫ r, ∑ i, M.score v r i * x r i ∂M.μ

theorem weighted_integrable (hw : M.FiniteMean (M.score v)) (hx : Feasible a b x) (i : I) :
    Integrable (fun r => M.score v r i * x r i) M.μ :=
  (hw i).mul_bdd (hx.1 i).aestronglyMeasurable (M.support.mono fun _ hr => hx.norm_le hr i)

/-- For interdependent values strictly increasing and absolutely continuous in each own signal, positive almost everywhere conditional densities obeying iterated expectation, and feasible ex-post truthful rules with integrable charges and virtual values, revenue is expected conditional virtual surplus less all expected bottom utilities. -/
theorem revenue_identity (hf : M.Positive) (hv : Ordered a b v)
    (hw : M.FiniteMean (M.score v)) (hx : Feasible a b x) (hp : M.FiniteMean p)
    (h : EPIC a b v x p) :
    M.revenue p = M.surplus v x -
      ∑ i, ∫ r, offers v i r a * offers x i r a - offers p i r a ∂M.μ := by
  unfold revenue surplus
  rw [integral_finsetSum _ (fun i _ => hp i),
    integral_finsetSum _ (fun i _ => M.weighted_integrable hw hx i), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hip,ep⟩ := M.average i _ (hp i)
  obtain ⟨hiw,ew⟩ := M.average i _ (M.weighted_integrable hw hx i)
  rw [ep, ew, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← integral_sub hiw hip]
  apply integral_congr_ae
  filter_upwards [M.support, hf i] with r hr hpos
  have he := expected_revenue _ hpos (hv i r hr).1 (hv i r hr).2 (h i r hr)
  rw [← M.offers_score] at he
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  exact he

/-- For ex-post truthful voluntary rules with integrable charges, strictly increasing absolutely continuous own values and integrable scores from positive conditional densities satisfying iterated expectation, expected conditional virtual surplus bounds revenue. -/
theorem revenue_bound (hf : M.Positive) (hv : Ordered a b v)
    (hw : M.FiniteMean (M.score v)) (hx : Feasible a b x) (hp : M.FiniteMean p)
    (h : EPIC a b v x p) (hr : Voluntary a b v x p) : M.revenue p ≤ M.surplus v x := by
  rw [M.revenue_identity hf hv hw hx hp h]
  refine sub_le_self _ (Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ?_)
  filter_upwards [M.support] with r hbox
  exact hr i r hbox a (left_mem_Icc.mpr (M.law i r).le)

end Model
end
end Vohra.Continuous.Signal
