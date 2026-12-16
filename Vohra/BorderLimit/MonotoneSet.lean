module

public import Vohra.BorderLimit.Hausdorff

@[expose] public section

/-! A bounded nondecreasing function is determined in L¹ to within
the largest bin mass by finitely many of its values. This makes its
L¹ class a continuous function of its pointwise values on this set. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
open scoped Topology
noncomputable section

variable (F : Law 0 1) {A B : ℝ → ℝ}

def monotoneSet : Set (Point F) := rep F '' {A | Shape A}

private def box := {A : ℝ → ℝ | Monotone A ∧ ∀ t, A t ∈ Icc (0 : ℝ) 1}

private theorem box_compact : IsCompact box := by
  have hc : IsCompact {A : ℝ → ℝ | ∀ t, A t ∈ Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  exact hc.inter_left isClosed_monotone

private theorem box_shape (h : A ∈ box) : Shape A :=
  ⟨h.1.monotoneOn _,fun t _ => h.2 t⟩

private theorem box_image : rep F '' box = monotoneSet F := by
  ext x
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨A,box_shape hA,rfl⟩
  rintro ⟨A,hA,rfl⟩
  change Shape A at hA
  refine ⟨extend A,⟨hA.extend_mono,hA.extend_bounds⟩,Eq.symm (rep_congr F (hA.integrable F) ?_)⟩
  exact F.ae_mem.mono fun _ ht => (extend_eq _ ht).symm

/-- Under any unit-interval density, mapping a nondecreasing probability schedule to L¹ is continuous on these schedules with the topology of pointwise convergence. -/
theorem continuousOn_rep : ContinuousOn (rep F) {A | Shape A} := by
  let sample (n : ℕ) (A : ℝ → ℝ) := rep F (embed (fun k : Bin n => A (low k)))
  have lim : TendstoUniformlyOn sample (rep F) atTop {A | Shape A} := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [(largest_tendsto F).eventually (gt_mem_nhds hε)] with n hn
    intro A hA
    change Shape A at hA
    unfold sample
    rw [dist_rep F (hA.integrable F) (integrable_embed F _)]
    exact (sample_error F hA n).trans_lt hn
  apply lim.continuousOn
  refine (Eventually.of_forall fun n => ?_).frequently
  have hc : Continuous (fun A : ℝ → ℝ => fun k : Bin n => A (low k)) :=
    continuous_pi fun k => continuous_apply (low k)
  exact ((embed_continuous F n).comp hc).continuousOn

/-- Under any unit-interval density the L¹ classes of nondecreasing probability schedules form a compact set, allowing jumps. -/
theorem monotoneSet_compact : IsCompact (monotoneSet F) := by
  rw [← box_image]
  exact box_compact.image_of_continuousOn ((continuousOn_rep F).mono fun _ h => box_shape h)

theorem Shape.combo (ha : Shape A) (hb : Shape B) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1) : Shape (α • A + β • B) := by
  constructor
  · intro s hs t ht hst
    exact add_le_add (mul_le_mul_of_nonneg_left (ha.mono hs ht hst) hα)
      (mul_le_mul_of_nonneg_left (hb.mono hs ht hst) hβ)
  intro t ht
  exact convex_Icc (0 : ℝ) 1 (ha.bounds t ht) (hb.bounds t ht) hα hβ h

theorem rep_combo (hi : Integrable A F.μ) (hj : Integrable B F.μ) (α β : ℝ) :
    rep F (α • A + β • B) = α • rep F A + β • rep F B := by
  have h : Integrable (α • A + β • B) F.μ := (hi.const_mul α).add (hj.const_mul β)
  apply Lp.ext
  filter_upwards [rep_ae F h, Lp.coeFn_add (α • rep F A) (β • rep F B),
    Lp.coeFn_smul α (rep F A),Lp.coeFn_smul β (rep F B),rep_ae F hi,rep_ae F hj]
    with t ht he hα hβ ha hb
  simp only [ht,he,Pi.add_apply,hα,hβ,Pi.smul_apply,ha,hb]

/-- Under any unit-interval density, the L¹ classes of nondecreasing probability schedules form a convex set. -/
theorem monotoneSet_convex : Convex ℝ (monotoneSet F) := by
  rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ α β hα hβ h
  change Shape A at ha
  change Shape B at hb
  exact ⟨_,ha.combo hb hα hβ h,rep_combo F (ha.integrable F) (hb.integrable F) α β⟩

end
end Vohra.BorderLimit
