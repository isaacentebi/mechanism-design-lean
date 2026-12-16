module

public import Vohra.MeasureFlow.Basic

@[expose] public section

/-! A finite measurable grouping of real reports turns the measure cuts into
finite transport cuts. The supply is the joint mass of each profile cell,
so no independence of the reports is required. -/

namespace Vohra.MeasureFlow.Cells
open MeasureTheory Finset LP
noncomputable section

variable {Ω I T : Type} [MeasurableSpace Ω]

def profile (c : ℝ → T) (f : Ω → I → ℝ) (ω : Ω) (i : I) := c (f ω i)

def supply (μ : Measure Ω) (p : Ω → T) (t : T) := μ.real (p ⁻¹' {t})

def demand (d : I → Measure ℝ) (c : ℝ → T) (k : I × T) :=
  (d k.1).real (c ⁻¹' {k.2})

def key (w : I → T) (i : I) := (i, w i)

variable [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

private def sectionOf (s : Finset (I × T)) (i : I) := univ.filter (fun t => (i,t) ∈ s)

private theorem regroup (g : I × T → ℝ) (s : Finset (I × T)) :
    ∑ k ∈ s, g k = ∑ i, ∑ t ∈ sectionOf s i, g (i,t) := by
  calc
    _ = ∑ k, if k ∈ s then g k else 0 := by rw [sum_ite_mem, univ_inter]
    _ = _ := by simp only [Fintype.sum_prod_type, sectionOf, sum_filter]

private theorem delivered_one (z : (I → T) × I → ℝ) (i : I) (t : T) :
    Transport.delivered key z (i,t) = ∑ w : I → T, if t = w i then z (w,i) else 0 := by
  unfold Transport.delivered
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single i]
  · simp [key]
  · intro j _ h
    simp [key, Ne.symm h]
  · simp

/-- In a finite transport indexed by bidder and report cell, each bidder's
deliveries to a set of cells sum to the flow from profiles reporting there. -/
theorem delivered_group (z : (I → T) × I → ℝ) (i : I) (B : Finset T) :
    ∑ w : I → T with w i ∈ B, z (w,i) =
      ∑ t ∈ B, Transport.delivered key z (i,t) := by
  simp only [delivered_one]
  rw [sum_comm (s := B), sum_filter]
  simp

variable [MeasurableSpace T] [MeasurableSingletonClass T]
  {c : ℝ → T} {f : Ω → I → ℝ} {μ : Measure Ω} {d : I → Measure ℝ}

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] [MeasurableSingletonClass T] in
theorem profile_measurable (hc : Measurable c) (hf : ∀ i, Measurable (fun ω => f ω i)) :
    Measurable (profile c f) :=
  Measurable.of_eval fun i => hc.comp (hf i)

variable [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (d i)]

/-- For measurable reports by finitely many bidders and finite target and
profile measures satisfying all measurable cuts, any finite measurable
grouping of reports admits exact nonnegative transport within each supply. -/
theorem transport (hc : Measurable c) (hf : ∀ i, Measurable (fun ω => f ω i))
    (cuts : Cuts μ f d) :
    Transport.Feasible key (supply μ (profile c f)) (demand d c) := by
  apply (Transport.feasible_iff (c := supply μ (profile c f)) (d := demand d c)
    (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)).mpr
  intro s
  let S (i : I) := c ⁻¹' (sectionOf s i : Set T)
  have cut := cuts S fun i => ((sectionOf s i).measurableSet.preimage hc)
  have request (i : I) : ∑ t ∈ sectionOf s i, demand d c (i,t) = (d i).real (S i) :=
    sum_measureReal_preimage_singleton (μ := d i) (sectionOf s i) fun t _ => (measurableSet_singleton t).preimage hc
  have reached : profile c f ⁻¹' (Transport.sources key s : Set (I → T)) =
      {ω | ∃ i, f ω i ∈ S i} := by
    ext ω
    simp [Transport.sources_iff, key, profile, S, sectionOf]
  have capacity :
      (∑ w ∈ Transport.sources key s, supply μ (profile c f) w) =
        μ.real (profile c f ⁻¹' (Transport.sources key s : Set (I → T))) :=
    sum_measureReal_preimage_singleton (μ := μ) (Transport.sources key s) fun w _ =>
      (measurableSet_singleton w).preimage (profile_measurable hc hf)
  rw [regroup, capacity, reached]
  simpa only [request] using cut

end
end Vohra.MeasureFlow.Cells
