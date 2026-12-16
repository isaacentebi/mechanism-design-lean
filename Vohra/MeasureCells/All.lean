module

public import Vohra.MeasureCells.Lottery

@[expose] public section

/-! The finite simultaneous matching step of the measurable cut theorem.
A report's cell records membership in each test, allowing arbitrary overlap. -/

namespace Vohra.MeasureFlow
open MeasureTheory Finset Cells
noncomputable section

section
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
  {f : Ω → I → ℝ} {d : I → Measure ℝ} [∀ i, IsFiniteMeasure (d i)]

/-- For finite measures satisfying the measurable cuts and finitely many
measurable reports, one lottery simultaneously matches every union of cells
from any finite measurable grouping of real reports. -/
theorem match_partition [IsFiniteMeasure μ] {T : Type} [Fintype T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (hf : ∀ i, Measurable (fun ω => f ω i)) (cuts : Cuts μ f d)
    {c : ℝ → T} (hc : Measurable c) :
    ∃ x, Lottery x ∧ ∀ i, ∀ B : Finset T, matchSet μ f d x i (c ⁻¹' (B : Set T)) := by
  classical
  obtain ⟨z, hz, eq⟩ := transport hc hf cuts
  have hp := profile_measurable hc hf
  refine ⟨_, lottery hp hz, ?_⟩
  intro i B
  have event : {ω | f ω i ∈ c ⁻¹' (B : Set T)} =
      profile c f ⁻¹' (↑(univ.filter fun w : I → T => w i ∈ B) : Set (I → T)) := by
    ext ω
    simp [profile]
  rw [matchSet, event, trace_group hp hz, delivered_group, eq]
  exact sum_measureReal_preimage_singleton (μ := d i) B fun t _ =>
    (measurableSet_singleton t).preimage hc

end

/-- For finitely many bidders with measurable real reports on any probability space and finite
nonnegative target measures, if total promises on any choice of one measurable set per bidder
never exceed the chance that some report falls in its set, one measurable lottery awarding at
most one item matches every bidder’s promises on any given finite family of measurable sets,
even if they overlap. -/
theorem match_finite {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → I → ℝ}
    {d : I → Measure ℝ} [∀ i, IsFiniteMeasure (d i)]
    (hf : ∀ i, Measurable (fun ω => f ω i)) (cuts : Cuts μ f d)
    (D : Finset (Set ℝ)) (hd : ∀ S ∈ D, MeasurableSet S) :
    ∃ x, Lottery x ∧ ∀ i, ∀ S ∈ D, matchSet μ f d x i S := by
  classical
  let c (t : ℝ) (S : D) : Bool := if t ∈ S.val then true else false
  have hc : Measurable c := Measurable.of_eval fun S =>
    Measurable.ite (p := fun t => t ∈ S.val) (hd S.val S.property)
      measurable_const measurable_const
  obtain ⟨x, hx, hmatch⟩ := match_partition hf cuts hc
  refine ⟨x, hx, ?_⟩
  intro i S hS
  let B := univ.filter (fun t : D → Bool => t ⟨S, hS⟩ = true)
  have e : c ⁻¹' (B : Set (D → Bool)) = S := by
    ext t
    simp [B, c]
  exact e ▸ hmatch i B

end
end Vohra.MeasureFlow
