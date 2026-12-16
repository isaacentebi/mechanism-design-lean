module

public import Vohra.MeasureCells.All
public import Vohra.MeasureDensity.All

@[expose] public section

/-! Compactness in coordinates indexed by all profile events.
Each coordinate tracks the expected share contributed on an event.
The constraints of additivity and feasibility are closed because they
compare only finitely many coordinates at a time. -/

namespace Vohra.MeasureFlow
open MeasureTheory Set
noncomputable section

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : Ω → I → ℝ} {f : Ω → I → ℝ}
    {d : I → Measure ℝ} [∀ i, IsFiniteMeasure (d i)]

theorem Lottery.le_one (hx : Lottery x) (ω : Ω) (i : I) : x ω i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => hx.nn ω j) (Finset.mem_univ i)).trans (hx.cap ω)

theorem Lottery.integrable (hx : Lottery x) (μ : Measure Ω) [IsFiniteMeasure μ] (i : I) :
    Integrable (fun ω => x ω i) μ := by
  refine .of_bound (hx.meas i).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (hx.nn ω i)]
  exact hx.le_one ω i

theorem Lottery.cap_on (hx : Lottery x) (B : Set Ω) : ∑ i, trace μ x i B ≤ μ.real B := by
  have int (i : I) (_ : i ∈ Finset.univ) := hx.integrable (μ.restrict B) i
  unfold trace
  rw [← integral_finsetSum _ int]
  have h := integral_mono (integrable_finsetSum _ int) (integrable_const (1:ℝ))
    (show (fun ω => ∑ i, x ω i) ≤ (fun _ => 1) from hx.cap)
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

theorem Lottery.division (hx : Lottery x) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Division μ (trace μ x) := by
  refine ⟨fun i _ _ => integral_nonneg (fun ω => hx.nn ω i),fun B _ => hx.cap_on B,?_⟩
  intro i B C _ hc dis
  exact setIntegral_union dis hc (hx.integrable μ i).integrableOn (hx.integrable μ i).integrableOn

def receipts (μ : Measure Ω) (I : Type) [Fintype I] : Set (I → Set Ω → ℝ) :=
  {y | ∃ x, Lottery x ∧ trace μ x = y}

/-- For finitely many bidders on a probability space, the set of arrays recording each bidder’s
integrated share on every profile set under feasible measurable lotteries has compact closure
in the product topology. -/
theorem compact (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Type) [Fintype I] :
    IsCompact (closure (receipts μ I)) := by
  have hc : IsCompact {y : I → Set Ω → ℝ | ∀ i B, y i B ∈ Icc 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  apply hc.closure_of_subset
  rintro _ ⟨x,hx,rfl⟩ i B
  have n (j : I) : 0 ≤ trace μ x j B := integral_nonneg (fun ω => hx.nn ω j)
  exact ⟨n i, ((Finset.single_le_sum (fun j _ => n j) (Finset.mem_univ i)).trans
    (hx.cap_on B)).trans measureReal_le_one⟩

omit [MeasurableSpace Ω] [Fintype I] in
private theorem coord (i : I) (B : Set Ω) : Continuous (fun y : I → Set Ω → ℝ => y i B) :=
  (continuous_apply B).comp (continuous_apply i)

/-- For finitely many bidders on a probability space, every array in the closure of lottery
receipts is nonnegative and finitely additive on measurable events, with total receipts on
each event at most its probability. -/
theorem division_of_mem {y : I → Set Ω → ℝ} (hy : y ∈ closure (receipts μ I)) :
    Division μ y := by
  constructor
  · intro i B hb
    refine closure_minimal ?_ (isClosed_le (continuous_const (y := (0:ℝ))) (coord i B)) hy
    rintro _ ⟨x,hx,rfl⟩
    exact (hx.division μ).nn i B hb
  · intro B hb
    have hc : Continuous (fun z : I → Set Ω → ℝ => ∑ i, z i B) :=
      continuous_finsetSum _ fun i _ => coord i B
    refine closure_minimal ?_ (isClosed_le hc (continuous_const (y := μ.real B))) hy
    rintro _ ⟨x,hx,rfl⟩
    exact (hx.division μ).cap B hb
  · intro i B C hb hc dis
    refine closure_minimal ?_ (isClosed_eq (coord i (B ∪ C)) ((coord i B).add (coord i C))) hy
    rintro _ ⟨x,hx,rfl⟩
    exact (hx.division μ).add i B C hb hc dis

/-- For finitely many bidders with measurable real reports on a common
probability space and finite target measures, the cut bounds give one
division of the supply matching every measurable test simultaneously. -/
theorem match_all (hf : ∀ i, Measurable (fun ω => f ω i)) (cuts : Cuts μ f d) :
    ∃ y, Division μ y ∧ ∀ i S, MeasurableSet S → y i {ω | f ω i ∈ S} = (d i).real S := by
  classical
  let Test := {S : Set ℝ // MeasurableSet S}
  let T (s : Test) : Set (I → Set Ω → ℝ) :=
    {y | ∀ i, y i {ω | f ω i ∈ s.val} = (d i).real s.val}
  have closed (s : Test) : IsClosed (T s) := by
    unfold T
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (coord i _) continuous_const
  have hits (D : Finset Test) : (closure (receipts μ I) ∩ ⋂ s ∈ D, T s).Nonempty := by
    have meas : ∀ S ∈ D.image Subtype.val, MeasurableSet S := by
      intro S hs
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hs
      exact s.property
    obtain ⟨x,hx,he⟩ := match_finite hf cuts _ meas
    refine ⟨trace μ x, subset_closure ⟨x,hx,rfl⟩,mem_iInter₂.mpr ?_⟩
    intro s hs i
    exact he i s.val (Finset.mem_image_of_mem _ hs)
  obtain ⟨y,hy,hits⟩ := (compact μ I).inter_iInter_nonempty T closed hits
  exact ⟨y,division_of_mem hy,fun i S hs => (mem_iInter.mp hits ⟨S,hs⟩) i⟩

/-- For a single divisible item or random assignment and finitely many
measurable real reports with any joint probability law, the cut bounds
on finite target measures suffice for a feasible measurable lottery
realizing those targets on every measurable report event. -/
theorem Cuts.implements (h : Cuts μ f d) (hf : ∀ i, Measurable (fun ω => f ω i)) :
    Implements μ f d := by
  obtain ⟨y,hy,matchY⟩ := match_all hf h
  obtain ⟨x,hx,matchX⟩ := hy.density
  exact ⟨x,hx,fun i S hs => (matchX i _ (hf i hs)).trans (matchY i S hs)⟩

end
end Vohra.MeasureFlow

namespace Vohra.MeasureFlow
open MeasureTheory Set

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → I → ℝ} {d : I → Measure ℝ}

/-- The event bounds are also necessary because only bidders whose
report hits their test set contribute to the sum, and together they
cannot receive more than the one available item. -/
theorem Implements.cuts (h : Implements μ f d) :
    Cuts μ f d := by
  obtain ⟨x,hx,he⟩ := h
  intro S hs
  let B (i : I) := {ω | f ω i ∈ S i}
  let U := ⋃ i, B i
  have eq : U = {ω | ∃ i, f ω i ∈ S i} := by ext; simp [U,B]
  rw [← eq]
  apply le_trans _ (hx.cap_on (μ := μ) U)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← he i _ (hs i)]
  exact setIntegral_mono_set (hx.integrable μ i).integrableOn
    (Filter.Eventually.of_forall fun ω => hx.nn ω i)
    (Filter.Eventually.of_forall (show B i ⊆ U from subset_iUnion B i))

/-- For finitely many bidders with measurable real reports on any probability space and finite
nonnegative target measures, a measurable lottery awarding at most one item matches every
bidder’s target on every measurable report set exactly when, for any choice of one such set per
bidder, total promises never exceed the probability that at least one report falls in its set. -/
theorem transport_iff [∀ i, IsFiniteMeasure (d i)] (hf : ∀ i, Measurable (fun ω => f ω i)) :
    Implements μ f d ↔ Cuts μ f d :=
  ⟨fun h => h.cuts,fun h => h.implements hf⟩

end Vohra.MeasureFlow
