module

public import Vohra.CapacityMore.Continuous

@[expose] public section

/-! Page 158. Independence of value and capacity makes the virtual
score independent of reported capacity. The capacity law may be
continuous, discrete, or mixed. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set
noncomputable section

variable {a b C Q : ℝ}

namespace Law

def product (G : Vohra.Continuous.Law a b) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ c ∂ν, c ∈ Icc 0 C) (hg : Measurable G.pdf) : Law a b C where
  capacity := ν
  probability := inferInstance
  support := hs
  conditional := fun _ => G
  measurable := hg.comp measurable_fst

/-- Pairing any bounded capacity law with a capacity-independent measurable value density gives exactly the independent product measure. -/
theorem product_joint (G : Vohra.Continuous.Law a b) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ c ∂ν, c ∈ Icc 0 C) (hg : Measurable G.pdf) :
    (product G ν hs hg).μ = G.μ.prod ν := by
  rw [Vohra.Continuous.Law.μ, prod_withDensity_left hg.ennreal_ofReal]
  rfl

/-- A nonincreasing ratio of conditional survival probability to conditional density in both coordinates gives nondecreasing virtual scores. -/
theorem regular_of_hazard (F : Law a b C)
    (h : AntitoneOn (fun t : Report =>
      (1 - (F.conditional t.2).cdf t.1) / (F.conditional t.2).pdf t.1) (domain a b C)) :
    F.Regular := fun _ hs _ ht e => sub_le_sub e.1 (h hs ht e)

end Law

/-- For independent bidders with independent value and capacity components, bounded capacities of any law and measurable value densities positive almost everywhere on a compact interval with nondecreasing virtual values, serving by the value score alone with higher capacity first at ties and charging the integral envelope is optimal for nonnegative supply and no capacity inflation. -/
theorem independent {I : Type} [Fintype I] [DecidableEq I] (hq : 0 ≤ Q)
    (G : I → Vohra.Continuous.Law a b) (ν : I → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ c ∂ν i, c ∈ Icc 0 C) (hg : ∀ i, Measurable (G i).pdf)
    (hp : ∀ i, (G i).Positive) (hr : ∀ i, MonotoneOn (G i).virtual (Icc a b)) :
    let F := fun i => Law.product (G i) (ν i) (hs i) (hg i)
    let x := auction (fun i t => (G i).virtual t.1) Q
    Optimum F Q x (charges a x) := by
  intro F x
  apply optimal F hq
  · exact fun i => Filter.Eventually.of_forall fun _ => hp i
  exact fun i _ hu _ hv e => hr i hu.1 hv.1 e.1

end
end Vohra.Capacity.Interval
