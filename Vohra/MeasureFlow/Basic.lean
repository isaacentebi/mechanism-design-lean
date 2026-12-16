module

public import Vohra.Continuous.Border
public import Vohra.LP.Transport

@[expose] public section

/-! A one-object version of the cut condition with a probability space
of profiles and real-valued reports. The reports may be correlated. -/

namespace Vohra.MeasureFlow
open MeasureTheory Set
noncomputable section

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]

/-- Every finite family of bidders' measurable target sets asks for at most
the probability of at least one of the corresponding reports occurring. -/
def Cuts (μ : Measure Ω) (f : Ω → I → ℝ) (d : I → Measure ℝ) : Prop :=
  ∀ S : I → Set ℝ, (∀ i, MeasurableSet (S i)) →
    (∑ i, (d i).real (S i)) ≤ μ.real {ω | ∃ i, f ω i ∈ S i}

structure Lottery (x : Ω → I → ℝ) : Prop where
  meas : ∀ i, Measurable (fun ω => x ω i)
  nn : ∀ ω i, 0 ≤ x ω i
  cap : ∀ ω, ∑ i, x ω i ≤ 1

def trace (μ : Measure Ω) (x : Ω → I → ℝ) (i : I) (B : Set Ω) : ℝ :=
  ∫ ω in B, x ω i ∂μ

structure Division (μ : Measure Ω) (y : I → Set Ω → ℝ) : Prop where
  nn : ∀ i B, MeasurableSet B → 0 ≤ y i B
  cap : ∀ B, MeasurableSet B → ∑ i, y i B ≤ μ.real B
  add : ∀ i B C, MeasurableSet B → MeasurableSet C → Disjoint B C →
    y i (B ∪ C) = y i B + y i C

def matchSet (μ : Measure Ω) (f : Ω → I → ℝ) (d : I → Measure ℝ)
    (x : Ω → I → ℝ) (i : I) (S : Set ℝ) : Prop :=
  trace μ x i {ω | f ω i ∈ S} = (d i).real S

def Implements (μ : Measure Ω) (f : Ω → I → ℝ) (d : I → Measure ℝ) : Prop :=
  ∃ x, Lottery x ∧ ∀ i S, MeasurableSet S → matchSet μ f d x i S

end
end Vohra.MeasureFlow
