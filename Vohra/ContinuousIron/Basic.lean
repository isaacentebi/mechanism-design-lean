module

public import Vohra.Continuous.Auction

@[expose] public section

/-! Continuous ironing in section 6.2.7.  The virtual value can be
unbounded below even on a compact type interval. Dropping its squared
term from the projection objective leaves only integrable functions. -/

namespace Vohra.ContinuousIron
open MeasureTheory Set
noncomputable section

/-- A nonnegative, bounded, nondecreasing score on the real line. -/
structure Score (q : ℝ → ℝ) : Prop where
  mono : Monotone q
  nn : ∀ t, 0 ≤ q t
  bound : ∃ K : ℝ, ∀ t, q t ≤ K

def loss (μ : Measure ℝ) (v w : ℝ → ℝ) : ℝ :=
  ∫ t, (w t)^2 - 2 * v t * w t ∂μ

structure Projection (μ : Measure ℝ) (v w : ℝ → ℝ) : Prop where
  score : Score w
  minimal : ∀ z, Score z → loss μ v w ≤ loss μ v z

def residual (μ : Measure ℝ) (v w q : ℝ → ℝ) : ℝ :=
  ∫ t, (v t - w t) * q t ∂μ

def Above (μ : Measure ℝ) (v w : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (∫ t in {t | c < w t}, (v t - w t) ∂μ) = 0

/-- Allocation treats equal scores alike and never serves a zero score. -/
def Pooled (w q : ℝ → ℝ) : Prop :=
  (∀ s t, w s = w t → q s = q t) ∧ (∀ t, w t = 0 → q t = 0)

structure Ironed (μ : Measure ℝ) (v w : ℝ → ℝ) : Prop where
  score : Score w
  upper : ∀ q, Score q → residual μ v w q ≤ 0
  pools : ∀ q, Score q → Pooled w q → residual μ v w q = 0

end
end Vohra.ContinuousIron
