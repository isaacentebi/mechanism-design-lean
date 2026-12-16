module

public import Vohra.Continuous.Revenue
public import Vohra.Budget.Continuous

@[expose] public section

/-! Section 6.3.1. The conjectured continuous budget allocation.
The number of bidders is positive. We take the continuous extension
of the pooled chance at a cutoff of one, including the endpoint. -/

namespace Vohra.BudgetLimit
open MeasureTheory Set
noncomputable section

abbrev Law := Vohra.Continuous.Law 0 1
abbrev unit := Icc (0:ℝ) 1

structure Regular (F : Law) : Prop where
  cont : ContinuousOn F.pdf unit
  pos : ∀ t ∈ unit, 0 < F.pdf t
  decreasing : AntitoneOn F.pdf unit
  regular : StrictMonoOn F.virtual unit

def eta (F : Law) (c : ℝ) :=
  (1 - F.cdf c)^2 / (c * F.pdf c + (1 - F.cdf c))

def score (F : Law) (c t : ℝ) := F.virtual t + eta F c / F.pdf t

def pool (F : Law) (n : ℕ) (c : ℝ) :=
  (∑ j ∈ Finset.range n, F.cdf c ^ j) / (n:ℝ)

def chance (F : Law) (n : ℕ) (r c t : ℝ) :=
  if t < r then 0 else if t < c then F.cdf t ^ (n-1) else pool F n c

def top (A : ℝ → ℝ) := A 1 - (∫ t in (0:ℝ)..1, A t)

def price (F : Law) (n : ℕ) (r c : ℝ) :=
  c * pool F n c - (∫ t in r..c, F.cdf t ^ (n-1))

def revenue (F : Law) (A : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, F.virtual t * (F.pdf t * A t)

def mass (F : Law) (A : ℝ → ℝ) (s : ℝ) := ∫ t in s..1, F.pdf t * A t

structure Feasible (F : Law) (n : ℕ) (b : ℝ) (A : ℝ → ℝ) : Prop where
  nn : ∀ t ∈ unit, 0 ≤ A t
  mono : MonotoneOn A unit
  budget : top A ≤ b
  tails : ∀ s ∈ unit, (n:ℝ) * mass F A s ≤ 1 - F.cdf s ^ n

structure Cutoffs (F : Law) (n : ℕ) (b r c : ℝ) : Prop where
  low : 0 ≤ r
  le : r ≤ c
  high : c ≤ 1
  reserve : score F c r = 0
  affordable : price F n r c ≤ b
  bind : c = 1 ∨ price F n r c = b

end
end Vohra.BudgetLimit
