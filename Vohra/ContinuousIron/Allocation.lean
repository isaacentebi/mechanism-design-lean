module

public import Vohra.ContinuousIron.Projection

@[expose] public section

/-! The seller can withhold the object.  Keep only strictly positive
ironed scores so a zero pool receives nothing and equality applies. -/

namespace Vohra.ContinuousIron
open MeasureTheory Set Function Vohra.Continuous
open Vohra.Optimal (Rule offers share award winners)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] [DecidableEq I]

def positive (s : ℝ) : ℝ := if 0 < s then s else -1

theorem positive_mono : Monotone positive := by
  intro s t le
  unfold positive
  split_ifs <;> linarith

/-- Withhold at zero and divide equally between bidders tied at the
highest strictly positive score. -/
def sale (w : I → ℝ → ℝ) : Rule I ℝ := award fun i => positive ∘ w i

/-- At every profile of nonnegative scores, sharing the top strictly
positive score maximizes the weighted sum among all one-item lotteries. -/
theorem sale_best (w : I → ℝ → ℝ) (hw : ∀ i, Score (w i)) (r : I → ℝ)
    (y : I → ℝ) (nn : ∀ i, 0 ≤ y i) (cap : ∑ i, y i ≤ 1) :
    ∑ i, w i (r i) * y i ≤ ∑ i, w i (r i) * sale w r i := by
  let s := fun i => w i (r i)
  by_cases h : ∃ k, 0 < s k
  · obtain ⟨k,hk⟩ := h
    have e : winners (positive ∘ s) = winners s := by
      ext i
      simp only [Optimal.mem_winners,comp_apply]
      constructor
      · rintro ⟨hi,hm⟩
        have hp : 0 < s i := by
          by_contra hn
          norm_num [positive, hn] at hi
        refine ⟨hp.le, fun j => ?_⟩
        by_cases hj : 0 < s j
        · simpa only [positive,ite_eq_left hp,ite_eq_left hj] using hm j
        exact (le_of_not_gt hj).trans hp.le
      rintro ⟨_,hm⟩
      have hp := hk.trans_le (hm k)
      exact ⟨by simp [positive,hp,hp.le],fun j => positive_mono (hm j)⟩
    have he : sale w r = share s := by
      change share (positive ∘ s) = _
      funext i
      simp only [share,e]
    rw [he]
    exact Optimal.share_best s y nn cap
  push Not at h
  have zero (i : I) : w i (r i) = 0 := (h i).antisymm ((hw i).nn _)
  simp [zero]

variable {w : I → ℝ → ℝ}

/-- For finitely many bidders with bounded nonnegative nondecreasing scores, splitting the item
among those tied for the highest strictly positive score makes each bidder’s winning chance
nondecreasing in their own report with all other reports fixed. -/
theorem sale_mono (hw : ∀ i, Score (w i)) : Optimal.MonotoneRule (sale w) :=
  Optimal.award_monotone fun i => positive_mono.comp (hw i).mono

/-- For finitely many bidders with bounded nonnegative nondecreasing scores, splitting the item
among those tied for the highest strictly positive score gives measurable nonnegative shares
totaling at most one on any report interval. -/
theorem sale_feasible (hw : ∀ i, Score (w i)) : Feasible a b (sale w) :=
  share_feasible (s := fun r i => positive (w i (r i)))
    (fun i => (positive_mono.comp (hw i).mono).measurable.comp (measurable_pi_apply i))

/-- The expected allocation treats equal scores alike and gives zero
to a bidder with zero score, including at reports of probability zero. -/
theorem sale_pooled (F : I → Law a b) (w : I → ℝ → ℝ) (i : I) :
    Pooled (w i) (interim F (sale w) i) := by
  constructor
  · intro s t e
    exact integral_congr_ae (Filter.Eventually.of_forall fun r =>
      Optimal.award_equal (fun j => positive ∘ w j) i r (congrArg positive e))
  intro t ht
  have none (r : I → ℝ) : offers (sale w) i r t = 0 := by
    have hi : i ∉ winners (fun j => positive (w j (update r i t j))) := by
      intro hi
      have hn := (Optimal.mem_winners.mp hi).1
      norm_num [ht,positive] at hn
    exact ite_eq_right hi
  simp [interim,none]

end
end Vohra.ContinuousIron
