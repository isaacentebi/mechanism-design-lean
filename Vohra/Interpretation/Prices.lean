module

public import Vohra.Correlated.Example13

@[expose] public section

/-! Interpretation of Example 13. Only the bill for reporting two changes.
At a tie, all values and payments are expectations over the fair draw. -/

namespace Vohra.Interpretation
open IC Correlated.Example13
noncomputable section

def shifted (d : ℝ) (r s : T) : ℝ :=
  charge r s + (if r = 2 ∧ s = 1 then d else if r = 2 ∧ s = 2 then -d else 0)

def rivalLaw (q : ℝ) : T → ℝ := ![0, q, 1 - q]

def net (d : ℝ) (t r s : T) := gross t r s - shifted d r s

def meanNet (d q : ℝ) (t r : T) := q * net d t r 1 + (1 - q) * net d t r 2

/-- If the rival is equally likely to bid one or two, adding any amount to a high bid's bill
against one and subtracting it against two leaves every average bill in Example 13 unchanged. -/
theorem averages (d : ℝ) : expectedPay law (shifted d) = price := by
  funext r
  fin_cases r <;> norm_num [shifted, charge, expectedPay, law, price, Fin.sum_univ_three]
  ring

/-- With independent fair values one and two, a free average exit and the higher bid winning
with fair positive ties, any bills averaging to the printed prices make honesty optimal for
expected value minus payment, give nonnegative interim payoffs and earn 3/4 per truthful bidder. -/
theorem average_suffices {P : T → T → ℝ} (h : expectedPay law P = price) :
    Bayesian law gross P ∧ IR U (expectedPay law P) ∧ perBidder (expectedPay law P) = 3/4 := by
  rw [bayesian_interim, h]
  exact ⟨truthful.1, truthful.2.1, numbers.2.2.1⟩

/-- With a rival equally likely to bid one or two, collecting the printed price whatever the
rival bids reproduces the same average bill for each report. -/
theorem flat_averages : expectedPay law (fun r _ => price r) = price := by
  funext r
  norm_num [expectedPay, law, Fin.sum_univ_three]
  ring

/-- In Example 13, shifting between zero and half a unit of the high bid's bill from ties
to outright wins leaves every truthful value minus payment nonnegative against every rival
report, averaging over any tie lottery. -/
theorem every_state_ir {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1/2)) :
    ∀ s, IR (fun t r => gross t r s) (fun r => shifted d r s) := by
  intro s t
  rcases hd with ⟨h0,h1⟩
  fin_cases t <;> fin_cases s <;> norm_num [shifted, charge, gross, share, Fin.lt_def] <;> linarith

/-- With the shifted bills in Example 13, a bidder worth two gains exactly the shift by
bidding one against one and loses that amount by bidding one against two. -/
theorem switch (d : ℝ) :
    net d 2 1 1 - net d 2 2 1 = d ∧ net d 2 1 2 - net d 2 2 2 = -d := by
  norm_num [net, shifted, charge, gross, share, Fin.lt_def]
  ring

/-- For value minus payment and fair positive ties in Example 13, honesty maximizes payoff
against every rival report under the shifted bills exactly when the shift is zero. -/
theorem all_reports_iff (d : ℝ) :
    (∀ s, Honest (fun t r => gross t r s) (fun r => shifted d r s)) ↔ d = 0 := by
  constructor
  · intro h
    have h1 : net d 2 1 1 ≤ net d 2 2 1 := h 1 2 1
    have h2 : net d 2 1 2 ≤ net d 2 2 2 := h 2 2 1
    linarith [(switch d).1,(switch d).2]
  · rintro rfl
    simpa [shifted] using implementation.2.2.2.1

/-- Under Example 13's shifted bills, weighting bids one and two by q and 1 − q gives a
bidder worth two a gain of d(2q − 1) from reporting one instead of two. -/
theorem switch_mean (d q : ℝ) : meanNet d q 2 1 - meanNet d q 2 2 = d * (2*q - 1) := by
  unfold meanNet
  linear_combination q * (switch d).1 + (1 - q) * (switch d).2

private theorem low_best {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) (1/2)) {t : T}
    (ht : t ≠ 2) (s r : T) : net d t r s ≤ net d t t s := by
  rcases hd with ⟨h0,h1⟩
  fin_cases t <;> norm_num at ht <;> fin_cases r <;> fin_cases s <;>
    norm_num [net, shifted, charge, gross, share, Fin.lt_def] <;> linarith

/-- With a shift from zero to one half in Example 13, the only report change that can
strictly increase value minus payment against a fixed rival bid is from two to one. -/
theorem only_switch {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1/2)) (s t r : T)
    (h : net d t t s < net d t r s) : t = 2 ∧ r = 1 := by
  have ht : t = 2 := by
    by_contra ht
    exact h.not_ge (low_best hd ht s r)
  refine ⟨ht, ?_⟩
  subst t
  fin_cases r
  · have hh : 0 ≤ net d 2 2 s := every_state_ir hd s 2
    have he : net d 2 0 s = 0 := by fin_cases s <;> norm_num [net, gross, share, shifted, charge]
    exact (h.not_ge (he.le.trans hh)).elim
  · rfl
  · exact (lt_irrefl _ h).elim

/-- In Example 13 with a shift between zero and one half, honesty maximizes expected
value minus payment for every type facing rival bids one and two with probabilities q and
1 − q exactly when the shift is zero or q is at most one half. -/
theorem conditional_iff {d q : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1/2))
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Bayesian (rivalLaw q) gross (shifted d) ↔ d = 0 ∨ q ≤ 1/2 := by
  have he : Bayesian (rivalLaw q) gross (shifted d) ↔ ∀ t r, meanNet d q t r ≤ meanNet d q t t := by
    simp [Bayesian, rivalLaw, Fin.sum_univ_three, meanNet, net]
  rw [he]
  constructor
  · intro h
    by_cases hz : d = 0
    · exact Or.inl hz
    right
    by_contra! hq'
    have hp : 0 < d * (2*q - 1) := mul_pos (lt_of_le_of_ne hd.1 (Ne.symm hz)) (by linarith)
    linarith [h 2 1,switch_mean d q]
  · intro h t r
    by_cases htr : t = 2 ∧ r = 1
    · obtain ⟨rfl,rfl⟩ := htr
      apply sub_nonpos.mp
      rw [switch_mean]
      rcases h with h|h
      · simp [h]
      · exact mul_nonpos_of_nonneg_of_nonpos hd.1 (by linarith)
    have hle (s : T) : net d t r s ≤ net d t t s := le_of_not_gt fun h' => htr (only_switch hd s t r h')
    exact add_le_add (mul_le_mul_of_nonneg_left (hle 1) hq.1)
      (mul_le_mul_of_nonneg_left (hle 2) (sub_nonneg.mpr hq.2))

end
end Vohra.Interpretation
