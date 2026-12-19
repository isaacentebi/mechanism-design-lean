module

public import Vohra.Regret.Report

@[expose] public section

/-! A one-person application of Chapter 4. A forecast is a probability of an
external event. The report affects the reward but does not change the event.
A risk-neutral forecaster maximizes the expectation under their own belief. -/

namespace Vohra.Forecast

inductive Rule where
  | brier
  | linear
  | confidence
  deriving DecidableEq, Repr

variable {K : Type*} [Field K]

/-- Points for a reported probability and a realized binary outcome. -/
def reward (rule : Rule) (r : K) (event : Bool) : K :=
  match rule with
  | .brier => 1 - (r - if event then 1 else 0)^2
  | .linear => if event then r else 1 - r
  | .confidence => r

/-- Expected reward at fixed event probability p and report r. -/
def expected (rule : Rule) (p r : K) : K :=
  p * reward rule r true + (1 - p) * reward rule r false

variable (p r : K)

/-- For a fixed binary event, the expected Brier reward equals one minus the variance
of the event indicator minus the squared difference between report and belief. -/
theorem brier_expected :
    expected .brier p r = 1 - p * (1 - p) - (r - p)^2 := by
  simp [expected, reward]
  ring

/-- With a fixed binary event, reporting r instead of belief p loses exactly
the square of the difference in expected Brier points. -/
theorem brier_loss :
    expected .brier p p - expected .brier p r = (r - p)^2 := by
  rw [brier_expected, brier_expected]
  ring

/-- For a fixed binary event of probability p, the expected linear reward
for reporting r starts at one minus p and changes by 2p − 1 per unit increase in r. -/
theorem linear_expected :
    expected .linear p r = (1 - p) + (2*p - 1)*r := by
  simp [expected, reward]
  ring

/-- For a fixed binary event, the change in expected linear points from
reporting r instead of belief p is (2p − 1) times the signed change in the report. -/
theorem linear_gain :
    expected .linear p r - expected .linear p p = (2*p - 1)*(r - p) := by
  rw [linear_expected, linear_expected]
  ring

/-- The expected confidence-only reward equals the report for any belief
about a binary event. -/
theorem confidence_expected : expected .confidence p r = r := by
  simp [expected, reward]
  ring

/-- On any binary event, raising the report above the belief by a given amount
increases the expected confidence-only reward by exactly that amount. -/
theorem confidence_gain :
    expected .confidence p r - expected .confidence p p = r - p := by
  rw [confidence_expected, confidence_expected]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A risk-neutral forecaster who can report their belief about an external binary
event earns strictly fewer expected Brier points from every different report. -/
theorem brier_strict (h : r ≠ p) :
    expected .brier p r < expected .brier p p :=
  sub_pos.mp (by rw [brier_loss]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr h))

/-- For a risk-neutral forecaster of an external binary event, changing a truthful
report increases the expected linear reward exactly when moving further up from
a belief above half or further down from a belief below half. -/
theorem linear_improves :
    expected .linear p p < expected .linear p r ↔
      (1/2 < p ∧ p < r) ∨ (p < 1/2 ∧ r < p) := by
  rw [← sub_pos, linear_gain, mul_pos_iff]
  have up : 0 < 2*p - 1 ↔ 1/2 < p := by constructor <;> intro <;> linarith
  have down : 2*p - 1 < 0 ↔ p < 1/2 := by constructor <;> intro <;> linarith
  rw [up, down, sub_pos, sub_neg]

/-- If every probability from zero to one can be reported for a fixed binary
event, a risk-neutral forecaster maximizes expected linear points by reporting
one above half, zero below half, and any allowed probability at half. -/
theorem linear_best (hr : r ∈ Set.Icc (0 : K) 1) :
    (∀ s ∈ Set.Icc (0 : K) 1, expected .linear p s ≤ expected .linear p r) ↔
      (p < 1/2 → r = 0) ∧ (1/2 < p → r = 1) := by
  simp only [linear_expected, add_le_add_iff_left]
  constructor
  · intro h
    constructor
    · intro lt
      have lo := h 0 ⟨le_rfl, zero_le_one⟩
      rw [mul_zero] at lo
      exact le_antisymm (le_of_not_gt fun pos =>
        (mul_neg_of_neg_of_pos (by linarith : 2*p - 1 < 0) pos).not_ge lo) hr.1
    · intro gt
      exact le_antisymm hr.2 (le_of_mul_le_mul_left (h 1 ⟨zero_le_one, le_rfl⟩)
        (by linarith : 0 < 2*p - 1))
  · rintro ⟨low, high⟩ s hs
    rcases lt_trichotomy p (1/2) with lt | eq | gt
    · rw [low lt]
      exact mul_le_mul_of_nonpos_left hs.1 (by linarith)
    · rw [show 2*p - 1 = 0 by linarith, zero_mul, zero_mul]
    · rw [high gt]
      exact mul_le_mul_of_nonneg_left hs.2 (by linarith)

/-- When every probability from zero to one is available, a risk-neutral
forecaster maximizes the expected confidence-only reward exactly by reporting one. -/
theorem confidence_best (hr : r ∈ Set.Icc (0 : K) 1) :
    (∀ s ∈ Set.Icc (0 : K) 1, expected .confidence p s ≤ expected .confidence p r) ↔
      r = 1 := by
  simp only [confidence_expected]
  exact ⟨fun h => le_antisymm hr.2 (h 1 ⟨zero_le_one, le_rfl⟩),
    fun h s hs => h.symm ▸ hs.2⟩

/-- For either realized outcome of a binary event, deducting the squared departure
of the report from one half from the linear reward gives the Brier reward minus a quarter. -/
theorem linear_fee (event : Bool) :
    reward .linear r event - (r - 1/2)^2 = reward .brier r event - 1/4 := by
  cases event <;> simp [reward] <;> ring

/-- With a fixed binary event and linear points less a charge equal to the squared
departure from one half, the expected loss from changing the truthful report
is the square of the change. -/
theorem linear_fee_loss :
    (expected .linear p p - (p - 1/2)^2) - (expected .linear p r - (r - 1/2)^2) =
      (r-p)^2 := by
  rw [linear_expected, linear_expected]
  ring

/-- An event controlled by the report in the example below. -/
def success (report : ℚ) : ℚ := if report = 1 then 1 else 1/2

/-- If reporting one guarantees success but any other report leaves its probability
at one half, a risk-neutral forecaster gains a quarter in expected Brier points by
announcing certainty instead of the original probability of one half. -/
theorem changed_event :
    expected .brier (success 1) 1 - expected .brier (success (1/2)) (1/2) = 1/4 := by
  decide +kernel

/-- A utility function for points between zero and one. -/
def utility (s : K) : K := 2*s - s^2

/-- The utility transformation taking a score s to 2s − s² strictly prefers
more points throughout the unit interval. -/
theorem prefers_more : StrictMonoOn utility (Set.Icc (0 : K) 1) := by
  intro x _ y hy h
  have pos := mul_pos (sub_pos.mpr h) (by linarith [hy.2] : 0 < 2 - x - y)
  unfold utility
  linarith

/-- The utility transformation taking a score s to 2s − s² strictly prefers
the mean prize to any binary lottery with distinct prizes and both probabilities positive. -/
theorem prefers_certainty (x y q : K) (hne : x ≠ y) (hq : q ∈ Set.Ioo (0 : K) 1) :
    q * utility x + (1 - q) * utility y < utility (q * x + (1 - q) * y) := by
  have pos := mul_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  unfold utility
  linarith

/-- Expected utility under the forecaster's own fixed event probability. -/
def brierUtility (p r : ℚ) : ℚ :=
  p * utility (reward .brier r true) + (1-p) * utility (reward .brier r false)

/-- With an external event of believed probability 80%, reporting 60% instead
costs 1/25 in expected Brier points but earns 23/625 more expected utility when
a realized score s is worth 2s − s². -/
theorem risk_example :
    expected .brier (4/5 : ℚ) (4/5) - expected .brier (4/5 : ℚ) (3/5) = 1/25 ∧
    brierUtility (4/5) (3/5) - brierUtility (4/5) (4/5) = 23/625 := by
  decide +kernel

end Vohra.Forecast
