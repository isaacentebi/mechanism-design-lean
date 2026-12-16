module

public import Vohra.Rationality.Bundles

@[expose] public section

/-! Section 7.1. A fixed budget restricts the available bundles. Concavity also
restricts comparisons with mixtures of observed bundles. -/

namespace Vohra.Rationality
open Network Finset
noncomputable section

variable {I K : Type} [Fintype K]

structure QuasiDemand (p x : I → Bundle K) (B : I → ℝ) (u : Bundle K → ℝ) : Prop where
  concave : ConcaveOn ℝ (Set.Ici (0 : Bundle K)) u
  feasible : ∀ i, 0 ≤ x i ∧ spend (p i) (x i) ≤ B i
  best : ∀ i z, 0 ≤ z → spend (p i) z ≤ B i →
    u z + (B i - spend (p i) z) ≤ u (x i) + (B i - spend (p i) (x i))

def AffordableTest (p x : I → Bundle K) (B : I → ℝ) :=
  @NoNegative I (graph fun i j => spend (p i) (x j) ≤ B i) (costGap p x)

variable {p x : I → Bundle K} {B : I → ℝ} {u : Bundle K → ℝ}

theorem QuasiDemand.comparison (h : QuasiDemand p x B u) (i j : I)
    (a : spend (p i) (x j) ≤ B i) : u (x j) - u (x i) ≤ costGap p x i j := by
  unfold costGap
  linarith [h.best i _ (h.feasible j).1 a]

/-- If purchases of finitely many divisible goods maximize one concave gross utility plus
change over affordable nonnegative bundles, every cycle of switches to observed bundles
affordable at each starting budget has a nonnegative sum of cost changes measured at each
step’s starting prices. -/
theorem QuasiDemand.test (h : QuasiDemand p x B u) : AffordableTest p x B := by
  let : Quiver I := graph fun i j => spend (p i) (x j) ≤ B i
  exact Potential.noNegative (w := costGap p x) (u := fun i => u (x i))
    fun i j e => h.comparison i j e.down

/-- If purchases of finitely many divisible goods maximize one concave gross utility plus
change over affordable nonnegative bundles and two observed bundles have an affordable
weighted average at current prices with nonnegative weights of positive sum, their weighted
utility gains over the current purchase total at most their weighted cost changes at those
prices. -/
theorem QuasiDemand.mix (h : QuasiDemand p x B u) (i j k : I) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < a + b)
    (cap : a * costGap p x i j + b * costGap p x i k ≤
      (a + b) * (B i - spend (p i) (x i))) :
    a * (u (x j) - u (x i)) + b * (u (x k) - u (x i)) ≤
      a * costGap p x i j + b * costGap p x i k := by
  let r := a / (a + b)
  let t := b / (a + b)
  have hr : 0 ≤ r := div_nonneg ha ht.le
  have ht' : 0 ≤ t := div_nonneg hb ht.le
  have sum : r + t = 1 :=
    (add_div a b (a + b)).symm.trans (div_self ht.ne')
  have scale (c d : ℝ) : (a * c + b * d) / (a + b) = r * c + t * d := by
    simp only [r, t, add_div, div_mul_eq_mul_div]
  have budget : spend (p i) (r • x j + t • x k) ≤ B i := by
    rw [spend_mix]
    have q := (div_le_iff₀ ht).mpr (cap.trans_eq (mul_comm _ _))
    rw [scale] at q
    unfold costGap at q
    linarith [congrArg (fun c => c * spend (p i) (x i)) sum]
  have opt := h.best i _ (nonneg_mix (h.feasible j).1 (h.feasible k).1 hr ht') budget
  rw [spend_mix] at opt
  have conc := h.concave.2 (h.feasible j).1 (h.feasible k).1 hr ht' sum
  simp only [smul_eq_mul] at conc
  apply (div_le_div_iff_of_pos_right ht).mp
  rw [scale, scale]
  unfold costGap
  linarith [congrArg (fun c => c * spend (p i) (x i)) sum,
    congrArg (fun c => c * u (x i)) sum]

/-- If purchases of finitely many divisible goods maximize one concave gross utility plus
change over affordable nonnegative bundles, then wherever money remains the gain in gross
utility from switching to any observed bundle, even an unaffordable one, is at most the cost
change at current prices. -/
theorem QuasiDemand.slack (h : QuasiDemand p x B u) (i j : I)
    (sl : spend (p i) (x i) < B i) : u (x j) - u (x i) ≤ costGap p x i j := by
  by_cases k : spend (p i) (x j) ≤ B i
  · exact h.comparison i j k
  have ha := sub_pos.mpr sl
  have hb : 0 < costGap p x i j := sub_pos.mpr (sl.trans (lt_of_not_ge k))
  have hz : costGap p x i i = 0 := sub_self _
  have q := h.mix i j i ha.le hb.le (add_pos ha hb) (by
    rw [hz, mul_zero, add_zero]
    linarith [sq_nonneg (B i - spend (p i) (x i))])
  rw [hz, sub_self, mul_zero, add_zero, add_zero] at q
  exact (mul_le_mul_iff_right₀ ha).mp q

theorem QuasiDemand.ratio (h : QuasiDemand p x B u) (i j k : I)
    (pos : 0 < costGap p x i j) (neg : costGap p x i k < 0) :
    u (x k) - u (x i) ≤ (u (x j) - u (x i)) / costGap p x i j * costGap p x i k := by
  have t := add_pos (neg_pos.mpr neg) pos
  have q := h.mix i j k (neg_nonneg.mpr neg.le) pos.le t (by
    have := mul_nonneg t.le (sub_nonneg.mpr (h.feasible i).2)
    linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  linarith

end
end Vohra.Rationality
