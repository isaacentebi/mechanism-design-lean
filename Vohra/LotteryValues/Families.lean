module

public import Vohra.LotteryValues.Interim

@[expose] public section

/-! Two ways to order lotteries. Values linear in a transformed quantity
allow arbitrary lotteries. For more general values we can instead order a
family of lotteries and verify increasing differences after averaging. -/

namespace Vohra.LotteryValues
open IC Optimal Finset
noncomputable section

variable {T A S Q : Type} [Fintype S] [LinearOrder T]
variable {μ : S → ℝ} {v : T → Q → ℝ} {θ : T → ℝ}

/-- For ordered private types with value θ(t)g(q) + b(q) + c(t) and strictly increasing θ, averaging
any report lotteries with common finite state weights gives strict increasing differences in type
and the weighted mean of g(q) after removing a report term common to all types. -/
theorem indexed_transform (μ : S → ℝ) (hθ : StrictMono θ) (g b : Q → ℝ) (c : T → ℝ)
    (x : T → S → Q) :
    Indexed (interim μ (gross (fun t q => θ t * g q + b q + c t) x)) (mean μ g x) := by
  refine ⟨fun t y => θ t * y + ∑ s, μ s * c t, mean μ b x, ?_, ?_⟩
  · intro i j ij y z yz
    linarith [linear_increasing (hθ ij) yz]
  · intro t r
    simp only [interim, gross, mean, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    ring

/-- When ordered private types maximize expected θ(t)g(q) minus payment, θ is strictly increasing
and all types share the same finite state probabilities, unrestricted contingent charges can make
honesty optimal exactly when the mean of g(q) never falls with type. -/
theorem transformed_iff (nn : ∀ s, 0 ≤ μ s) (one : ∑ s, μ s = 1)
    (hθ : StrictMono θ) (g : Q → ℝ) (x : T → S → Q) :
    (∃ P, Bayesian μ (gross (fun t q => θ t * g q) x) P) ↔ Monotone (mean μ g x) := by
  simpa only [add_zero] using
    (indexed_transform μ hθ g (fun _ => 0) (fun _ => 0) x).bayesian_iff nn one

/-- With nonnegative state weights and values nondecreasing in type at each outcome, all expected type increments at a fixed report are nonnegative. -/
theorem increments [Fintype T] (nn : ∀ s, 0 ≤ μ s) (hv : ∀ q, Monotone (fun t => v t q))
    (x : T → S → Q) (t : T) :
    interim μ (gross v x) t t ≤ interim μ (gross v x) (nextType t) t :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hv (x t s) (le_next t)) (nn s)

variable [LinearOrder A] {L : A → S → Q}

/-- When expected values have strict increasing differences in the label of an ordered lottery family, each report can be indexed by its chosen label. -/
theorem indexed_family (hd : IncreasingDifferences (fun t => mean μ (v t) L)) (a : T → A) :
    Indexed (interim μ (gross v (L ∘ a))) a :=
  ⟨fun t => mean μ (v t) L, fun _ => 0, hd, fun _ _ => (add_zero _).symm⟩

variable [LinearOrder Q]

/-- On a common state space, a larger label never lowers the quantity on
the support and raises it at some state of positive mass. -/
def Coupled (μ : S → ℝ) (L : A → S → Q) : Prop :=
  (∀ s, 0 < μ s → Monotone (fun a => L a s)) ∧
  ∀ ⦃a b⦄, a < b → ∃ s, 0 < μ s ∧ L a s < L b s

/-- For nonnegative finite state weights, a strictly ordered coupling strictly raises the expectation of every strictly increasing quantity statistic. -/
theorem Coupled.strict_mean (h : Coupled μ L) (nn : ∀ s, 0 ≤ μ s)
    {g : Q → ℝ} (hg : StrictMono g) : StrictMono (mean μ g L) := by
  intro a b ab
  obtain ⟨s, hs, lt⟩ := h.2 ab
  unfold mean
  refine sum_lt_sum ?_ ⟨s, mem_univ _, mul_lt_mul_of_pos_left (hg lt) hs⟩
  intro t _
  rcases (nn t).eq_or_lt with ht | ht
  · simp [← ht]
  exact mul_le_mul_of_nonneg_left (hg.monotone (h.1 t ht ab.le)) ht.le

/-- Strict increasing differences in realized quantities pass to expected values under a strictly ordered coupling with nonnegative finite state weights. -/
theorem Coupled.increasing (h : Coupled μ L) (nn : ∀ s, 0 ≤ μ s)
    (hv : IncreasingDifferences v) : IncreasingDifferences (fun t => mean μ (v t) L) := by
  intro i j ij a b ab
  have hd : StrictMono (fun q => v j q - v i q) := by
    intro x y xy
    linarith [hv ij xy]
  have k := h.strict_mean nn hd ab
  simp only [mean, mul_sub, sum_sub_distrib] at k ⊢
  linarith

/-- If ordered private types maximize expected value minus payment, higher types value every
quantity increase strictly more and higher lottery labels never lower quantity on the common finite
distribution’s support and raise it with positive probability, then for any strictly increasing g,
unrestricted contingent charges can make honesty optimal exactly when the mean of g(q) never falls
with type. -/
theorem Coupled.bayesian_iff (h : Coupled μ L) (nn : ∀ s, 0 ≤ μ s)
    (one : ∑ s, μ s = 1) (hv : IncreasingDifferences v) (a : T → A)
    {g : Q → ℝ} (hg : StrictMono g) :
    (∃ P, Bayesian μ (gross v (L ∘ a)) P) ↔ Monotone (mean μ g (L ∘ a)) := by
  rw [(indexed_family (h.increasing nn hv) a).bayesian_iff nn one]
  have hs := h.strict_mean nn hg
  exact ⟨fun hm => hs.monotone.comp hm, fun hm _ _ le => hs.le_iff_le.mp (hm le)⟩

end
end Vohra.LotteryValues
