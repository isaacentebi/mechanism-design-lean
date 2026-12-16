module

public import Vohra.Capacity.Auction

@[expose] public section

/-! Page 150. A rival mechanism might physically deliver more units
than the reported capacity. Compare expected values of the actual
deliveries before taking interim means. -/

namespace Vohra.Capacity
open Optimal Function Finset
noncomputable section

variable {I : Type} {r k : ℕ} [Fintype I] [DecidableEq I]
  {Q : ℝ} {x p : Rule I (Bid r k)} {F : Prior I (Bid r k)}

def clip (x : Rule I (Bid r k)) : Rule I (Bid r k) :=
  fun b i => min (x b i) (level (b i).2)

omit [Fintype I] in
theorem clip_offer (x : Rule I (Bid r k)) (i : I) (b : I → Bid r k) (t : Bid r k) :
    offers (clip x) i b t = min (offers x i b t) (level t.2) := by
  simp [offers, clip]

theorem clip_payoff (F : Prior I (Bid r k)) (x p : Rule I (Bid r k)) (i : I)
    (t s : Bid r k) : payoff F (clip x) p i t s ≤ payoff F x p i t s := by
  apply sum_le_sum
  intro b _
  rw [clip_offer]
  apply mul_le_mul_of_nonneg_left _ (F.prob_pos b).le
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (min_le_min (min_le_left _ _) le_rfl) (level_pos _).le) le_rfl

theorem clip_true (F : Prior I (Bid r k)) (x p : Rule I (Bid r k)) (i : I) (t : Bid r k) :
    payoff F (clip x) p i t t = payoff F x p i t t := by
  simp only [payoff, clip_offer, value, min_assoc, min_self]

/-- For nonnegative deliveries within supply, truncating each delivery at reported capacity preserves charges and honest utilities, weakly reduces the payoff to every lie and preserves Bayesian truthfulness and voluntary participation. -/
theorem clip_implements (hs : ∀ b, (∀ i, 0 ≤ x b i) ∧ ∑ i, x b i ≤ Q)
    (ht : ∀ i t s, s.2 ≤ t.2 → payoff F x p i t s ≤ payoff F x p i t t)
    (hr : ∀ i t, 0 ≤ payoff F x p i t t) :
    Feasible Q (clip x) ∧ BIC F (clip x) p ∧ InterimIR F (clip x) p := by
  have hf : Feasible Q (clip x) := fun b =>
    ⟨fun i => ⟨le_min ((hs b).1 i) (level_pos _).le, min_le_right _ _⟩,
      (sum_le_sum (fun _ _ => min_le_left _ _)).trans (hs b).2⟩
  refine ⟨hf, (interim_iff hf).mpr ⟨?_,?_⟩⟩
  · intro i t s h
    rw [clip_true]
    exact (clip_payoff F x p i t s).trans (ht i t s h)
  intro i t
  rw [clip_true]
  exact hr i t

/-- Under the hypotheses of 6.5.11, the optimum also beats Bayesian truthful and voluntary rules that can assign more than reported capacity, provided actual quantities are nonnegative and respect supply. -/
theorem Optimum.with_excess (h : Optimum F Q x p) (y z : Rule I (Bid r k))
    (hs : ∀ b, (∀ i, 0 ≤ y b i) ∧ ∑ i, y b i ≤ Q)
    (ht : ∀ i t s, s.2 ≤ t.2 → payoff F y z i t s ≤ payoff F y z i t t)
    (hr : ∀ i t, 0 ≤ payoff F y z i t t) : F.expected z ≤ F.expected p := by
  obtain ⟨hf,hb,hi⟩ := clip_implements hs ht hr
  exact h.best _ _ hf hb hi

end
end Vohra.Capacity
