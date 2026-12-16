module

public import Vohra.IC.Envelope

@[expose] public section

/-! Section 6.2.7.  Distances in the type graph are infima over finite
walks, even when no such walk attains the infimum. -/

namespace Vohra.Continuous
open Set IC Network
attribute [local instance] Network.complete
noncomputable section

variable {S : Set ℝ} {q p : ℝ → ℝ}

def weight (S : Set ℝ) (q : ℝ → ℝ) (s t : S) : ℝ := t.val * (q t.val - q s.val)

private theorem honest_potential (h : HonestOn S q p) :
    Potential (weight S q) (fun t => p t.val) := by
  intro s t _
  unfold weight
  linarith [h t.val t.property s.val s.property]

/-- On any real interval where truthful reporting maximizes type times quantity minus payment,
the price change between two reports is the greatest lower bound on finite path costs when each
step costs the destination type times the change in quantity. -/
theorem payment_distance (hS : OrdConnected S) (h : HonestOn S q p) (s t : S) :
    IsGLB (lengths (weight S q) s t) (p t.val - p s.val) := by
  classical
  have hn := (honest_potential h).noNegative
  have hd := hn.dist_potential (connected_complete S) s
  let d (x : ℝ) := if hx : x ∈ S then Network.dist (weight S q) s ⟨x,hx⟩ else 0
  have hd' : HonestOn S q d := by
    intro x hx y hy
    simp only [d, dite_eq_left hx, dite_eq_left hy]
    have hb := hd (i := ⟨y,hy⟩) (j := ⟨x,hx⟩) ()
    simp only [weight] at hb
    linarith
  have he := interval_unique hS h hd' s.property t.property
  simp only [d, dite_eq_left s.property, dite_eq_left t.property, Subtype.coe_eta,
    Network.dist_self hn] at he
  rw [show p t.val - p s.val = Network.dist (weight S q) s t by linarith]
  exact isGLB_csInf (lengths_nonempty (connected_complete S s t) _)
    (hn.bdd (.cons .nil ()))

/-- For nondecreasing quantity on a real interval, the change in gross value minus the integral of quantity is the infimum of the finite incentive-path costs between the two reports. -/
theorem envelope_distance (hS : OrdConnected S) (hq : MonotoneOn q S) (s t : S) :
    IsGLB (lengths (weight S q) s t)
      (t.val * q t.val - (∫ x in s.val..t.val, q x) - s.val * q s.val) := by
  simpa only [envelope, intervalIntegral.integral_same, sub_zero] using
    payment_distance hS (envelope_honest hS s.property hq 0) s t

private theorem quadratic_honest (S : Set ℝ) :
    HonestOn S id (fun t => t ^ 2 / 2) := by
  intro t _ s _
  dsimp
  nlinarith [sq_nonneg (t - s)]

private theorem strict_cost {s t : S} (r : Route s t) (hne : s ≠ t) :
    t.val ^ 2 / 2 - s.val ^ 2 / 2 < cost (weight S id) r := by
  induction r with
  | nil => exact (hne rfl).elim
  | @cons u v r e ih =>
    rw [cost_cons]
    by_cases he : u = v
    · subst v
      simpa [weight] using ih hne
    have hu : u.val ≠ v.val := fun h => he (Subtype.ext h)
    have h := (honest_potential (quadratic_honest S)).bound r
    simp only [weight, id] at h ⊢
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hu)]

/-- When quantity equals type on a real interval and each step costs the destination type times
the change in quantity, the greatest lower bound on path costs between distinct reports is half
the change in squared type and no finite path attains it. -/
theorem no_shortest_walk (hS : OrdConnected S) (s t : S) (hne : s ≠ t) :
    IsGLB (lengths (weight S id) s t) (t.val ^ 2 / 2 - s.val ^ 2 / 2) ∧
    ∀ r : Route s t, t.val ^ 2 / 2 - s.val ^ 2 / 2 < cost (weight S id) r :=
  ⟨payment_distance hS (quadratic_honest S) s t, fun r => strict_cost r hne⟩

end
end Vohra.Continuous
