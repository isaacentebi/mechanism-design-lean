module

public import Vohra.LP.Transport
public import Vohra.Optimal.Auction

@[expose] public section

/-! Section 6.2.3. Each realized profile supplies its probability mass.
Its eligible recipients are the bidder-type pairs appearing in it.
The quantity flowing to a pair is its unconditional winning probability. -/

namespace Vohra.Border
open Finset Optimal LP.Transport
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

abbrev Target (I T : Type) := I → T → ℝ

def Reduced (F : Prior I T) (q : Target I T) :=
  ∃ x : Rule I T, Optimal.Feasible x ∧ F.interim x = q

def pair (r : I → T) (i : I) := (i, r i)
def joint (F : Prior I T) (q : Target I T) (b : I × T) := F.mass b.1 b.2 * q b.1 b.2
def send (F : Prior I T) (x : Rule I T) (z : (I → T) × I) := F.prob z.1 * x z.1 z.2

variable {F : Prior I T} {q : Target I T} {x : Rule I T}

theorem Reduced.nonneg (h : Reduced F q) (i : I) (t : T) : 0 ≤ q i t := by
  obtain ⟨x, hx, rfl⟩ := h
  exact F.interim_nonneg hx.1 i t

omit [DecidableEq I] in
/-- With a positive finite product prior, multiplying each allocation by its profile probability
gives nonnegative flows within each profile’s supply exactly when allocations are nonnegative and
total at most one per profile. -/
theorem within_iff (F : Prior I T) (x : Rule I T) :
    Within F.prob (send F x) ↔ Optimal.Feasible x := by
  constructor
  · rintro ⟨nn, cap⟩
    refine ⟨fun r i => nonneg_of_mul_nonneg_right (nn (r,i)) (F.prob_pos r), fun r => ?_⟩
    have e := cap r
    simp only [send, ← mul_sum] at e
    exact (mul_le_mul_iff_right₀ (F.prob_pos r)).mp (by rwa [mul_one])
  · rintro ⟨nn, cap⟩
    refine ⟨fun b => mul_nonneg (F.prob_pos _).le (nn _ _), fun r => ?_⟩
    simp only [send, ← mul_sum]
    exact mul_le_of_le_one_right (F.prob_pos r).le (cap r)

variable [DecidableEq T]

/-- Under a positive finite product prior, any rule sends each bidder and type a total profile mass
equal to the type probability times the interim allocation. -/
theorem sent_eq (F : Prior I T) (x : Rule I T) :
    delivered pair (send F x) = joint F (F.interim x) := by
  funext b
  obtain ⟨i, t⟩ := b
  let f := fun r : I → T => if t = r i then x r i else 0
  have e : delivered pair (send F x) (i, t) = ∑ r, F.prob r * f r := by
    refine sum_congr rfl fun r _ => ?_
    rw [sum_eq_single i]
    · simp [pair, f, send, mul_ite]
    · intro j _ hj
      simp [pair, Ne.symm hj]
    · simp
  rw [e, ← F.resample i f, sum_eq_single t]
  · simp [f, joint, Prior.interim, offers]
  · intro j _ hj
    simp [f, Ne.symm hj]
  · simp

/-- For finitely many bidders drawing independently with positive probabilities on a common finite
type set, a one-object lottery with optional withholding can deliver proposed interim chances
exactly when each chance times its type probability can be supplied by splitting the probabilities
of profiles where that bidder has that type. -/
theorem reduced_transport :
    Reduced F q ↔ LP.Transport.Feasible pair F.prob (joint F q) := by
  constructor
  · rintro ⟨x, fx, rfl⟩
    exact ⟨send F x, (within_iff _ _).mpr fx, sent_eq _ _⟩
  · rintro ⟨z, cap, match'⟩
    let x := fun r i => z (r,i) / F.prob r
    have e : send F x = z := by
      funext b
      exact mul_div_cancel₀ _ (F.prob_pos b.1).ne'
    rw [← e] at cap match'
    rw [sent_eq] at match'
    exact ⟨x, (within_iff _ _).mp cap, funext fun i => funext fun t =>
      mul_left_cancel₀ (F.pos i t).ne' (congrFun match' (i, t))⟩

/-- Finite independent bidders can receive exactly the proposed interim
chances of winning one object if and only if all chances are nonnegative
and the joint chance promised to every group of bidder-type pairs is
at most the probability that some pair from the group is present. -/
theorem reduced_iff :
    Reduced F q ↔ (∀ i t, 0 ≤ q i t) ∧ Cuts pair F.prob (joint F q) := by
  have e (nn : ∀ i t, 0 ≤ q i t) : Reduced F q ↔ Cuts pair F.prob (joint F q) :=
    reduced_transport.trans (feasible_iff (fun r => (F.prob_pos r).le)
      (fun z => mul_nonneg (F.pos _ _).le (nn _ _)))
  exact ⟨fun h => ⟨h.nonneg, (e h.nonneg).mp h⟩, fun h => (e h.1).mpr h.2⟩

end
end Vohra.Border
