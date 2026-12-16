module

public import Vohra.Ascending.Direction

@[expose] public section

/-! Page 94. The dual of OD after eliminating the redundant upper
bounds on assignment weights. Every compatible assignment has a row. -/

namespace Vohra.Ascending
open Finset
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [DecidableEq I] {m : A → I → B} {e : B} {v p y ρ : I → B → ℝ} {K : Finset I}
  {w z : I → ℝ} {δ : A → ℝ} {r : ℝ}

structure ODDual (m : A → I → B) (e : B) (v p : I → B → ℝ) (K : Finset I)
    (w : I → ℝ) (r : ℝ) (ρ : I → B → ℝ) : Prop where
  buyers : ∀ i b, Demands v p i b → 0 ≤ w i + ρ i b
  empty : ∀ i ∈ active v p, 0 ≤ ρ i e
  seller : ∀ a, Compatible m e v p a → ∑ i, ρ i (m a i) ≤ r
  artificial : ∀ i, buyerChange K i ≤ w i

variable [DecidableEq B]

/-- Every feasible OD dual bounds the score of every feasible mixture
of assignments when K consists of active buyers. -/
theorem ODDual.weak (hv : Normal e v) (hp : Normal e p) (sub : K ⊆ active v p)
    (h : ODDual m e v p K w r ρ) (od : OD m e v p y δ z) :
    -(∑ i ∈ K, z i) ≤ r + ∑ i, w i := by
  apply od.upper sub
  intro a ha
  have cmp (i : I) (_ : i ∈ univ) :
      buyerChange K i + increment v p K i (m a i) ≤ w i + ρ i (m a i) := by
    by_cases ok : i ∈ served m v p a
    · have d := mem_served.mp ok
      rw [buyerChange, increment, ite_eq_left (mem_demand.mpr d)]
      exact le_trans (by split <;> simp) (h.buyers _ _ d)
    · have activeI : i ∈ active v p := by_contra fun miss => ok (ha.inactive hv hp miss)
      have no := mt mem_demand.mp (mt mem_served.mpr ok)
      rw [increment, ite_eq_right no, ite_self, (ha.2 i).resolve_left ok]
      exact add_le_add (h.artificial i) (h.empty i activeI)
  have both := sum_le_sum cmp
  rw [sum_add_distrib, sum_add_distrib, buyer_total, increment_sum] at both
  linarith [h.seller _ ha]

/-- In a finite bundle market with nonnegative real values and personalized prices and a free
empty bundle worth zero, if some revenue maximizer assigns only best bundles by value minus
price or nothing, unit increases only on the demanded bundles of a group with positive
individual surpluses attain the minimum dual score, the most members served by such an
assignment minus the group size. -/
theorem od_duality (hv : Normal e v) (hp : Normal e p) (ok : CanServe m e v p ∅)
    (sub : K ⊆ active v p) :
    ∃ r, ODDual m e v p K (buyerChange K) r (increment v p K) ∧
      IsGreatest (outcomes m e v p K) (r + ∑ i, buyerChange K i) ∧
      ∀ w' r' ρ', ODDual m e v p K w' r' ρ' →
        r + ∑ i, buyerChange K i ≤ r' + ∑ i, w' i := by
  obtain ⟨a, _, best, top⟩ := od_max ok sub
  have score : IsGreatest (outcomes m e v p K)
      ((count m v p K a : ℝ) + ∑ i, buyerChange K i) := by
    rw [buyer_total, ← sub_eq_add_neg]
    exact top
  refine ⟨_, ⟨?_, fun i _ => increment_nonneg _ _ _ i e, ?_, fun _ => le_rfl⟩,
    score, ?_⟩
  · intro i b d
    rw [buyerChange, increment, ite_eq_left (mem_demand.mpr d)]
    split <;> simp
  · intro t ht
    rw [increment_sum]
    exact_mod_cast best t ht
  · intro w' r' ρ' h'
    obtain ⟨y, δ, z, od, eq⟩ := score.1
    exact eq.trans_le (h'.weak hv hp sub od)

end
end Vohra.Ascending
