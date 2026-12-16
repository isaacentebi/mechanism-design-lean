module

public import Vohra.Regret.Basic

@[expose] public section

/-! Chapters 3–4. Subtract the charge at a walk’s endpoint from its
adjusted cost. The resulting label cannot decrease along an optimal walk
when every reporting gain is bounded by the adjustment per edge. -/

namespace Vohra.Regret
open IC Checker

-- A strict record after t edges requires t + 1 distinct types with labels
-- no higher than the final one, each attained in at most t steps.
private theorem record_size {n : ℕ} {U : Input n} {e : ℝ} {p : Fin n → ℝ}
    (h : Bound U e p) (t : ℕ) (i : Fin n)
    (hi : ∀ k < t, adjusted U e t i < adjusted U e k i) :
    ∃ S : Finset (Fin n), S.card = t + 1 ∧
      ∀ a ∈ S, ∃ k ≤ t, adjusted U e k a - p a ≤ adjusted U e t i - p i := by
  induction t generalizing i with
  | zero =>
    refine ⟨{i}, by simp, ?_⟩
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨0, le_rfl, le_rfl⟩
  | succ t ih =>
    obtain ⟨j,hj⟩ := adjusted_eq U e t i
    have low : adjusted U e t j - p j ≤ adjusted U e (t+1) i - p i := by
      linarith only [hj, bound_iff.mp h j i]
    have prev : ∀ k < t, adjusted U e t j < adjusted U e k j := by
      intro k hk
      linarith only [hj, hi (k+1) (Nat.succ_lt_succ hk), adjusted_step U e k i j]
    obtain ⟨S, size, labels⟩ := ih j prev
    have fresh : i ∉ S := by
      intro mem
      obtain ⟨k,hk,hlabel⟩ := labels i mem
      linarith only [hi k (Nat.lt_succ_of_le hk), hlabel.trans low]
    refine ⟨insert i S, by rw [Finset.card_insert_of_notMem fresh, size], ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨t+1, le_rfl, le_rfl⟩
    obtain ⟨k,hk,hlabel⟩ := labels a ha
    exact ⟨k, hk.trans (Nat.le_succ t), hlabel.trans low⟩

/-- For a rational table of n types, if real charges bound every reporting gain by e,
then at each type some walk of fewer than n edges costs no more than the cheapest
n-edge walk ending there, counting the starting type’s truthful value and adding e
per edge. -/
theorem necessary {n : ℕ} {U : Input n} {e : ℝ} {p : Fin n → ℝ}
    (h : Bound U e p) (i : Fin n) : ∃ k : Fin n, adjusted U e k.val i ≤ adjusted U e n i := by
  by_contra hn
  have hi : ∀ k < n, adjusted U e n i < adjusted U e k i :=
    fun k hk => lt_of_not_ge fun hle => hn ⟨⟨k,hk⟩, hle⟩
  obtain ⟨S, size, _⟩ := record_size h n i hi
  have bound : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [size] at bound
  exact Nat.not_succ_le_self n bound

end Vohra.Regret
