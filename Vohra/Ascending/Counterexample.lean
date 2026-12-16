module

public import Vohra.Ascending.Four

@[expose] public section

/-! The two explicit runs in Four use exactly the same priority order and
the same final allocation. Both profiles obey the printed full-set ASC. -/

namespace Vohra.Ascending.Four
open Finset Efficiency.Packages
open Items (held)
noncomputable section

private theorem score_eq (V T : Group) (a : Allocation) :
    ∑ i ∈ T, offers V i (held a i) = (score (T ∩ V) a : ℝ) := by
  unfold offers score
  rw [sum_boole]
  congr 2
  ext i
  simp [and_assoc]

private theorem welfare (V T : Group) (k : ℕ)
    (h : (∀ a, score (T ∩ V) a ≤ k) ∧ ∃ a, score (T ∩ V) a = k) :
    value held (offers V) T = k := by
  obtain ⟨z, hz⟩ := attains held (offers V) T
  obtain ⟨a, ha⟩ := h.2
  apply le_antisymm
  · rw [hz, score_eq]
    exact_mod_cast h.1 z
  · have le := assignment_le held (offers V) T a
    rw [score_eq, ha] at le
    exact le

theorem true_marginal (i : Buyer) :
    marginal held truth i = if i = 3 then 1 else 0 := by
  let k (i : Buyer) : ℕ := if i = 3 then 1 else 2
  have all : value held truth univ = 2 := by
    simpa [truth] using welfare univ univ 2 (by decide)
  have rest : value held truth (univ.erase i) = k i := by
    have checks : ∀ j, (∀ a, score (univ.erase j ∩ univ) a ≤ k j) ∧
        ∃ a, score (univ.erase j ∩ univ) a = k j := by unfold k; decide
    exact welfare _ _ _ (checks i)
  rw [marginal, all, rest]
  unfold k
  split <;> norm_num

theorem false_marginal (i : Buyer) : marginal held lie i = 0 := by
  have all : value held lie univ = 1 := by
    simpa [lie] using welfare absent univ 1 (by decide)
  have rest : value held lie (univ.erase i) = 1 := by
    have checks : ∀ j, (∀ a, score (univ.erase j ∩ absent) a ≤ 1) ∧
        ∃ a, score (univ.erase j ∩ absent) a = 1 := by decide
    simpa [lie] using welfare absent (univ.erase i) 1 (checks i)
  rw [marginal, all, rest, sub_self]

private theorem asc_of_clearing (V : Group) (h : Clears held (offers V) lie split)
    (eq : ∀ i, surplus (offers V) lie i = marginal held (offers V) i) : ASC held (offers V) := by
  have op := (h.optimal (market V).values (market absent).values).2
  change Optimal held (offers V) (surplus (offers V) lie) (revenue held lie) lie at op
  rw [funext eq] at op
  have core := (core_iff (market V).values.nonneg).mpr ⟨_, op⟩
  have r : balance held (offers V) (marginal held (offers V)) = revenue held lie := by
    unfold balance
    linarith [core.total]
  exact (marginal_core_iff (market V).values.nonneg).mp (r.symm ▸ core)

/-- The printed group inequality holds for the truthful profile, with
only bidder 3 making a strictly positive marginal contribution. -/
theorem true_asc : ASC held truth := by
  have done : Clears held truth lie split := by
    refine ⟨dishonest.2.1, fun i => (demands univ absent (subset_univ _) _ _).mpr ?_⟩
    exact (by decide : ∀ j, j ∈ univ \ absent → wants j (held split j)) i
  apply asc_of_clearing univ done
  intro i
  change surplus truth lie i = marginal held truth i
  rw [true_marginal, truth, lie, best univ absent (subset_univ _)]
  simp [absent]

/-- The same inequality also holds at the false report, where every
individual marginal contribution is zero. -/
theorem false_asc : ASC held lie := by
  apply asc_of_clearing absent dishonest.2
  intro i
  change surplus lie lie i = marginal held lie i
  rw [false_marginal, lie, best absent absent (Subset.refl _)]
  simp

theorem same_others (j : Buyer) (h : j ≠ 3) : lie j = truth j := by
  funext b
  simp [lie, truth, offers, absent, h]

theorem desired : wants 3 (held split 3) := by decide

/-- Counterexample to 5.4.5. With four normalized monotone unit bidders,
two goods and (5.4), legal choices from zero charge bidder 3 one although
their Vickrey payment is zero. -/
theorem asc_insufficient :
    Market held ∅ truth ∧ (∀ i, Monotone (truth i)) ∧ ASC held truth ∧
    Finished held ∅ truth (select truth) truth split ∧
    truth 3 (held split 3) = 1 ∧ truth 3 (held split 3) - marginal held truth 3 = 0 := by
  refine ⟨market _, monotone _, true_asc, honest, ?_, ?_⟩
  · simp [truth, offers, desired]
  · rw [true_marginal]
    simp [truth, offers, desired]

/-- Counterexample to 5.4.6. Under identical coalition priorities and
a tie rule favoring the same clearing split, bidder 3 can win the first
object free by bidding consistently with value zero, despite (5.4) at
both normalized monotone integer profiles. -/
theorem profitable_lie :
    Market held ∅ truth ∧ Market held ∅ lie ∧
    (∀ i, Monotone (truth i) ∧ Monotone (lie i)) ∧ ASC held truth ∧ ASC held lie ∧
    (∀ j, j ≠ 3 → lie j = truth j) ∧ lie 3 = 0 ∧
    Finished held ∅ truth (select truth) truth split ∧
    Finished held ∅ lie (select lie) lie split ∧
    truth 3 (held split 3) - truth 3 (held split 3) <
      truth 3 (held split 3) - lie 3 (held split 3) := by
  refine ⟨market _, market _, fun i => ⟨monotone _ i, monotone _ i⟩, true_asc, false_asc,
    same_others, ?_, honest, dishonest, ?_⟩
  · funext b
    simp [lie, offers, absent]
  · simp [truth, lie, offers, absent, desired]

/-- The same truthful market has another legal outcome giving buyers
strictly more total surplus, so the first run does not maximize it. -/
theorem higher_surplus :
    ∃ p a, Finished held ∅ truth unrestricted p a ∧
      (∑ i, (truth i (held split i) - truth i (held split i))) <
      ∑ i, (truth i (held a i) - p i (held a i)) := by
  obtain ⟨p, a, done, eq⟩ := (attainable_iff (market univ)).mp true_asc
  refine ⟨p, a, done, ?_⟩
  change (∑ i, (truth i (held split i) - truth i (held split i))) <
    ∑ i, (offers univ i (held a i) - p i (held a i))
  have h (i : Buyer) : marginal held (offers univ) i = if i = 3 then 1 else 0 :=
    true_marginal i
  simp [eq, h]

end
end Vohra.Ascending.Four
