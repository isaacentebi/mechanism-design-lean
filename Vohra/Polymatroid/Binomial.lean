module

public import Vohra.Polymatroid.Ties

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    {F : Prior I T} {f w : T → ℝ}

private theorem tied_share [DecidableEq T] (i : I) (r : I → T) {t : T} (pos : 0 ≤ w t) :
    offers (sale I w) i r t =
      if r ∈ unbeaten i w t then 1 / ((tied i w t r).card + 1 : ℝ) else 0 := by
  let z (j : I) := w (Function.update r i t j)
  have own : z i = w t := by simp [z]
  have other (j : I) (h : j ≠ i) : z j = w (r j) := by simp [z, Function.update_of_ne h]
  have win : i ∈ winners z ↔ r ∈ unbeaten i w t := by
    rw [mem_winners, own, unbeaten, mem_filter, and_iff_right (mem_univ _)]
    refine ⟨fun h j hj => ?_, fun h => ⟨pos, fun j => ?_⟩⟩
    · rw [← other j (mem_erase.mp hj).1]
      exact h.2 j
    · by_cases ji : j = i
      · exact le_of_eq (ji ▸ own)
      rw [other j ji]
      exact h j (mem_erase.mpr ⟨ji, mem_univ _⟩)
  change share z i = _
  rw [share, if_congr win rfl rfl]
  split
  · rename_i h
    have wi := win.mpr h
    have eq : winners z = insert i (tied i w t r) := by
      ext j
      rw [mem_insert, tied, mem_filter]
      by_cases ji : j = i
      · simp [ji, wi]
      have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ji, mem_univ _⟩
      rw [or_iff_right ji, and_iff_right hj, ← other j ji, ← own]
      obtain ⟨n, top⟩ := mem_winners.mp wi
      exact ⟨fun m => le_antisymm (top _) ((mem_winners.mp m).2 i),
        fun e => mem_winners.mpr ⟨n.trans_eq e.symm, fun k => (top k).trans_eq e.symm⟩⟩
    rw [eq, card_insert_of_notMem (by simp [tied]), Nat.cast_add, Nat.cast_one]
  · rfl

/-- When n ≥ 1 bidders draw independently from one finite type distribution with positive
probabilities and share one object equally at the highest nonnegative common score, a bidder with
nonnegative score wins with probability given by summing, over k from 0 to n − 1, the chance that
exactly k rivals tie and all others score lower, divided by k + 1. -/
theorem score_binomial [DecidableEq T] (law : Common F f) (i : I) {t : T} (pos : 0 ≤ w t) :
    chances F w i t =
      ∑ k ∈ range (Fintype.card I),
        ((Fintype.card I - 1).choose k : ℝ) * ((∑ u ∈ block w t, f u) ^ k *
        (∑ u with w u < w t, f u) ^ (Fintype.card I - 1 - k)) / (k + 1 : ℝ) := by
  let J := univ.erase i
  have maps (r : I → T) (_ : r ∈ unbeaten i w t) :
      (tied i w t r).card ∈ range (Fintype.card I) := by
    apply mem_range.mpr
    exact (card_le_card (filter_subset _ J)).trans_lt
      ((card_erase_lt_of_mem (mem_univ i)).trans_eq card_univ)
  have eq : chances F w i t = ∑ r ∈ unbeaten i w t, F.prob r / ((tied i w t r).card + 1 : ℝ) := by
    rw [chances, Prior.interim, ← show univ.filter (fun r => r ∈ unbeaten i w t) =
      unbeaten i w t by ext; simp, sum_filter]
    exact sum_congr rfl fun r _ => by rw [tied_share i r pos]; split <;> simp [div_eq_mul_inv]
  rw [eq, ← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro k _
  rw [← tie_probability law i w t k, sum_div]
  exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]

variable [LinearOrder T]

/-- When n ≥ 1 bidders draw independently from one finite ordered type distribution with positive
probabilities and share one object equally at the highest type, each type’s winning chance is the
sum over k of the probability that exactly k rivals match that type and all others are lower,
divided in each case by k + 1 (Example 14). -/
theorem example14_binomial (law : Common F f) (i : I) (t : T) :
    chances F typeScore i t =
      ∑ k ∈ range (Fintype.card I),
        ((Fintype.card I - 1).choose k : ℝ) * (f t ^ k * before f t ^ (Fintype.card I - 1 - k)) /
          (k + 1 : ℝ) := by
  have single : block typeScore t = {t} := by
    ext z
    simp [block, typeScore_strict.injective.eq_iff]
  rw [score_binomial law i (show 0 ≤ typeScore t from Nat.cast_nonneg _)]
  simp only [single, sum_singleton, typeScore_strict.lt_iff_lt, before]

end
end Vohra.Polymatroid
