module

public import Vohra.Polymatroid.Efficient

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    {F : Prior I T} {f w : T → ℝ}

private theorem rectangle (F : Prior I T) (A : I → Finset T) :
    ∑ r : I → T with ∀ j, r j ∈ A j, F.prob r = ∏ j, ∑ u ∈ A j, F.mass j u := by
  let g (j : I) (u : T) := if u ∈ A j then F.mass j u else 0
  have row (j : I) : ∑ u, g j u = ∑ u ∈ A j, F.mass j u := by
    simp [g]
  simp_rw [← row]
  rw [Fintype.prod_sum, sum_filter]
  apply sum_congr rfl
  intro r _
  split
  · rename_i h
    exact (prod_congr rfl fun j _ => ite_eq_left (h j)).symm
  · rename_i h
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

/-- Opponents with the same score as a bidder reporting t. -/
def tied (i : I) (w : T → ℝ) (t : T) (r : I → T) :=
  (univ.erase i).filter fun j => w (r j) = w t

/-- The event that no opponent's score beats the score of t. -/
def unbeaten (i : I) (w : T → ℝ) (t : T) :=
  univ.filter (fun r : I → T => ∀ j ∈ univ.erase i, w (r j) ≤ w t)

private theorem prescribed (law : Common F f) (i : I) (w : T → ℝ) (t : T)
    {s : Finset I} (sub : s ⊆ univ.erase i) :
    ∑ r ∈ unbeaten i w t with tied i w t r = s, F.prob r =
      (∑ u ∈ block w t, f u) ^ s.card *
        (∑ u with w u < w t, f u) ^ (Fintype.card I - 1 - s.card) := by
  let low := univ.filter fun u => w u < w t
  let A (j : I) := if j = i then univ else if j ∈ s then block w t else low
  have event : (unbeaten i w t).filter (fun r => tied i w t r = s) =
      univ.filter (fun r : I → T => ∀ j, r j ∈ A j) := by
    ext r
    simp only [mem_filter, unbeaten, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩ j
      by_cases ji : j = i
      · simp [A, ji]
      have hj := h j (mem_erase.mpr ⟨ji, mem_univ _⟩)
      simp only [A, ite_eq_right ji, tied, mem_filter, mem_erase, mem_univ, and_true]
      split
      · rename_i e
        exact mem_filter.mpr ⟨mem_univ _, e.2⟩
      · rename_i ne
        exact mem_filter.mpr ⟨mem_univ _, hj.lt_of_ne (fun h => ne ⟨ji, h⟩)⟩
    · intro h
      have test (j : I) (ji : j ≠ i) : (j ∈ s → w (r j) = w t) ∧ (j ∉ s → w (r j) < w t) := by
        have hj := h j
        constructor
        · intro m
          simpa [A, ji, m, block] using hj
        · intro m
          simpa [A, ji, m, low] using hj
      constructor
      · intro j hj
        obtain ⟨e, l⟩ := test j (mem_erase.mp hj).1
        exact (em (j ∈ s)).elim (fun k => (e k).le) (fun k => (l k).le)
      · ext j
        rw [tied, mem_filter]
        exact ⟨fun h => by_contra fun m => ((test j (mem_erase.mp h.1).1).2 m).ne h.2,
          fun m => ⟨sub m, (test j (mem_erase.mp (sub m)).1).1 m⟩⟩
  have same := show ∀ j, F.mass j = f from law
  rw [event, rectangle, ← mul_prod_erase _ _ (mem_univ i), ← prod_sdiff sub]
  have own : ∑ u ∈ A i, F.mass i u = 1 := by simp [A, F.total]
  have eqs : ∏ j ∈ s, ∑ u ∈ A j, F.mass j u = (∑ u ∈ block w t, f u) ^ s.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro j hj
    simp [A, (mem_erase.mp (sub hj)).1, hj, same]
  have other : ∏ j ∈ univ.erase i \ s, ∑ u ∈ A j, F.mass j u =
      (∑ u ∈ low, f u) ^ (Fintype.card I - 1 - s.card) := by
    rw [show Fintype.card I - 1 - s.card = (univ.erase i \ s).card by
      rw [card_sdiff_of_subset sub, card_erase_of_mem (mem_univ _), card_univ], ← prod_const]
    apply prod_congr rfl
    intro j hj
    obtain ⟨m, neg⟩ := mem_sdiff.mp hj
    simp [A, (mem_erase.mp m).1, neg, same]
  rw [own, one_mul, eqs, other, mul_comm]

/-- With i.i.d. full-support bidders the probability that exactly k opponents tie the reported score
and all others fall below it is the binomial count times the two corresponding masses to their
counts. -/
theorem tie_probability (law : Common F f) (i : I) (w : T → ℝ) (t : T) (k : ℕ) :
    ∑ r ∈ unbeaten i w t with (tied i w t r).card = k, F.prob r =
      ((Fintype.card I - 1).choose k : ℝ) * ((∑ u ∈ block w t, f u) ^ k *
        (∑ u with w u < w t, f u) ^ (Fintype.card I - 1 - k)) := by
  let S := (unbeaten i w t).filter (fun r => (tied i w t r).card = k)
  have maps (r : I → T) (hr : r ∈ S) : tied i w t r ∈ (univ.erase i).powersetCard k :=
    mem_powersetCard.mpr ⟨filter_subset _ _, (mem_filter.mp hr).2⟩
  rw [← sum_fiberwise_of_maps_to maps F.prob]
  have count : ((univ.erase i).powersetCard k).card = (Fintype.card I - 1).choose k := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]
  rw [← count, ← nsmul_eq_mul]
  apply sum_eq_card_nsmul
  intro s hs
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hs
  have eq : S.filter (fun r => tied i w t r = s) =
      (unbeaten i w t).filter (fun r => tied i w t r = s) := by
    ext r
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ card⟩, h.2⟩⟩
  rw [eq, prescribed law i w t sub, card]

end
end Vohra.Polymatroid
