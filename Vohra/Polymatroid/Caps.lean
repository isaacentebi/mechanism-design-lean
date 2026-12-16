module

public import Vohra.Polymatroid.Corners

@[expose] public section

namespace Vohra.Polymatroid
open Finset
noncomputable section

variable {E : Type} [DecidableEq E] {g : Finset E → ℝ}

/-- Diminishing returns imply the union and intersection inequality on every pair of subsets. -/
theorem IsRank.submodular (h : IsRank g) (s t : Finset E) :
    g (s ∪ t) + g (s ∩ t) ≤ g s + g t := by
  have grow (d : Finset E) (sub : Disjoint d t) :
      g (d ∪ t) - g t ≤ g (d ∪ (s ∩ t)) - g (s ∩ t) := by
    induction d using Finset.induction_on with
    | empty => simp
    | @insert j d hj ih =>
      obtain ⟨miss, dis⟩ := disjoint_insert_left.mp sub
      have inc : d ∪ (s ∩ t) ⊆ d ∪ t := union_subset_union (Subset.refl _) inter_subset_right
      have neg : j ∉ d ∪ t := fun k => (mem_union.mp k).elim hj miss
      have gain := h.diminishing inc neg
      rw [insert_union, insert_union]
      linarith [ih dis]
  have e := grow (s \ t) sdiff_disjoint
  rw [sdiff_union_self_eq_union, sdiff_union_inter] at e
  linarith

/-- Truncating just one coordinate at its segment width. -/
def cap (g : Finset E → ℝ) (i : E) (b : ℝ) (s : Finset E) :=
  min (g s) (g (s.erase i) + b)

private theorem cap_cross (hg : IsRank g) (i : E) (b : ℝ) (s t : Finset E) :
    cap g i b (s ∪ t) + cap g i b (s ∩ t) ≤ g s + (g (t.erase i) + b) := by
  have cmp := hg.submodular s (t.erase i)
  by_cases hi : i ∈ s
  · have eq : s ∪ t.erase i = s ∪ t := by
      ext k
      simp only [mem_union, mem_erase]
      by_cases ki : k = i
      · simp [ki, hi]
      · simp [ki]
    rw [eq, inter_erase] at cmp
    exact (add_le_add (min_le_left _ _) (min_le_right _ _)).trans (by linarith)
  · have eq : s ∪ t.erase i = (s ∪ t).erase i := by
      rw [erase_union_distrib, erase_eq_of_notMem hi]
    have eq' : s ∩ t.erase i = s ∩ t := by
      ext k
      simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hi (e ▸ h.1), h.2⟩⟩
    rw [eq, eq'] at cmp
    exact (add_le_add (min_le_right _ _) (min_le_left _ _)).trans (by linarith)

/-- A finite polymatroid remains a polymatroid when one variable receives a nonnegative upper bound.
-/
theorem cap_rank (hg : IsRank g) (i : E) {b : ℝ} (hb : 0 ≤ b) : IsRank (cap g i b) := by
  have sub (s t : Finset E) :
      cap g i b (s ∪ t) + cap g i b (s ∩ t) ≤ cap g i b s + cap g i b t := by
    have left := min_le_left (g (s ∪ t)) (g ((s ∪ t).erase i) + b)
    have right := min_le_left (g (s ∩ t)) (g ((s ∩ t).erase i) + b)
    unfold cap
    conv_rhs => rw [← min_add_add_right, ← min_add_add_left, ← min_add_add_left]
    apply le_min
    · exact le_min ((add_le_add left right).trans (hg.submodular _ _)) (cap_cross hg i b s t)
    · apply le_min
      · rw [union_comm s t, inter_comm s t, add_comm (g (s.erase i) + b)]
        exact cap_cross hg i b t s
      · have cmp := hg.submodular (s.erase i) (t.erase i)
        rw [← erase_union_distrib, erase_inter, inter_erase, erase_idem] at cmp
        exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans (by linarith)
  refine ⟨by simp [cap, hg.empty, hb], ?_, ?_⟩
  · intro s t st
    exact min_le_min (hg.mono st) (add_le_add_left (hg.mono (erase_subset_erase i st)) _)
  · intro s t st j hj
    have cmp := sub (insert j s) t
    rw [insert_union, union_eq_right.mpr st, insert_inter_of_notMem hj, inter_eq_left.mpr st] at cmp
    linarith

/-- For a rank function and any real cap on one coordinate, the capped subset inequalities with
nonnegativity hold exactly for the original feasible vectors satisfying that coordinate cap. -/
theorem mem_cap_iff (hg : IsRank g) (i : E) (b : ℝ) (x : E → ℝ) :
    x ∈ poly (cap g i b) ↔ x ∈ poly g ∧ x i ≤ b := by
  constructor
  · intro h
    have bound := (le_min_iff.mp (h.2 {i})).2
    exact ⟨⟨h.1, fun s => (le_min_iff.mp (h.2 s)).1⟩, by simpa [hg.empty] using bound⟩
  · rintro ⟨h, hi⟩
    refine ⟨h.1, fun s => le_min (h.2 s) ?_⟩
    by_cases mem : i ∈ s
    · rw [← add_sum_erase _ _ mem, add_comm]
      exact add_le_add (h.2 _) hi
    · rw [erase_eq_of_notMem mem]
      exact (h.2 _).trans (le_add_of_nonneg_right ((h.1 _).trans hi))

/-- Any finite collection of nonnegative coordinate bounds can be incorporated into a polymatroid
rank without changing the feasible vectors. -/
theorem bounded_rank [Fintype E] (hg : IsRank g) {b : E → ℝ} (nn : ∀ i, 0 ≤ b i) :
    ∃ G, IsRank G ∧ ∀ x, x ∈ poly G ↔ x ∈ poly g ∧ ∀ i, x i ≤ b i := by
  suffices ∀ s : Finset E, ∃ G, IsRank G ∧
      ∀ x, x ∈ poly G ↔ x ∈ poly g ∧ ∀ i ∈ s, x i ≤ b i by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨G, hG, eq⟩ := ih
    refine ⟨cap G i (b i), cap_rank hG i (nn i), fun x => ?_⟩
    rw [mem_cap_iff hG, eq, forall_mem_insert]
    exact and_assoc.trans (and_congr_right fun _ => and_comm)

end
end Vohra.Polymatroid
