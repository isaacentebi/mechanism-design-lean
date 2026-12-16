module

public import Vohra.Polymatroid.Rank

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {E : Type} [Fintype E] [LinearOrder E] {g : Finset E → ℝ}

/-- The gain in rank from adding this element after all strictly higher ones. -/
def marginal (g : Finset E → ℝ) (i : E) := g (tail i) - g ((tail i).erase i)

def select (g : Finset E → ℝ) (d : Finset E) (i : E) := if i ∈ d then marginal g i else 0

def Upper (d : Finset E) := ∀ i ∈ d, ∀ j, i ≤ j → j ∈ d

/-- For a normalized monotone rank function with diminishing returns on a finite ordered set, adding
an element to the set of all larger elements gives a nonnegative rank increment. -/
theorem marginal_nonneg (hg : IsRank g) (i : E) : 0 ≤ marginal g i :=
  sub_nonneg.mpr (hg.mono (erase_subset _ _))

/-- For every finite polymatroid rank, the successive gains in rank in any fixed order give a
feasible vector, even after deleting arbitrary coordinates. -/
theorem select_mem (hg : IsRank g) (d : Finset E) : select g d ∈ poly g := by
  have bound (s : Finset E) : ∑ i ∈ s, marginal g i ≤ g s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with e | ne
      · simp [e, hg.empty]
      let i := s.min' ne
      have mem : i ∈ s := min'_mem s ne
      have sub : s.erase i ⊆ (tail i).erase i := by
        intro j hj
        have h := mem_erase.mp hj
        exact mem_erase.mpr ⟨h.1, mem_tail.mpr (min'_le _ _ h.2)⟩
      have gain := hg.diminishing sub (notMem_erase i _)
      rw [insert_erase (mem_tail.mpr le_rfl), insert_erase mem] at gain
      have rest := ih _ (erase_ssubset mem)
      rw [← add_sum_erase _ _ mem]
      exact add_le_of_le_sub_right (gain.trans (sub_le_sub_left rest _))
  constructor
  · intro j
    unfold select
    split
    · exact marginal_nonneg hg j
    · exact le_rfl
  · intro s
    apply le_trans _ (bound s)
    apply sum_le_sum
    intro i _
    unfold select
    split
    · exact le_rfl
    · exact marginal_nonneg hg i

/-- In a finite linear order, removing the least element of an upper tail leaves the tail starting
at its successor or the empty set if the removed element was last. -/
theorem erase_tail (i : E) :
    (tail i).erase i = if i < nextType i then tail (nextType i) else ∅ := by
  split
  · rename_i h
    ext j
    rw [mem_erase, mem_tail, mem_tail]
    exact ⟨fun k => next_le (lt_of_le_of_ne k.2 (Ne.symm k.1)),
      fun k => ⟨(h.trans_le k).ne', h.le.trans k⟩⟩
  · rename_i h
    exact eq_empty_of_forall_notMem fun j hj =>
      h (lt_next (lt_of_le_of_ne (mem_tail.mp (mem_erase.mp hj).2) (Ne.symm (mem_erase.mp hj).1)))

/-- For a rank function on a finite ordered set, the greedy marginal at each element is its
upper-tail rank minus the next upper-tail rank, using zero after the last element. -/
theorem marginal_drop (hg : IsRank g) :
    marginal g = drop (fun i => g (tail i)) := by
  funext i
  rw [marginal, drop, erase_tail]
  split <;> simp [hg.empty]

/-- For a finite ordered set with a rank function, retaining greedy marginals on an upper set and
setting the others to zero makes each tail starting in that set sum to its rank. -/
theorem select_tight (hg : IsRank g) {d : Finset E} (up : Upper d) {i : E} (hi : i ∈ d) :
    ∑ j ∈ tail i, select g d j = g (tail i) := by
  refine Eq.trans ?_ (drop_total (fun j => g (tail j)) i)
  rw [← marginal_drop hg]
  exact sum_congr rfl fun j hj => ite_eq_left (up i hi j (mem_tail.mp hj))

/-- For a normalized finite polymatroid rank and sorted real coefficients, taking rank gains at
positive coefficients only maximizes the linear objective. -/
theorem sorted_greedy (hg : IsRank g) {w : E → ℝ} (mono : Monotone w) :
    let d := univ.filter (fun i => 0 < w i)
    Upper d ∧ select g d ∈ poly g ∧
      ∀ x ∈ poly g, ∑ i, w i * x i ≤ ∑ i, w i * select g d i := by
  intro d
  have up : Upper d := fun _ hi _ ij =>
    mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 (mono ij)⟩
  refine ⟨up, select_mem hg d, fun x hx => compare_scores mono hx.1 ?_ ?_⟩
  · intro i neg
    exact ite_eq_right (fun k => neg.not_ge (mem_filter.mp k).2.le)
  · intro r hr
    rw [select_tight hg up (mem_filter.mpr ⟨mem_univ _, hr.1⟩)]
    exact hx.2 _

/-- Each vector of rank gains on an upper segment of a finite priority order is extreme in the full
polymatroid. -/
theorem select_extreme (hg : IsRank g) {d : Finset E} (up : Upper d) :
    select g d ∈ (poly g).extremePoints ℝ := by
  refine ⟨select_mem hg d, ?_⟩
  intro x hx y hy seg
  obtain ⟨u, v, hu, hv, one, eq⟩ := seg
  have tight (i : E) (hi : i ∈ d) : ∑ j ∈ tail i, x j = g (tail i) := by
    apply tight_left hu hv one (hx.2 _) (hy.2 _)
    rw [← sum_mix, eq, select_tight hg up hi]
  funext i
  rw [select]
  split
  · rename_i hi
    have rest : ∑ j ∈ (tail i).erase i, x j = g ((tail i).erase i) := by
      rw [erase_tail]
      split
      · exact tight _ (up i hi _ (le_next i))
      · simp [hg.empty]
    rw [marginal, ← tight i hi, ← rest,
      ← add_sum_erase (tail i) x (mem_tail.mpr le_rfl), add_sub_cancel_right]
  · rename_i hi
    have z : u * x i + v * y i = 0 := (congrFun eq i).trans (ite_eq_right hi)
    by_contra ne
    exact (add_pos_of_pos_of_nonneg (mul_pos hu ((hx.1 i).lt_of_ne (Ne.symm ne)))
      (mul_nonneg hv.le (hy.1 i))).ne' z

end
end Vohra.Polymatroid
