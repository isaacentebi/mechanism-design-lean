module

public import Vohra.PriceDiscovery.Definition
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The three bidders of pages 107–108 are indexed 0, 1, 2 in Lean.
Each good can also remain unsold. To maximize welfare without one bidder
it suffices to check four ways of dividing the goods between the other two. -/

namespace Vohra.PriceDiscovery.Three
open Efficiency.TwoGoods Efficiency.Packages Finset
noncomputable section

abbrev Bidder := Fin 3
def w : Trio Bidder := ⟨0,1,2,by decide,by decide,by decide⟩
abbrev sale := split w
def other (x : Bundle) : Bundle := (!x.1,!x.2)
def total (v : Profile Bidder) (r : Allocation Bidder) := ∑ i, v i (bundle r i)

variable {v : Profile Bidder} {i j k : Bidder}

private theorem remaining_upper {u : Bundle → ℝ} (hu : Valid u)
    (r : Allocation Bidder) (hij : i ≠ j) : u (bundle r j) ≤ u (other (bundle r i)) := by
  have incl (a : Option Bidder) :
      decide (a = some j) = true → (!decide (a = some i)) = true := by
    intro h
    rw [of_decide_eq_true h]
    simp [hij.symm]
  have mono (x y : Bundle) (hx : x.1 = true → y.1 = true) (hy : x.2 = true → y.2 = true) :
      u x ≤ u y := by
    rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;>
      simp [Valid,noneB,left,right,both] at hu hx hy ⊢ <;> linarith
  exact mono _ _ (incl r.1) (incl r.2)

/-- With three bidders and two goods, the welfare without one bidder equals a proposed bound if
each of the four full divisions respects it and one attains it, assuming free disposal by the
second remaining bidder. -/
theorem pair_value {M : ℝ} (hij : i ≠ j) (herase : univ.erase k = {i,j})
    (hv : Valid (v j)) (upper : ∀ x, v i x + v j (other x) ≤ M)
    (exactAt : ∃ x, v i x + v j (other x) = M) :
    value bundle v (univ.erase k) = M := by
  have sum (r : Allocation Bidder) :
      ∑ a ∈ univ.erase k, v a (bundle r a) = v i (bundle r i) + v j (bundle r j) := by
    simp [herase,hij]
  apply le_antisymm
  · obtain ⟨r,hr⟩ := attains bundle v (univ.erase k)
    rw [hr,sum]
    exact (add_le_add_right (remaining_upper hv r hij) _).trans (upper _)
  · obtain ⟨x,hx⟩ := exactAt
    let r : Allocation Bidder :=
      (if x.1 then some i else some j, if x.2 then some i else some j)
    have h : bundle r i = x ∧ bundle r j = other x := by
      rcases x with ⟨_|_,_|_⟩ <;> simp [bundle,r,other,hij,hij.symm]
    have hl := assignment_le bundle v (univ.erase k) r
    rwa [sum,h.1,h.2,hx] at hl

private theorem single (h : ∀ i, Valid (v i)) (r : Allocation Bidder)
    (i : Bidder) (hr : ∀ j, j ≠ i → bundle r j = noneB) : total v r ≤ v i both := by
  unfold total
  rw [sum_eq_single i]
  · have hv := h i
    generalize bundle r i = x
    rcases x with ⟨_|_,_|_⟩ <;> simp [Valid,noneB,left,right,both] at hv ⊢ <;> linarith
  · intro j _ hj
    rw [hr j hj,(h j).1]
  · simp

theorem separate (h : ∀ i, Valid (v i)) (hij : i ≠ j) :
    total v (some i,some j) = v i left + v j right := by
  have e : ∑ a ∈ ({i,j} : Finset Bidder), v a (bundle (some i,some j) a) =
      total v (some i,some j) := by
    refine sum_subset (subset_univ _) ?_
    intro k _ hk
    simp at hk
    have hz : bundle (some i,some j) k = noneB := by
      simp [bundle,Ne.symm hk.1,Ne.symm hk.2]
    rw [hz,(h k).1]
  rw [← e]
  simp [hij,hij.symm,bundle,left,right]

theorem sale_total (h : ∀ i, Valid (v i)) :
    total v sale = v 2 left + v 1 right := separate h (show (2 : Bidder) ≠ 1 by decide)

theorem together_total (h : ∀ i, Valid (v i)) :
    total v (together w) = v 0 both := by
  unfold total
  rw [sum_eq_single (0 : Bidder)]
  · rfl
  · intro i _ hi
    have he : bundle (together w) i = noneB := by simp [together,w,bundle,hi.symm]
    rw [he,(h i).1]
  · simp

private theorem other_bound {L : ℝ → Prop} (h : ∀ i, Valid (v i))
    (small : ∀ {x y}, x ≤ y → L y → L x) (hs : ∀ i, L (v i both))
    (hd : ∀ i j, i ≠ j → (i,j) ≠ ((2 : Bidder),1) → L (v i left + v j right))
    (r : Allocation Bidder) (hr : r ≠ sale) : L (total v r) := by
  rcases r with ⟨_|i,_|j⟩
  · exact small (single h _ 0 (by intros; simp [bundle])) (hs _)
  · apply small _ (hs j)
    exact single h _ j (by intro k hk; simp [bundle,hk.symm])
  · apply small _ (hs i)
    exact single h _ i (by intro k hk; simp [bundle,hk.symm])
  · by_cases he : i = j
    · subst j
      apply small _ (hs i)
      exact single h _ i (by intro k hk; simp [bundle,hk.symm])
    rw [separate h he]
    exact hd i j he (fun he' => hr (congrArg (fun p => (some p.1,some p.2)) he'))

theorem efficient_sale (h : ∀ i, Valid (v i)) (hs : ∀ i, v i both ≤ v 2 left + v 1 right)
    (hd : ∀ i j, i ≠ j → (i,j) ≠ ((2 : Bidder),1) → v i left + v j right ≤ v 2 left + v 1 right) :
    EfficientAt v sale := by
  intro r
  by_cases hr : r = sale
  · exact hr ▸ le_rfl
  change total v r ≤ total v sale
  rw [sale_total h]
  exact other_bound (L := (· ≤ v 2 left + v 1 right)) h le_trans hs hd r hr

/-- If every single bidder's pair value and every other split are strictly worse than selling
the first good to bidder three and the second to bidder two, that sale is uniquely efficient
even when goods may be left unsold. -/
theorem unique_sale (h : ∀ i, Valid (v i)) (hs : ∀ i, v i both < v 2 left + v 1 right)
    (hd : ∀ i j, i ≠ j → (i,j) ≠ ((2 : Bidder),1) → v i left + v j right < v 2 left + v 1 right) :
    ∀ r, EfficientAt v r ↔ r = sale := by
  have better (r : Allocation Bidder) (hr : r ≠ sale) : total v r < total v sale := by
    rw [sale_total h]
    exact other_bound (L := (· < v 2 left + v 1 right)) h lt_of_le_of_lt hs hd r hr
  intro r
  constructor
  · intro hh
    by_contra he
    exact (better r he).not_ge (hh sale)
  · rintro rfl s
    by_cases he : s = sale
    · exact he ▸ le_rfl
    exact (better s he).le

theorem charge_at_sale (h : ∀ i, Valid (v i)) (he : EfficientAt v sale) :
    charge v sale 0 = 0 ∧
    charge v sale 1 = value bundle v (univ.erase 1) - v 2 left ∧
    charge v sale 2 = value bundle v (univ.erase 2) - v 1 right := by
  have e : value bundle v univ = v 2 left + v 1 right := (efficient_sum he).trans (sale_total h)
  have he0 : bundle sale 0 = noneB := by decide
  have he1 : bundle sale 1 = right := by decide
  have he2 : bundle sale 2 = left := by decide
  refine ⟨?_,?_,?_⟩
  · have hv : ∀ i x, 0 ≤ v i x := by
      intro i x
      have hh := h i
      rcases x with ⟨_|_,_|_⟩ <;> simp [Valid,noneB,left,right,both] at hh ⊢ <;> linarith
    have hu := value_mono bundle v hv (erase_subset 0 (univ : Finset Bidder))
    have hl := assignment_le bundle v (univ.erase 0) sale
    have hs := sum_erase_add univ (fun j => v j (bundle sale j)) (mem_univ (0 : Bidder))
    rw [he0,(h 0).1,add_zero,← efficient_sum he] at hs
    rw [charge]
    linarith
  · rw [efficient_charge he,he1,marginal,e]
    ring
  · rw [efficient_charge he,he2,marginal,e]
    ring

end
end Vohra.PriceDiscovery.Three
