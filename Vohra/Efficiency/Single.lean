module

public import Vohra.Efficiency.Groves

@[expose] public section

/-! A single indivisible object. The seller may withhold it for zero. -/

namespace Vohra.Efficiency
open Finset
noncomputable section
variable {I T : Type} [Fintype I] [DecidableEq I]

def single (b : I → T → ℝ) (i : I) (t : T) (a : Option I) : ℝ :=
  if a = some i then b i t else 0

variable {b : I → T → ℝ} {g : (I → T) → Option I} {H : I → (I → T) → ℝ}

@[simp] theorem single_value (b : I → T → ℝ) (r : I → T) (j : I) :
    welfare (single b) r (some j) = b j (r j) := by
  simp [welfare, single]

@[simp] theorem withheld (b : I → T → ℝ) (r : I → T) :
    welfare (single b) r none = 0 := by simp [welfare, single]

@[simp] theorem other_value (b : I → T → ℝ) (i : I) (r : I → T) (j : I) :
    others (single b) i r (some j) = if j = i then 0 else b j (r j) := by
  by_cases h : j = i <;> simp [others, single, h]

@[simp] theorem other_none (b : I → T → ℝ) (i : I) (r : I → T) :
    others (single b) i r none = 0 := by simp [others, single]

/-- §5.1, one object. With finitely many bidders who value only winning and a zero-valued no-sale option, an efficient rule awards the object to a highest nonnegative bid or withholds it only if all bids are nonpositive. -/
theorem highest_value (hg : Efficient (single b) g) (r : I → T) :
    (∀ i, g r = some i → 0 ≤ b i (r i) ∧ ∀ j, b j (r j) ≤ b i (r i)) ∧
    (g r = none → ∀ j, b j (r j) ≤ 0) := by
  constructor
  · intro i hi
    exact ⟨by simpa [hi] using hg r none, fun j => by simpa [hi] using hg r (some j)⟩
  · intro h j
    simpa [h] using hg r (some j)

/-- §5.1, second price. With finitely many private-value bidders who care only about winning one object, a zero-valued no-sale option, an efficient allocation and Clarke pivot charges, losers pay zero and a winner pays the greatest of zero and the other bids. -/
theorem second_price (hg : Efficient (single b) g) (hh : Pivot (single b) H)
    (r : I → T) (i : I) :
    (g r ≠ some i → groves (single b) g H i r = 0) ∧
    (g r = some i → IsGreatest ({0} ∪ {x | ∃ j, j ≠ i ∧ b j (r j) = x})
      (groves (single b) g H i r)) := by
  have he (a : Option I) (h : a ≠ some i) :
      others (single b) i r a = welfare (single b) r a := by
    rw [split_welfare _ i]
    simp [single,h]
  constructor
  · intro h
    apply sub_eq_zero.mpr
    apply le_antisymm _ ((hh i r).2 ⟨g r,rfl⟩)
    obtain ⟨a,ha⟩ := (hh i r).1
    rw [← ha, he _ h]
    by_cases hai : a = some i
    · simpa [hai] using hg r none
    rw [he _ hai]
    exact hg r a
  · intro h
    have pe : groves (single b) g H i r = H i r := by simp [groves, h]
    rw [pe]
    constructor
    · obtain ⟨a,ha⟩ := (hh i r).1
      rw [← ha]
      cases a with
      | none => exact .inl (by simp)
      | some j =>
        by_cases hj : j = i
        · exact .inl (by simp [hj])
        exact .inr ⟨j,hj,by simp [hj]⟩
    · rintro x (hx | ⟨j,hj,rfl⟩)
      · have : x = 0 := hx
        rw [this]
        exact (hh i r).2 ⟨none,by simp⟩
      exact (hh i r).2 ⟨some j,by simp [hj]⟩

end
end Vohra.Efficiency
