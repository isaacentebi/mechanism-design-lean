module

public import Vohra.BinaryMenu.Prices
public import Vohra.Examples

@[expose] public section

/-! The boundary of page 45's claim. Assign the rows of Example 11
according to three groups of outcomes. Repeated rows cause no difficulty. -/

namespace Vohra.BinaryMenu
open Set IC Examples
noncomputable section

variable {T A : Type}

/-- Each type values outcomes by the Example 11 row for its assigned group. -/
def threeValues (g : T → A) (group : A → Fin 3) (t : T) (a : A) : ℝ :=
  ex11Value (group (g t)) (group a)

/-- If a rule reaches all three groups of outcomes and types assigned to the respective groups
value them at (2,3,0), (0,2,3) and (3,0,2), no pair gains in total by swapping outcomes, yet three
cyclic lies raise total value minus charges by 3 under every price schedule (Example 11). -/
theorem three_outcomes {g : T → A} {group : A → Fin 3}
    (hit : Function.Surjective (group ∘ g)) :
    let v := threeValues g group
    Geometry.Pairwise univ v g ∧ ¬Implementable (table v g) ∧
      ∃ x y z, ∀ p : T → ℝ, gain (table v g) p x y + gain (table v g) p y z +
        gain (table v g) p z x = 3 := by
  intro v
  obtain ⟨x, hx⟩ := hit 0
  obtain ⟨y, hy⟩ := hit 1
  obtain ⟨z, hz⟩ := hit 2
  simp only [Function.comp_apply] at hx hy hz
  have cycle (p : T → ℝ) : gain (table v g) p x y + gain (table v g) p y z +
      gain (table v g) p z x = 3 := by
    norm_num [gain, table, v, threeValues, hx, hy, hz, ex11Value]
    ring
  refine ⟨?_, ?_, x, y, z, cycle⟩
  · intro s _ t _
    have h := (Rat.cast_nonneg (K := ℝ)).mpr (allPairs11 (group (g s)) (group (g t)))
    simp only [arc, ex11, table, id_eq, Rat.cast_add, Rat.cast_sub] at h
    unfold v threeValues
    linarith
  · rintro ⟨p, hp⟩
    have le (s t : T) : gain (table v g) p s t ≤ 0 := sub_nonpos.mpr (hp s t)
    linarith [le x y, le y z, le z x, cycle p]

/-- For a fixed rule on any type space, the absence of gains in combined value from pairwise swaps
guarantees that real charges can make honesty maximize value minus charge for every choice of
private values exactly when the rule attains at most two outcomes (page 45). -/
theorem sharp_iff (g : T → A) :
    (∀ v : T → A → ℝ, Geometry.Pairwise univ v g → Implementable (table v g)) ↔
      (range g).encard ≤ 2 := by
  classical
  refine ⟨?_, fun few _ => (binary_iff few).mpr⟩
  intro all
  by_contra! many
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_encard_iff_nontrivial.mp
    (lt_trans (by norm_num) many)
  have miss : ¬ range g ⊆ {a, b} :=
    fun sub => many.not_ge ((encard_mono sub).trans_eq (encard_pair ab))
  obtain ⟨c, hc, other⟩ := not_subset.mp miss
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at other
  let group (i : A) : Fin 3 := if i = a then 0 else if i = b then 1 else 2
  have hit : Function.Surjective (group ∘ g) := by
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    obtain ⟨z, hz⟩ := hc
    intro i
    fin_cases i
    · exact ⟨x, by simp [group, hx]⟩
    · exact ⟨y, by simp [group, hy, ab.symm]⟩
    · exact ⟨z, by simp [group, hz, other.1, other.2]⟩
  obtain ⟨pair, fail, _⟩ := three_outcomes hit
  exact fail (all _ pair)

end
end Vohra.BinaryMenu
