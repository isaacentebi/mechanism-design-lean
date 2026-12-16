module

public import Vohra.DomainChecks.Signals
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Theorem 4.5.3 concerns more than two bidders. In this example all
three bidders' values increase strictly with all three signals, yet the
second bidder's lead can vanish at the top signal. -/

namespace Vohra.DomainChecks.Signals.Three
open IC IC.Interdependent Function
noncomputable section

abbrev I := Fin 3
local instance : Nonempty S := ⟨z⟩

def common (r : I → S) := (r 0).val + (r 1).val + (r 2).val

def worth : Marginal I S := fun i r => common r +
  if i = 0 then 1 + (r 1).val else if i = 1 then 2 else 0

def winner (r : I → S) : I := if (r 1).val = 1 then 0 else 1

/-- All values on this three-bidder unit cube are nonnegative and strictly
increasing in every signal, including each rival signal. -/
theorem regular : (∀ i r, 0 ≤ worth i r) ∧ allIncreasing worth := by
  constructor
  · intro i r
    have hc : 0 ≤ common r :=
      add_nonneg (add_nonneg (r 0).property.1 (r 1).property.1) (r 2).property.1
    unfold worth
    split_ifs <;> linarith [(r 1).property.1]
  · intro i j r s t st
    have le : s.val < t.val := st
    have hc : common (update r j s) < common (update r j t) := by
      fin_cases j <;> simp [common,st]
    by_cases h : i = 0
    · simp only [worth,h,ite_true]
      have hle : (update r j s 1).val ≤ (update r j t 1).val := by
        by_cases k : (1 : I) = j
        · subst j
          simpa using st.le
        · simp [k]
      linarith
    simp only [worth,ite_eq_right h]
    exact add_lt_add_left hc _

/-- Bidder two is always weakly best and bidder one ties exactly when
bidder two's signal is one, with bidder three always strictly below. -/
theorem top (i : I) (r : I → S) :
    (∀ j, worth j r ≤ worth i r) ↔ i = 1 ∨ (i = 0 ∧ (r 1).val = 1) := by
  constructor
  · intro h
    have h1 := h 1
    fin_cases i <;> norm_num [worth] at h1 <;> norm_num
    linarith [(r 1).property.2]
  · rintro (rfl | ⟨rfl,h⟩) j <;> fin_cases j <;> norm_num [worth] <;>
      linarith [(r 1).property.2]

/-- For three quasilinear bidders with signals s, t and u in [0,1], winning values s+2t+u+1, s+t+u+2
and s+t+u respectively and losing value zero, raising a weak leader’s own signal preserves a weak
lead, yet awarding one object to a highest-valued bidder with ties going to bidder one admits no
ex-post truthful prices because bidder two loses at t = 1. -/
theorem weak_crossing :
    (∀ i r, 0 ≤ worth i r) ∧ allIncreasing worth ∧ Highest worth winner ∧
    weakTop worth ∧ ¬ TopCrossing worth ∧ ¬ ∃ p, EPIC (utility worth) (award winner) p := by
  have high : Highest worth winner := by
    intro r
    apply (top _ _).mpr
    unfold winner
    split <;> simp_all
  have inc := (ordered regular.2).1
  have bad : ¬ ∃ p, EPIC (utility worth) (award winner) p := by
    intro h
    have ho : z ≤ o := show (0 : ℝ) ≤ 1 from zero_le_one
    have e := (wins_iff inc winner).mp h 1 (fun _ => z) z o ho (by norm_num [winner,z])
    norm_num [winner,o] at e
  refine ⟨regular.1,regular.2,high,?_,fun h => bad (top_crossing inc h high),bad⟩
  intro i r s t _ h
  rw [top] at h ⊢
  rcases h with rfl | ⟨rfl,h⟩
  · exact .inl rfl
  · exact .inr ⟨rfl,by simpa using h⟩

end
end Vohra.DomainChecks.Signals.Three
