module

public import Vohra.Capacity.Knapsack
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! When equal scores are pooled across reported values, the priority
needs just two real coordinates. This works for discrete and continuous
capacities. -/

namespace Vohra.Capacity.Priority
open Finset
noncomputable section

abbrev Key := ℝ ×ₗ ℝ

def points (k : Key) := (ofLex k).1

def demand (k : Key) := max 0 (ofLex k).2

theorem points_monotone : Monotone points := Prod.Lex.monotone_fst_ofLex

theorem demand_nonneg (k : Key) : 0 ≤ demand k := le_max_left _ _

variable {I : Type} [Fintype I]

def order (w c : I → ℝ) (i : I) := toLex (w i,c i)

def serve (Q : ℝ) (w c : I → ℝ) (i : I) :=
  Knapsack.fill Q points demand (order w c) (order w c i)

variable {Q : ℝ} {w c w' c' : I → ℝ}

omit [Fintype I] in
theorem order_demand (w : I → ℝ) (hc : ∀ i, 0 ≤ c i) (i : I) :
    demand (order w c i) = c i := max_eq_right (hc i)

theorem feasible (hq : 0 ≤ Q) (w : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∀ i, 0 ≤ serve Q w c i ∧ serve Q w c i ≤ c i) ∧ ∑ i, serve Q w c i ≤ Q := by
  obtain ⟨hl,hu⟩ := (Knapsack.optimal hq points_monotone demand_nonneg (order w c)).1
  simp only [order_demand w hc] at hl
  exact ⟨hl,hu⟩

/-- For nonnegative supply and capacities, descending scores with higher capacities first at ties and equal shares among identical priorities maximize score-weighted quantity. -/
theorem optimal (hq : 0 ≤ Q) (w : I → ℝ) (y : I → ℝ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ c i) (hs : ∑ i, y i ≤ Q) :
    ∑ i, w i * y i ≤ ∑ i, w i * serve Q w c i := by
  have hc := fun i => (hy i).1.trans (hy i).2
  apply (Knapsack.optimal hq points_monotone demand_nonneg (order w c)).2 y
  exact ⟨fun i => by rw [order_demand w hc]; exact hy i,hs⟩

/-- Increasing one bidder’s score and capacity weakly, while fixing all other reports, cannot reduce the assigned quantity. -/
theorem monotone (Q : ℝ) (i : I) (hw : w i ≤ w' i) (hc : c i ≤ c' i)
    (other : ∀ j, j ≠ i → w' j = w j ∧ c' j = c j) :
    serve Q w c i ≤ serve Q w' c' i := by
  unfold serve
  apply Knapsack.fill_monotone Q points_monotone demand_nonneg
  · exact Prod.Lex.toLex_le_toLex'.mpr ⟨hw,fun _ => hc⟩
  · exact max_le_max le_rfl hc
  intro j hj
  rw [order, order, (other j hj).1, (other j hj).2]

theorem permute (Q : ℝ) (w c : I → ℝ) (i : I) (e : Equiv.Perm I) :
    serve Q (w ∘ e) (c ∘ e) i = serve Q w c (e i) :=
  Knapsack.permute Q points demand (order w c) _ e

end
end Vohra.Capacity.Priority
