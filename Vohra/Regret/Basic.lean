module

public import Vohra.IC.Checker

@[expose] public section

/-! Chapters 3–4. A quantitative form of the incentive test.
Regret is the largest gain from changing a report, with the option
to report honestly. All comparisons use the same price vector. -/

namespace Vohra.Regret
open IC Checker Finset
variable {n : ℕ}

/-- A real charge vector limits every unilateral reporting gain to e. -/
def Bound (U : Input n) (e : ℝ) (p : Fin n → ℝ) : Prop :=
  ∀ t s, gain (realTable U) p t s ≤ e

/-- A bound on every gain from a misreport is equivalent to allowing
that much slack on each price inequality of a finite rational table. -/
theorem bound_iff {U : Input n} {e : ℝ} {p : Fin n → ℝ} :
    Bound U e p ↔ ∀ i j, p j ≤ p i + (↑(arc U i j) : ℝ) + e := by
  simp only [Bound, gain, realTable, arc, Rat.cast_sub]
  constructor
  · intro h i j
    linarith [h j i]
  intro h i j
  linarith [h j i]

/-- The cheapest cost of exactly k edges ending at i, with starting
cost U j j at source j, the participation bound for that type. -/
def cost (U : Input n) : ℕ → Fin n → ℚ
  | 0, i => U i i
  | k+1, i => univ.inf' ⟨i,mem_univ i⟩ fun j => cost U k j + arc U j i

theorem cost_step (U : Input n) (k : ℕ) (i j : Fin n) :
    cost U (k+1) i ≤ cost U k j + arc U j i := by
  rw [cost]
  exact inf'_le _ (mem_univ j)

theorem cost_eq (U : Input n) (k : ℕ) (i : Fin n) :
    ∃ j, cost U (k+1) i = cost U k j + arc U j i := by
  rw [cost]
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' (s := univ) ⟨i,mem_univ i⟩
    (fun j => cost U k j + arc U j i)
  exact ⟨j,hj⟩

noncomputable def adjusted (U : Input n) (e : ℝ) (k : ℕ) (i : Fin n) :=
  (cost U k i : ℝ) + k * e

theorem adjusted_step (U : Input n) (e : ℝ) (k : ℕ) (i j : Fin n) :
    adjusted U e (k+1) i ≤ adjusted U e k j + (↑(arc U j i) : ℝ) + e := by
  have h := (Rat.cast_le (K := ℝ)).mpr (cost_step U k i j)
  rw [Rat.cast_add] at h
  simp only [adjusted, Nat.cast_add, Nat.cast_one]
  linarith

theorem adjusted_eq (U : Input n) (e : ℝ) (k : ℕ) (i : Fin n) :
    ∃ j, adjusted U e (k+1) i = adjusted U e k j + (↑(arc U j i) : ℝ) + e := by
  obtain ⟨j,hj⟩ := cost_eq U k i
  exact ⟨j,by simp only [adjusted,hj,Rat.cast_add,Nat.cast_add,Nat.cast_one]; ring⟩

end Vohra.Regret
