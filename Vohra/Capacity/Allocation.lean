module

public import Vohra.Capacity.Knapsack
public import Vohra.Capacity.Revenue
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Section 6.5.2, Theorem 6.5.11. Break score ties by higher
marginal value and then higher capacity. Equal reports with equal
scores receive equal amounts. Supply may be withheld. -/

namespace Vohra.Capacity
open Optimal Function Finset
noncomputable section

abbrev Rank (r k : ℕ) := ℝ ×ₗ (Fin (r + 1) ×ₗ Fin (k + 1))

variable {r k : ℕ} {I : Type}

def rank (w : Menu r k) (t : Bid r k) : Rank r k := toLex (w t,toLex t)

def points (a : Rank r k) := (ofLex a).1

def demand (a : Rank r k) := level (ofLex (ofLex a).2).2

theorem points_monotone : Monotone (@points r k) := Prod.Lex.monotone_fst_ofLex

theorem demand_nonneg (a : Rank r k) : 0 ≤ demand a := (level_pos _).le

theorem rank_monotone {w : Menu r k} (h : Monotone w) : Monotone (rank w) := by
  intro s t e
  apply Prod.Lex.toLex_le_toLex'.mpr
  exact ⟨h e,fun _ => Prod.Lex.toLex_le_toLex'.mpr ⟨e.1,fun _ => e.2⟩⟩

def priority (w : I → Menu r k) (b : I → Bid r k) (i : I) := rank (w i) (b i)

variable [Fintype I]

def allocate (Q : ℝ) (w : I → Menu r k) : Rule I (Bid r k) :=
  fun b i => Knapsack.fill Q points demand (priority w b) (priority w b i)

def Feasible (Q : ℝ) (x : Rule I (Bid r k)) :=
  ∀ b, (∀ i, 0 ≤ x b i ∧ x b i ≤ level (b i).2) ∧ ∑ i, x b i ≤ Q

variable {Q : ℝ} {w : I → Menu r k} {x : Rule I (Bid r k)}

theorem feasible (hq : 0 ≤ Q) (w : I → Menu r k) : Feasible Q (allocate Q w) :=
  fun b => (Knapsack.optimal hq points_monotone demand_nonneg (priority w b)).1

/-- At each profile and for any nonnegative divisible supply, the descending rule maximizes weighted quantity over all nonnegative assignments respecting supply and capacity, including when some scores are negative. -/
theorem profile_optimal (hq : 0 ≤ Q) (w : I → Menu r k) (b : I → Bid r k) (y : I → ℝ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ level (b i).2) (hs : ∑ i, y i ≤ Q) :
    ∑ i, w i (b i) * y i ≤ ∑ i, w i (b i) * allocate Q w b i :=
  (Knapsack.optimal hq points_monotone demand_nonneg (priority w b)).2 y ⟨hy,hs⟩

/-- With common scores, the descending allocation rule is anonymous at every report profile. -/
theorem anonymous (Q : ℝ) (w : Menu r k) (b : I → Bid r k) (e : Equiv.Perm I) (i : I) :
    allocate Q (fun _ => w) (b ∘ e) i = allocate Q (fun _ => w) b (e i) :=
  Knapsack.permute Q points demand (priority (fun _ => w) b) _ e

variable [DecidableEq I]

/-- With scores nondecreasing in both coordinates, each bidder's quantity is nondecreasing in the reported pair for every fixed profile of the others. -/
theorem allocate_monotone (Q : ℝ) (hw : ∀ i, Monotone (w i)) (i : I) (b : I → Bid r k) :
    Monotone (offers (allocate Q w) i b) := by
  intro s t hst
  unfold offers allocate
  apply Knapsack.fill_monotone Q points_monotone demand_nonneg
  · simp only [priority, update_self]
    exact rank_monotone (hw i) hst
  · simp only [priority, update_self]
    exact level_strict.monotone hst.2
  intro j hj
  simp [priority, update_of_ne hj]

/-- For independent bidders on a finite value and capacity grid with positive type probabilities and
scores nondecreasing in both coordinates, the descending priority rule gives each bidder a
nondecreasing interim quantity in both reports. -/
theorem interim_monotone (F : Prior I (Bid r k)) (Q : ℝ)
    (hw : ∀ i, Monotone (w i)) (i : I) : Monotone (F.interim (allocate Q w) i) :=
  fun _ _ h => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (allocate_monotone Q hw i b h) (F.prob_pos b).le

theorem weighted_best (F : Prior I (Bid r k)) (hq : 0 ≤ Q) (w : I → Menu r k)
    (hx : Feasible Q x) : F.weighted w x ≤ F.weighted w (allocate Q w) :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (profile_optimal hq w b _ (hx b).1 (hx b).2) (F.prob_pos b).le

end
end Vohra.Capacity
