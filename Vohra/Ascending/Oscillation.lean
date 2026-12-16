module

public import Vohra.Ascending.Harmonic

@[expose] public section

/-! Pages 102–103. A fully specified infinite sequence for two identical
unit-demand buyers and two items. The price updates here are projected
item-price subgradient steps, not personalized i-Bundle bids. -/

namespace Vohra.Ascending.Oscillation
open Finset Filter Topology Lagrange
noncomputable section

abbrev Prices := Bool → ℝ
abbrev Choices := Bool → Bool

def pair (x y : ℝ) : Prices := fun j => if j then y else x
def value : Prices := pair 2 1

def demandCount (d : Choices) (j : Bool) := (univ.filter fun i => d i = j).card
def Feasible (d : Choices) := ∀ j, demandCount d j ≤ 1

def Best (p : Prices) (j : Bool) :=
  0 ≤ value j - p j ∧ ∀ x, value x - p x ≤ value j - p j

def next (p : Prices) (d : Choices) (δ : ℝ) : Prices :=
  fun j => max (p j + δ * ((demandCount d j : ℝ) - 1)) 0

def Round (p : Prices) (j : Bool) (δ : ℝ) (q : Prices) :=
  Best p j ∧ next p (fun _ => j) δ = q

def increment : ℕ → ℝ
  | 0 => 1
  | 1 => 1/2
  | 2 => 1/4
  | n+3 => harmonic (n/2 + 3)

def prices : ℕ → Prices
  | 0 => 0
  | 1 => pair 1 0
  | 2 => pair (3/2) 0
  | n+3 => if n % 2 = 0 then pair (5/4) (1/4) else
      pair (5/4 + harmonic (n/2 + 3)) (1/4 - harmonic (n/2 + 3))

def choice : ℕ → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | n+3 => if n % 2 = 0 then false else true

theorem steps : Steps increment := by
  have pos (n : ℕ) : 0 < increment n := by
    match n with
    | 0 | 1 | 2 => norm_num [increment]
    | n+3 => exact harmonic_pos _
  refine ⟨pos, tendsto_order.mpr ⟨?_, ?_⟩, tendsto_atTop.mpr ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans (pos n)
  · intro a ha
    obtain ⟨k, hk⟩ := eventually_atTop.mp (harmonic_steps.vanishes.eventually_lt_const ha)
    filter_upwards [eventually_ge_atTop (2*k+3)] with n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [add_comm 3, increment]
    exact hk _ (by omega)
  · intro a
    have le (n : ℕ) : harmonic (n+1) ≤ increment n := by
      match n with
      | 0 | 1 | 2 => norm_num [harmonic, increment]
      | n+3 => exact harmonic_anti (by omega : n/2+3 ≤ n+3+1)
    filter_upwards [harmonic_steps.diverges.eventually (eventually_ge_atTop (a+1))] with n hn
    have eq := sum_range_succ' harmonic n
    rw [sum_range_succ, show harmonic 0 = 1 by norm_num [harmonic]] at eq
    have bound := sum_le_sum (s := range n) (fun j _ => le j)
    linarith [harmonic_pos n]

private theorem counts (j x : Bool) :
    demandCount (fun _ => j) x = if j = x then 2 else 0 := by
  cases j <;> cases x <;> decide

private theorem left {x y δ : ℝ} (pos : 0 ≤ 2 - x) (wins : 1 - y ≤ 2 - x)
    (price : 0 ≤ x + δ) :
    Round (pair x y) false δ (pair (x+δ) (max (y-δ) 0)) := by
  refine ⟨⟨pos, ?_⟩, ?_⟩
  · rintro (_|_)
    · exact le_rfl
    · exact wins
  · funext j
    cases j <;> norm_num [next, counts, pair, max_eq_left price, sub_eq_add_neg]

private theorem right {x y δ : ℝ} (pos : 0 ≤ 1 - y) (wins : 2 - x ≤ 1 - y)
    (price : 0 ≤ y + δ) :
    Round (pair x y) true δ (pair (max (x-δ) 0) (y+δ)) := by
  refine ⟨⟨pos, ?_⟩, ?_⟩
  · rintro (_|_)
    · exact wins
    · exact le_rfl
  · funext j
    cases j <;> norm_num [next, counts, pair, max_eq_left price, sub_eq_add_neg]

private theorem there {r : ℝ} (pos : 0 < r) (small : r ≤ 1/4) :
    Round (pair (5/4) (1/4)) false r (pair (5/4+r) (1/4-r)) := by
  simpa only [max_eq_left (sub_nonneg.mpr small)] using
    (left (x := 5/4) (y := 1/4) (δ := r) (by norm_num) (by norm_num) (by linarith))

private theorem back {r : ℝ} (pos : 0 < r) :
    Round (pair (5/4+r) (1/4-r)) true r (pair (5/4) (1/4)) := by
  simpa [max_eq_left (by norm_num : (0:ℝ) ≤ 5/4)] using
    (right (x := 5/4+r) (y := 1/4-r) (δ := r) (by linarith) (by linarith) (by linarith))

theorem rounds (n : ℕ) : Round (prices n) (choice n) (increment n) (prices (n+1)) := by
  match n with
  | 0 =>
    have zero : prices 0 = pair 0 0 := by funext x; simp [prices, pair]
    rw [zero]
    simpa [prices, choice, increment, max_eq_right (by norm_num : (0:ℝ)-1 ≤ 0)] using
      (left (x := 0) (y := 0) (δ := 1) (by norm_num) (by norm_num) (by norm_num))
  | 1 =>
    have h := left (x := 1) (y := 0) (δ := 1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [prices, choice, increment, max_def] at h ⊢
    exact h
  | 2 =>
    have h := right (x := 3/2) (y := 0) (δ := 1/4) (by norm_num) (by norm_num) (by norm_num)
    change Round (pair (3/2) 0) true (1/4) (pair (5/4) (1/4))
    norm_num [max_def] at h
    exact h
  | n+3 =>
    rw [show n+3+1 = (n+1)+3 by omega, prices, choice, increment, prices]
    by_cases even : n % 2 = 0
    · rw [ite_eq_left even, ite_eq_left even, ite_eq_right (by omega : (n+1)%2 ≠ 0),
        show (n+1)/2 = n/2 by omega]
      exact there (harmonic_pos _) ((harmonic_anti (show 3 ≤ n/2+3 by omega)).trans
        (by norm_num [harmonic]))
    · rw [ite_eq_right even, ite_eq_right even, ite_eq_left (by omega : (n+1)%2 = 0)]
      exact back (harmonic_pos _)

/-- When two buyers each want at most one item, value the two items at 2 and 1 and maximize
value minus price against a zero outside option, starting prices at zero and adding the step
times excess demand with a zero floor can make both choose the same single item forever even
with positive steps tending to zero with infinite sum. -/
theorem always_conflicted :
    prices 0 = 0 ∧ Steps increment ∧
    ∀ n, Round (prices n) (choice n) (increment n) (prices (n+1)) ∧
      ¬Feasible (fun _ => choice n) := by
  refine ⟨rfl, steps, fun n => ⟨rounds n, fun feasible => ?_⟩⟩
  have h := feasible (choice n)
  simp [counts] at h

end
end Vohra.Ascending.Oscillation
