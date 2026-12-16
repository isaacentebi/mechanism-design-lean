module

public import Vohra.Optimal.Virtual
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Section 6.5.2, pp. 150–153. Both coordinates start at one in the
book. A Lean index of zero represents one, so the grid has r + 1 values
and k + 1 capacities. A report above the true capacity is unavailable.
The upward vertical comparisons below concern the book's deterministic
table v(A), and are unnecessary for the no-inflation auction. -/

namespace Vohra.Capacity
open IC Optimal
noncomputable section

abbrev Bid (r k : ℕ) := Fin (r + 1) × Fin (k + 1)
abbrev Menu (r k : ℕ) := Bid r k → ℝ

variable {r k n : ℕ}

def level (i : Fin (n + 1)) : ℝ := i.val + 1

@[simp] theorem level_zero : level (0 : Fin (n + 1)) = 1 := by simp [level]

theorem level_pos (i : Fin (n + 1)) : 0 < level i :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

theorem level_strict : StrictMono (@level n) := by
  intro i j h
  exact add_lt_add_left (Nat.cast_lt.mpr h) _

def value (t : Bid r k) (q : ℝ) : ℝ := level t.1 * min q (level t.2)

def Bounded (A : Menu r k) := ∀ t, A t ≤ level t.2

def Prefers (A P : Menu r k) (t s : Bid r k) :=
  value t (A s) - P s ≤ value t (A t) - P t

def Truthful (A P : Menu r k) := ∀ t s, s.2 ≤ t.2 → Prefers A P t s

def Voluntary (A P : Menu r k) := IR (table value A) P

def column (A : Menu r k) (j : Fin (k + 1)) : Fin (r + 1) → ℝ :=
  fun i => A (i,j)

def Horizontal (A P : Menu r k) :=
  ∀ j i i', Prefers A P (i,j) (i',j)

def VerticalDown (A P : Menu r k) :=
  ∀ i j j', j ≤ j' → Prefers A P (i,j') (i,j)

def tariff (A : Menu r k) (t : Bid r k) :=
  price level (column A t.2) t.1

variable {A P : Menu r k} {s t : Bid r k}

theorem value_eq (ha : Bounded A) (h : s.2 ≤ t.2) :
    value t (A s) = level t.1 * A s := by
  rw [value, min_eq_left ((ha s).trans (level_strict.monotone h))]

theorem prefers_iff (ha : Bounded A) (h : s.2 ≤ t.2) :
    Prefers A P t s ↔ level t.1 * A s - P s ≤ level t.1 * A t - P t := by
  rw [Prefers, value_eq ha h, value_eq ha le_rfl]

/-- On the positive value and capacity grid, a larger type values every nonnegative increase in quantity at least as much, even across a capacity cutoff. -/
theorem increasing (hst : s ≤ t) {x y : ℝ} (h : x ≤ y) :
    value s y - value s x ≤ value t y - value t x := by
  unfold value
  rw [← mul_sub, ← mul_sub]
  have hc := level_strict.monotone hst.2
  apply mul_le_mul (level_strict.monotone hst.1) _
    (sub_nonneg.mpr (min_le_min h le_rfl)) (level_pos _).le
  rcases le_total x (level s.2) with hx | hx
  · rw [min_eq_left hx, min_eq_left (hx.trans hc)]
    exact sub_le_sub (min_le_min le_rfl hc) le_rfl
  rw [min_eq_right hx, min_eq_right (hx.trans h), sub_self]
  exact sub_nonneg.mpr (min_le_min h le_rfl)

theorem horizontal_iff (ha : Bounded A) :
    Horizontal A P ↔ ∀ j, Honest (table (linear level) (column A j)) (column P j) := by
  constructor
  · exact fun hp j i i' =>
      (prefers_iff (s := (i',j)) (t := (i,j)) ha le_rfl).mp (hp j i i')
  exact fun hp j i i' =>
    (prefers_iff (s := (i',j)) (t := (i,j)) ha le_rfl).mpr (hp j i i')

/-- On finite grids of positive integer unit values and capacities with value linear up to
capacity, if assigned mean quantities respect capacity and never fall with value, the
cumulative charges deter every change of value report at fixed capacity. -/
theorem tariff_horizontal (ha : Bounded A) (hm : ∀ j, Monotone (column A j)) :
    Horizontal A (tariff A) :=
  (horizontal_iff ha).mpr fun j => price_IC level_strict (hm j)

/-- On finite grids of private integer unit values and capacities starting at 1, with risk-neutral
quasilinear payoffs up to true capacity and interim quantities at most reported capacity, some
real charges deter all value lies at fixed capacity exactly when quantity never falls as value
rises at each capacity (6.5.5). -/
theorem horizontal_implementable (ha : Bounded A) :
    (∃ P, Horizontal A P) ↔ ∀ j, Monotone (column A j) := by
  constructor
  · rintro ⟨P,hP⟩ j
    exact ((horizontal_iff ha).mp hP j).monotone (linear_dd level_strict)
  exact fun hm => ⟨_, tariff_horizontal ha hm⟩

/-- On finite grids of private integer unit values and capacities starting at 1, with quasilinear
payoffs up to true capacity and quantities at most reported capacity, understating capacity and
changing value in either direction cannot pay if understating capacity alone cannot pay and a type
with that smaller capacity and the original value cannot gain by the proposed value lie (6.5.6 and
6.5.7). -/
theorem diagonal (ha : Bounded A) {i i' : Fin (r + 1)} {j j' : Fin (k + 1)}
    (hj : j ≤ j') (hv : Prefers A P (i,j') (i,j)) (hh : Prefers A P (i,j) (i',j)) :
    Prefers A P (i,j') (i',j) := by
  rw [prefers_iff (s := (i',j)) (t := (i,j)) ha le_rfl] at hh
  rw [prefers_iff ha hj] at hv ⊢
  exact hh.trans hv

/-- On finite grids of private integer unit values and capacities starting at 1, with quasilinear
payoffs up to true capacity, quantities at most reported capacity and no overstating capacity,
honesty is optimal exactly when neither lying about value alone nor understating capacity alone
can improve the payoff. -/
theorem truthful_iff (ha : Bounded A) :
    Truthful A P ↔ Horizontal A P ∧ VerticalDown A P := by
  constructor
  · exact fun h => ⟨fun _ _ _ => h _ _ le_rfl, fun _ _ _ hj => h _ _ hj⟩
  rintro ⟨hh,hv⟩ ⟨i,j'⟩ ⟨i',j⟩ hj
  exact diagonal ha hj (hv _ _ _ hj) (hh _ _ _)

/-- In a deterministic table with quasilinear payoffs from units valued only up to capacity, along
any finite sequence of positive integer types where unit value, capacity and assigned quantity
never fall, checking neighboring reports in either direction suffices for all comparisons in that
direction, including upward capacity comparisons in the table (6.5.8). -/
theorem adjacent_axis {f : Fin (n + 1) → Bid r k} (ht : Monotone f)
    (ha : Monotone (A ∘ f)) :
    ((∀ i : Fin n, Prefers A P (f i.succ) (f i.castSucc)) ↔
      ∀ i j, i ≤ j → Prefers A P (f j) (f i)) ∧
    ((∀ i : Fin n, Prefers A P (f i.castSucc) (f i.succ)) ↔
      ∀ i j, i ≤ j → Prefers A P (f i) (f j)) := by
  refine ⟨⟨?_, fun h i => h _ _ i.castSucc_le_succ⟩, ⟨?_, fun h i => h _ _ i.castSucc_le_succ⟩⟩
  · intro h i j hij
    induction j using Fin.induction with
    | zero =>
      rw [le_antisymm hij (Fin.zero_le i)]
      exact le_rfl
    | succ j ih =>
      rcases hij.eq_or_lt with rfl | lt
      · exact le_rfl
      have le : i ≤ j.castSucc := Nat.le_of_lt_succ lt
      have k := increasing (ht j.castSucc_le_succ) (ha le)
      unfold Function.comp at k
      specialize ih le
      specialize h j
      unfold Prefers at *
      linarith
  · intro h i j hij
    induction j using Fin.induction with
    | zero =>
      rw [le_antisymm hij (Fin.zero_le i)]
      exact le_rfl
    | succ j ih =>
      rcases hij.eq_or_lt with rfl | lt
      · exact le_rfl
      have le : i ≤ j.castSucc := Nat.le_of_lt_succ lt
      have k := increasing (ht le) (ha j.castSucc_le_succ)
      unfold Function.comp at k
      specialize ih le
      specialize h j
      unfold Prefers at *
      linarith

/-- For two types on a finite grid of positive integer unit values and capacities with quasilinear
payoffs from units valued only up to capacity, if one has at least as high a value, capacity and
assigned quantity as the other and is indifferent to claiming the other’s report, the reverse lie
cannot pay (6.5.9). -/
theorem binding_reverse (h : s ≤ t) (ha : A s ≤ A t)
    (hb : value t (A t) - P t = value t (A s) - P s) :
    Prefers A P s t := by
  unfold Prefers
  linarith [increasing h ha]

def HDown (A P : Menu r k) :=
  ∀ (i : Fin r) j, Prefers A P (i.succ,j) (i.castSucc,j)

def HUp (A P : Menu r k) :=
  ∀ (i : Fin r) j, Prefers A P (i.castSucc,j) (i.succ,j)

def VDown (A P : Menu r k) :=
  ∀ i (j : Fin k), Prefers A P (i,j.succ) (i,j.castSucc)

/-- On finite grids of private integer unit values and capacities starting at 1, with quasilinear
payoffs up to true capacity, no overstating capacity and quantities at most reported capacity that
never fall in either coordinate, truthfulness is equivalent to deterring each one-step value lie
in either direction and each one-step capacity understatement. -/
theorem adjacent_iff (ha : Bounded A) (hm : Monotone A) :
    Truthful A P ↔ HDown A P ∧ HUp A P ∧ VDown A P := by
  constructor
  · exact fun h => ⟨fun _ _ => h _ _ le_rfl, fun _ _ => h _ _ le_rfl,
      fun _ j => h _ _ j.castSucc_le_succ⟩
  rintro ⟨hd,hu,hv⟩
  apply (truthful_iff ha).mpr
  constructor
  · intro j i i'
    have m : Monotone (fun i => (i,j) : Fin (r + 1) → Bid r k) :=
      fun _ _ h => ⟨h,le_rfl⟩
    have ax := adjacent_axis (P := P) m (hm.comp m)
    rcases le_total i i' with l | l
    · exact ax.2.mp (fun a => hu a j) _ _ l
    exact ax.1.mp (fun a => hd a j) _ _ l
  intro i
  have m : Monotone (fun j => (i,j) : Fin (k + 1) → Bid r k) :=
    fun _ _ h => ⟨le_rfl,h⟩
  exact (adjacent_axis m (hm.comp m)).1.mp (fun j => hv i j)

end
end Vohra.Capacity
