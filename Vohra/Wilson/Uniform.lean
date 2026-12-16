module

public import Vohra.Wilson.Paths

@[expose] public section

/-! Page 149. Lean's indices in Fin n start at zero.
The book's one-based radius index is `index i`. -/

namespace Vohra.Wilson.Uniform
open Finset Optimal
noncomputable section

variable {n : ℕ}

def index (i : Fin n) : ℝ := (i.val : ℝ) + 1
def radius (i : Fin n) : ℝ := index i / n
def mass (i : Fin n) : ℝ := 2 * index i / (n * ((n : ℝ) + 1))
def marginal (i : Fin n) : ℝ :=
  (3 * index i + 1) / (2 * n) - (n + 1 : ℝ) / (2 * index i)
def lengthAt (i : Fin n) : ℝ :=
  max 0 ((2 * index i ^ 2 + index i * (index i + 1) - n * ((n : ℝ) + 1)) /
    (2 * index i * n))

theorem index_pos (i : Fin n) : 0 < index i := by
  unfold index
  positivity

theorem size_pos (i : Fin n) : (0 : ℝ) < n := by exact_mod_cast i.pos

theorem mass_pos (i : Fin n) : 0 < mass i := by
  have := size_pos i
  have := index_pos i
  unfold mass
  positivity

theorem radius_pos (i : Fin n) : 0 < radius i := div_pos (index_pos i) (size_pos i)

theorem index_strict : StrictMono (@index n) := by
  intro i j h
  exact add_lt_add_left (Nat.cast_lt.mpr (Fin.lt_def.mp h)) 1

theorem radius_strict : StrictMono (@radius n) := by
  intro i j h
  exact div_lt_div_of_pos_right (index_strict h) (size_pos i)

private theorem partial_sum (n m : ℕ) :
    ∑ j ∈ range m, 2 * ((j : ℝ) + 1) / (n * ((n : ℝ) + 1)) =
      (m : ℝ) * ((m : ℝ) + 1) / (n * ((n : ℝ) + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- On the nonempty uniform polar grid the positive radial masses 2i divided by n(n+1) sum to one. -/
theorem total_mass (hn : 0 < n) : ∑ i : Fin n, mass i = 1 := by
  have h := Fin.sum_univ_eq_sum_range
    (fun j => 2 * ((j : ℝ) + 1) / (n * ((n : ℝ) + 1))) n
  exact h.trans ((partial_sum n n).trans (div_self (by positivity)))

/-- With rings numbered 1 through n at radii i/n and probabilities 2i/[n(n+1)], the cumulative
probability through ring i is i(i+1)/[n(n+1)]. -/
theorem cdf (i : Fin n) :
    ∑ j with j ≤ i, mass j = index i * (index i + 1) / (n * ((n : ℝ) + 1)) := by
  rw [sum_filter]
  have h := Fin.sum_univ_eq_sum_range
    (fun j => if j ≤ i.val then 2 * ((j : ℝ) + 1) / (n * ((n : ℝ) + 1)) else 0) n
  simp only [Fin.le_def, mass, index]
  rw [h, ← sum_filter]
  have hr : (range n).filter (fun j => j ≤ i.val) = range (i.val + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [hr, partial_sum, Nat.cast_add, Nat.cast_one]

theorem tail (i : Fin n) :
    tailMass mass i = 1 - index i * (index i + 1) / (n * ((n : ℝ) + 1)) := by
  rw [← cdf]
  have h := sum_filter_add_sum_filter_not univ (fun j => i < j) mass
  simp only [not_lt, total_mass i.pos] at h
  exact eq_sub_of_add_eq h

private theorem weighted_step (i : Fin n) :
    (radius (nextType i) - radius i) * tailMass mass i = (1 / n : ℝ) * tailMass mass i := by
  by_cases hs : i.val + 1 < n
  · let j : Fin n := ⟨i.val + 1,hs⟩
    have hij : i < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have hnext : nextType i = j :=
      (next_le hij).antisymm (Fin.le_def.mpr (Fin.lt_def.mp (lt_next hij)))
    rw [hnext]
    simp only [radius, index, j, Nat.cast_add, Nat.cast_one]
    ring
  · have he : tailMass mass i = 0 := by
      apply sum_eq_zero
      intro j hj
      have := Fin.lt_def.mp (mem_filter.mp hj).2
      omega
    rw [he, mul_zero, mul_zero]

/-- With rings numbered 1 through n at radii i/n and probabilities 2i/[n(n+1)], the radial virtual
value at ring i is (3i+1)/(2n) minus (n+1)/(2i). -/
theorem virtual_eq : virtual (@mass n) radius = marginal := by
  funext i
  have hi := index_pos i
  have hn := size_pos i
  rw [virtual, weighted_step, tail, radius, mass, marginal]
  field_simp
  ring

/-- With rings numbered 1 through n at radii i/n and probabilities 2i/[n(n+1)], the radial virtual
value rises strictly with the ring number. -/
theorem marginal_strict : StrictMono (@marginal n) := by
  intro i j h
  have hn := size_pos i
  have ha : (3 * index i + 1) / (2 * n) < (3 * index j + 1) / (2 * n) :=
    div_lt_div_of_pos_right (by linarith [index_strict h]) (by positivity)
  have hb : (n + 1 : ℝ) / (2 * index j) ≤ (n + 1 : ℝ) / (2 * index i) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) (index_pos i))
      (mul_le_mul_of_nonneg_left (index_strict h).le (by norm_num))
  unfold marginal
  linarith

theorem length_eq : @lengthAt n = positivePart marginal := by
  funext i
  have hi := index_pos i
  have hn := size_pos i
  unfold lengthAt positivePart marginal
  congr 1
  field_simp
  ring

/-- With rings numbered 1 through n at radii i/n and probabilities 2i/[n(n+1)], Wilson’s length in
equation 6.57 equals the radial virtual value at ring i floored at zero. -/
theorem formula (i : Fin n) :
    lengthAt i = ((n : ℝ) + 1) / (2 * index i) *
      max 0 (2 * index i / (n + 1 : ℝ) * radius i +
        (index i + 1) / (n + 1 : ℝ) * radius i - 1) := by
  have hi := index_pos i
  have hn := size_pos i
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, lengthAt, radius]
  congr 1
  field_simp

/-- For one buyer with private two-good values at radii i/n of probabilities 2i/[n(n+1)] for i
from 1 to n, finitely many angles with positive weights independent of radius, quasilinear
dot-product payoffs and cost equal to half the squared bundle length, the unique truthful profit
maximum over signed bundles with voluntary participation at zero uses radial lengths equal to the
virtual values floored at zero and their discrete envelope prices (6.57). -/
theorem solution {A : Type} [Fintype A] {g angle : A → ℝ} (hg : ∀ a, 0 < g a)
    {q : A → Fin n → ℝ × ℝ} {p : A → Fin n → ℝ} :
    IsOpt radius mass angle g q p ↔ q = aligned angle lengthAt ∧ p = tariff radius lengthAt := by
  have hw : Ironed (@mass n) (virtual mass radius) marginal := by
    rw [virtual_eq]
    exact ⟨marginal_strict.monotone, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rw [length_eq]
  exact grid_solution radius_strict (fun i => (radius_pos i).le) mass_pos hg hw

end
end Vohra.Wilson.Uniform
