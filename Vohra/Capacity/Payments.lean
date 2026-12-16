module

public import Vohra.Capacity.Incentives

@[expose] public section

/-! Section 6.5.2, pp. 154–156. The outside option fixes the lowest
charge at own gross value when the participation constraint binds. -/

namespace Vohra.Capacity
open IC Optimal Finset
noncomputable section

variable {r k : ℕ} {A P : Menu r k}

theorem next_cast (i : Fin r) : nextType i.castSucc = i.succ := by
  apply le_antisymm (next_le Fin.castSucc_lt_succ)
  exact Nat.succ_le_of_lt (lt_next (Fin.castSucc_lt_succ (i := i)))

theorem level_step {i t : Fin (r + 1)} (h : i < t) :
    level (nextType i) - level i = 1 := by
  let a : Fin r := ⟨i.val, by omega⟩
  have he : i = a.castSucc := rfl
  rw [he, next_cast]
  simp [level]

/-- On finite grids of integer unit values and capacities starting at 1, the discrete envelope
charge for any quantity table equals unit value times own quantity minus the sum of quantities at
all lower values at the same capacity (6.5.10). -/
theorem tariff_eq (A : Menu r k) (i : Fin (r + 1)) (j : Fin (k + 1)) :
    tariff A (i,j) = level i * A (i,j) - ∑ a with a < i, A (a,j) := by
  rw [tariff, price_eq]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [level_step (mem_filter.mp ha).2, one_mul]
  rfl

/-- On finite grids of integer unit values and capacities starting at 1, with units valued only up
to true capacity and quantities within reported capacity, the discrete envelope charge equals
gross value minus the sum of the gains from raising unit value by one at each lower report’s fixed
quantity and the same capacity (6.5.10). -/
theorem tariff_values (ha : Bounded A) (i : Fin (r + 1)) (j : Fin (k + 1)) :
    tariff A (i,j) = value (i,j) (A (i,j)) -
      ∑ a with a < i, (value (nextType a,j) (A (a,j)) - value (a,j) (A (a,j))) := by
  rw [tariff_eq, value_eq ha le_rfl]
  congr 1
  apply sum_congr rfl
  intro a e
  rw [value_eq (s := (a,j)) (t := (nextType a,j)) ha le_rfl, value_eq ha le_rfl, ← sub_mul]
  dsimp only
  rw [level_step (mem_filter.mp e).2, one_mul]

@[simp] theorem tariff_bottom (A : Menu r k) (j : Fin (k + 1)) :
    tariff A (0,j) = A (0,j) := by
  rw [tariff_eq, level_zero, one_mul, sum_eq_zero, sub_zero]
  intro a ha
  exact (not_lt.mpr (Fin.zero_le a) (mem_filter.mp ha).2).elim

theorem tariff_step (A : Menu r k) (i : Fin r) (j : Fin (k + 1)) :
    tariff A (i.succ,j) - tariff A (i.castSucc,j) =
      level i.succ * (A (i.succ,j) - A (i.castSucc,j)) := by
  have h := charge_step (linear level) (column A j) i.castSucc
  rw [next_cast] at h
  rw [mul_sub]
  exact h

def previous (A : Menu r k) (i : Fin (r + 1)) (j : Fin (k + 1)) : ℝ :=
  Fin.cases 0 (fun a => A (a.castSucc,j)) i

/-- On finite grids of integer unit values and capacities starting at 1, taking zero quantity at
value 0, the discrete envelope charge for any quantity table sums each value up to the report
times the change in quantity from the previous value at that capacity (6.5.10). -/
theorem tariff_changes (A : Menu r k) (i : Fin (r + 1)) (j : Fin (k + 1)) :
    tariff A (i,j) = ∑ a with a ≤ i, level a * (A (a,j) - previous A a j) := by
  induction i using Fin.induction with
  | zero =>
    have he : univ.filter (fun a : Fin (r + 1) => a ≤ 0) = {0} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => le_antisymm h (Fin.zero_le _), fun h => h.le⟩
    rw [he]
    simp [previous]
  | succ i ih =>
    have he : univ.filter (fun a => a ≤ i.succ) =
        insert i.succ (univ.filter (fun a => a ≤ i.castSucc)) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun h => h.eq_or_lt.imp_right Nat.le_of_lt_succ,
        fun h => h.elim Eq.le (fun e => e.trans i.castSucc_le_succ)⟩
    rw [he, sum_insert (by simp [not_le.mpr Fin.castSucc_lt_succ]), ← ih]
    simp only [previous, Fin.cases_succ]
    linarith [tariff_step A i j]

theorem tariff_voluntary (ha : Bounded A) (hn : ∀ t, 0 ≤ A t) :
    Voluntary A (tariff A) := by
  rintro ⟨i,j⟩
  unfold table
  rw [value_eq ha le_rfl, tariff_eq, sub_sub_cancel]
  exact sum_nonneg fun _ _ => hn _

theorem tariff_bind (ha : Bounded A) (i : Fin r) (j : Fin (k + 1)) :
    value (i.succ,j) (A (i.succ,j)) - tariff A (i.succ,j) =
      value (i.succ,j) (A (i.castSucc,j)) - tariff A (i.castSucc,j) := by
  rw [value_eq ha le_rfl, value_eq (s := (i.castSucc,j)) (t := (i.succ,j)) ha le_rfl]
  dsimp only
  linarith [tariff_step A i j]

theorem tariff_vertical (ha : Bounded A)
    (hc : ∀ i, Monotone (fun j => A (i,j))) : VerticalDown A (tariff A) := by
  intro i j j' h
  rw [prefers_iff ha h, tariff_eq, tariff_eq, sub_sub_cancel, sub_sub_cancel]
  exact sum_le_sum fun a _ => hc a h

/-- On finite grids of private integer unit values and capacities starting at 1, with risk-neutral
quasilinear payoffs up to true capacity and no overstating capacity, nonnegative interim
quantities within reported capacity that never fall in either coordinate admit discrete envelope
charges that make honesty optimal, give each type at least zero payoff and make every one-step
understatement of value break even. -/
theorem tariff_implements (ha : Bounded A) (hn : ∀ t, 0 ≤ A t) (hm : Monotone A) :
    Truthful A (tariff A) ∧ Voluntary A (tariff A) ∧
      ∀ (i : Fin r) j, value (i.succ,j) (A (i.succ,j)) - tariff A (i.succ,j) =
        value (i.succ,j) (A (i.castSucc,j)) - tariff A (i.castSucc,j) := by
  have hh := tariff_horizontal ha (fun _ _ _ h => hm ⟨h,le_rfl⟩)
  have hv := tariff_vertical ha (fun _ _ _ h => hm ⟨le_rfl,h⟩)
  exact ⟨(truthful_iff ha).mpr ⟨hh,hv⟩, tariff_voluntary ha hn, tariff_bind ha⟩

/-- On finite grids of private integer unit values and capacities starting at 1, with quasilinear
payoffs up to true capacity and quantities at most reported capacity, deterring one-step
understatements of value and giving value 1 at least zero payoff at every capacity bounds each
charge by its discrete envelope price even if quantities fall. -/
theorem tariff_upper (ha : Bounded A) (hd : HDown A P)
    (hp : ∀ j, P (0,j) ≤ A (0,j)) (t : Bid r k) : P t ≤ tariff A t := by
  obtain ⟨i,j⟩ := t
  induction i using Fin.induction with
  | zero => rw [tariff_bottom]; exact hp j
  | succ i ih =>
    have h := (prefers_iff (s := (i.castSucc,j)) (t := (i.succ,j)) ha le_rfl).mp (hd i j)
    dsimp only at h
    linarith [tariff_step A i j, ih]

theorem first_participation (ha : Bounded A) (hp : Voluntary A P) (j : Fin (k + 1)) :
    P (0,j) ≤ A (0,j) := by
  have h := hp (0,j)
  unfold table at h
  rw [value_eq ha le_rfl, level_zero, one_mul] at h
  exact sub_nonneg.mp h

end
end Vohra.Capacity
