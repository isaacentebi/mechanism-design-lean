module

public import Vohra.Capacity.Anonymous
public import Vohra.Capacity.Diagnostics

@[expose] public section

/-! Section 6.5.2, pp. 156–158. The bidders draw independently from the
same joint law. A pair encodes value minus one and capacity minus one.
The entries of each table refer to (1,1), (1,2), (2,1), (2,2) in order. -/

namespace Vohra.CapacityCases
open Capacity Finset
open Optimal (Prior Rule)
noncomputable section

abbrev T := Bid 1 1

def four (a b c d : ℝ) (t : T) : ℝ :=
  if t.1 = 0 then (if t.2 = 0 then a else b) else if t.2 = 0 then c else d

def f : Menu 1 1 := four (1/8) (3/8) (1/4) (1/4)
def w := Diagnostics.printed f

theorem sum2 (g : Fin (1+1) → ℝ) : ∑ i, g i = g 0 + g 1 := Fin.sum_univ_two g
theorem sum4 (g : T → ℝ) : ∑ t, g t = g (0,0) + g (0,1) + (g (1,0) + g (1,1)) := by
  simp only [Fintype.sum_prod_type, sum2]

def F : Prior Bool T where
  mass _ := f
  pos _ := by intro t; unfold f four; split_ifs <;> norm_num
  total _ := by norm_num [sum4, f, four]

/-- For joint masses 1/8, 3/8, 1/4, 1/4, the displayed score using one
minus cumulative joint mass declares only the last type profitable. -/
theorem printed_table : w = four (-6) (-2/3) (-1/2) (1/2) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [w, Diagnostics.printed, cumulative, level, f, four, sum_filter, sum2]

/-- For the same joint masses 1/8, 3/8, 1/4, 1/4, the conditional score
uses the remaining mass in each capacity column and excludes only (1,1). -/
theorem conditional_table : score f = four (-1) (1/3) 2 2 := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [score, Optimal.tailMass, column, level, f, four, sum_filter, sum2]

/-- With this full-support law on values and capacities 1 and 2, the
printed scores increase strictly in the product order of reports. -/
theorem strict_printed : StrictMono w := by
  rw [printed_table]
  rintro ⟨i,j⟩ ⟨k,l⟩ lt
  have h := lt.le.1
  have g := lt.le.2
  have ne := lt.ne
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.le_def] at h <;> norm_num [Fin.le_def] at g <;> norm_num at ne <;> norm_num [four]

/-- All four reports have distinct printed scores under this joint law. -/
theorem no_ties : Function.Injective w := by
  rw [printed_table]
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [four] at e <;> norm_num

/-- With masses 1/8, 3/8, 1/4 and 1/4 on the pairs (1,1), (1,2), (2,1) and (2,2), virtual values
computed within each capacity are nondecreasing in both value and capacity. -/
theorem conditional_mono : Monotone (score f) := by
  rw [conditional_table]
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have a := h.1
  have b := h.2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.le_def] at a <;> norm_num [Fin.le_def] at b <;> norm_num [four]

theorem printed_floor (t : T) : -6 ≤ w t := by
  rw [printed_table]
  unfold four
  split_ifs <;> norm_num

/-- At these joint masses the corrected nonnegative types are exactly those
whose printed score is at least −1. -/
theorem cutoff (t : T) : 0 ≤ score f t ↔ -1 ≤ w t := by
  rw [conditional_table, printed_table]
  unfold four
  split_ifs <;> norm_num

/-- After breaking a tie in conditional scores by value and then capacity,
the conditional ranking coincides with the strictly ordered printed scores. -/
theorem conditional_order (s t : T) :
    rank (score f) s < rank (score f) t ↔ w s < w t := by
  rw [conditional_table, printed_table]
  obtain ⟨i,j⟩ := s
  obtain ⟨k,l⟩ := t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [rank, Prod.Lex.toLex_lt_toLex, four, Fin.lt_def]

def shifted (c : ℝ) (t : T) := w t - c

theorem shifted_mono (c : ℝ) : Monotone (shifted c) :=
  fun _ _ h => sub_le_sub (strict_printed.monotone h) le_rfl

theorem shifted_order (c : ℝ) (s t : T) :
    rank (shifted c) s < rank (shifted c) t ↔ w s < w t := by
  simp only [rank, Prod.Lex.toLex_lt_toLex, shifted, sub_lt_sub_iff_right,
    sub_left_inj]
  by_cases h : w s = w t
  · rw [no_ties h]
    simp
  simp [h]

end
end Vohra.CapacityCases
