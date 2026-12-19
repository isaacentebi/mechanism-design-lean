module

public import Vohra.Challenge.Incentives

@[expose] public section

/-! A restricted comparison and the full comparison answer different questions.
The latter treats every agent as a physically feasible recipient. -/

namespace Vohra.Challenge
open Regret Profiles Function
variable {m n : ℕ} (E : Edges m) (h : Fin m) (v : Fin n → ℚ)

/-- With one seat and no spillovers, the total value of any agent receiving the seat
is that agent's own reported rational value. -/
theorem total_eq (r : Profile m n) (i : Fin m) :
    total (market E h v) r i = v (r i) := by
  simp [total, market]

/-- At every profile on a common finite rational value grid, the contest for a fixed seat
maximizes total reported value among the holder and direct challengers. -/
theorem eligible_efficient (r : Profile m n) (i : Fin m) (hi : eligible E h i) :
    total (market E h v) r i ≤ total (market E h v) r ((market E h v).give r) := by
  rw [total_eq,total_eq]
  exact (winner_spec E h v r).2.1 i hi

/-- With one seat, fixed challenge rights and a common finite rational grid, a barred agent
reporting any value while everyone else reports a common baseline offers a welfare change
equal to that agent's report minus the baseline. -/
theorem excluded_gap (i : Fin m) (hi : ¬eligible E h i) (lo high : Fin n) :
    let r : Profile m n := update (fun _ => lo) i high
    total (market E h v) r i - total (market E h v) r ((market E h v).give r) =
      v high - v lo := by
  let r : Profile m n := update (fun _ => lo) i high
  have ne : (market E h v).give r ≠ i := by
    intro he
    apply hi
    rw [← he]
    exact (winner_spec E h v r).1
  dsimp only
  rw [total_eq,total_eq,update_self,update_of_ne ne]

/-- On a common finite rational grid with two distinct values and all assignments to a single
agent allowed as alternatives, the checker finds no welfare improvement exactly when every
other agent can challenge the current holder directly. -/
theorem efficient_iff (different : ∃ a b, v a < v b) :
    (Full.grade (market E h v) (charges E h v)).improvement = none ↔
      ∀ i, i ≠ h → E i h := by
  rw [Full.grade, inefficient_iff]
  simp only [Efficiency.Efficient, ← total_real, Rat.cast_le]
  constructor
  · intro best i other
    by_contra absent
    have barred : ¬ eligible E h i := by simp [eligible, other, absent]
    obtain ⟨a,b,lt⟩ := different
    have gap := excluded_gap E h v i barred a b
    have gain := sub_pos.mpr lt
    rw [← gap] at gain
    exact (best _ i).not_gt (sub_pos.mp gain)
  · intro direct r i
    apply eligible_efficient
    by_cases self : i = h
    · simp [eligible,self]
    · simp [eligible,direct i self]

/-- For nonnegative rational private values on a common finite grid with two distinct values,
one seat, fixed challenge rights, the eligible runner-up price, value minus price payoffs and
free exit, every check passes for every holder exactly when every ordered pair of distinct
agents has a direct challenge edge. -/
theorem all_holders (hv : ∀ t, 0 ≤ v t) (different : ∃ a b, v a < v b) :
    (∀ a, (Full.grade (market E a v) (charges E a v)).passes = true) ↔
      ∀ a i, i ≠ a → E i a := by
  simp only [Report.passes, Bool.and_eq_true, Option.isNone_iff_eq_none,
    honest E _ v hv, voluntary E _ v hv, efficient_iff E _ v different, true_and]

end Vohra.Challenge
