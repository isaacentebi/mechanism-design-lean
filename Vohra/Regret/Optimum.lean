module

public import Vohra.Regret.Prices
public import Vohra.Regret.Rows

@[expose] public section

/-! Chapter 4. A quantitative answer on every finite rational table,
including the empty one. Prices remain unrestricted, and a type can opt
out at zero. -/

namespace Vohra.Regret
open IC Checker
variable {n : ℕ}

structure Result (n : ℕ) where
  limit : ℚ
  prices : Fin n → ℚ

/-- Compute the smallest possible largest reporting gain and the highest
charges meeting it while leaving each honest type a nonnegative payoff. -/
def compute (U : Input n) : Result n :=
  if h : n = 0 then ⟨0,fun _ => 0⟩ else
    letI : NeZero n := ⟨h⟩
    let D := lookup (rowTable U)
    let e := target D
    let p := Vector.ofFn (charge D e)
    ⟨e,fun i => p[i.val]⟩

/-- At a given tolerance use the same path computation to price a slice
of the full mechanism, even when its own reporting gains could be smaller. -/
def schedule (U : Input n) (e : ℚ) : Fin n → ℚ :=
  let D := lookup (rowTable U)
  let p := Vector.ofFn (charge D e)
  fun i => p[i.val]

/-- For a nonempty finite rational table, the computed bound on reporting gains equals the largest
of the minimum slopes calculated for each destination from the stored walk costs. -/
theorem compute_eq [NeZero n] (U : Input n) : (compute U).limit = target (rows U) := by
  simp only [compute, dite_eq_right (NeZero.ne n)]
  rfl

/-- For any finite rational table, the prices returned by the checker equal the charges computed
separately at its returned bound on reporting gains. -/
theorem compute_schedule (U : Input n) :
    (compute U).prices = schedule U (compute U).limit := by
  funext i
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt i.isLt).ne'
  simp [compute,schedule,hn]

/-- For every finite rational table, including an empty one, the computed bound on gains from
changing reports is nonnegative. -/
theorem limit_nonneg (U : Input n) : 0 ≤ (compute U).limit := by
  by_cases hn : n = 0
  · simp [compute,hn]
  let _ : NeZero n := ⟨hn⟩
  have hd : Exact U (rows U) := rows_eq U
  rw [compute_eq]
  have hs := (target_le hd (target (rows U))).mp le_rfl
  have he := charge_bound hd hs 0 0
  simpa [gain] using he

/-- For a finite rational table, the computed amount is the least
nonnegative upper bound on all reporting gains attainable with arbitrary
real charges and quasilinear payoffs, even if agents cannot opt out. -/
theorem limit_iff (U : Input n) (e : ℝ) :
    ((compute U).limit : ℝ) ≤ e ↔ 0 ≤ e ∧ ∃ p, Bound U e p := by
  by_cases hn : n = 0
  · subst n
    simp [compute,Bound]
  let _ : NeZero n := ⟨hn⟩
  have hd : Exact U (rows U) := rows_eq U
  rw [possible_iff hd, ← compute_eq]
  exact ⟨fun h => ⟨((Rat.cast_nonneg (K := ℝ)).mpr (limit_nonneg U)).trans h,h⟩,And.right⟩

/-- For any rational tolerance at least the minimum, the computed
charges are the highest among all real schedules limiting every
quasilinear deviation to that amount and keeping honest payoffs
nonnegative for this fixed finite rational table. -/
theorem schedule_greatest (U : Input n) {e : ℚ} (he : (compute U).limit ≤ e) :
    IsGreatest {p | Bound U e p ∧ IR (realTable U) p} (fun i => (schedule U e i : ℝ)) := by
  have hd : Exact U (rows U) := rows_eq U
  have hs : Stable U e := by
    obtain ⟨_,p,hp⟩ := (limit_iff U e).mp ((Rat.cast_le (K := ℝ)).mpr he)
    exact necessary hp
  have hprice : schedule U e = charge (rows U) e := by
    funext i
    simp [schedule,rows]
  rw [hprice]
  exact greatest hd hs

/-- On any fixed finite rational value table, the returned prices
attain the smallest possible maximum gain from changing reports and
charge every type as much as any real schedule achieving that bound
and giving every honest type at least zero payoff. -/
theorem optimal (U : Input n) :
    IsGreatest {p | Bound U (compute U).limit p ∧ IR (realTable U) p}
      (fun i => ((compute U).prices i : ℝ)) := by
  rw [compute_schedule]
  exact schedule_greatest U le_rfl

/-- On any finite rational private-value table, a zero minimum gain
from misreporting is equivalent to implementation by unrestricted
real charges with quasilinear payoffs. -/
theorem zero_iff (U : Input n) : (compute U).limit = 0 ↔ Implementable (realTable U) := by
  rw [le_antisymm_iff, and_iff_left (limit_nonneg U), ← Rat.cast_le (K := ℝ),
    Rat.cast_zero,limit_iff,and_iff_right le_rfl]
  simp only [Implementable,Honest,Bound,gain,sub_nonpos]

end Vohra.Regret
