module

public import Vohra.Regret.Rate
public import Vohra.Regret.Necessary

@[expose] public section

/-! Charges at a fixed tolerance. A length-zero walk accounts for the
outside option. Longer walks propagate this bound between reports. -/

namespace Vohra.Regret
open IC Checker
variable {n : ℕ} {U : Input n} {D : Layers n} {p : Fin n → ℝ} {e : ℚ}

/-- On a finite rational table, if real charges give nonnegative truthful payoffs and limit all
reporting gains to a rational e, each charge is bounded by the minimum cost to that type at any
fixed walk length, counting the source’s truthful value and adding e per edge. -/
theorem adjusted_bound (h : Bound U e p) (hr : IR (realTable U) p) (k : ℕ) (i : Fin n) :
    p i ≤ adjusted U e k i := by
  induction k generalizing i with
  | zero =>
    simpa [adjusted,cost,realTable] using sub_nonneg.mp (hr i)
  | succ k ih =>
    obtain ⟨j,hj⟩ := adjusted_eq U e k i
    rw [hj]
    exact (bound_iff.mp h j i).trans (by gcongr; exact ih j)

/-- On a finite rational table with exact minimum walk costs, the charges computed with any rational
adjustment per edge leave every type a nonnegative truthful payoff. -/
theorem charge_ir (hd : Exact U D) (e : ℚ) :
    IR (realTable U) (fun i => (charge D e i : ℝ)) := by
  intro i
  apply sub_nonneg.mpr
  simpa [realTable,adjusted,cost] using charge_le hd e i ⟨0,Nat.zero_lt_of_lt i.isLt⟩

/-- For a rational table of n types with exact costs, if adding a rational e per edge lets each type
match or beat its n-edge minimum with a shorter walk, then the computed charges bound every
reporting gain by e. -/
theorem charge_bound (hd : Exact U D) (h : Stable U e) :
    Bound U e (fun i => (charge D e i : ℝ)) := by
  rw [bound_iff]
  intro j i
  obtain ⟨k,hk⟩ := charge_eq hd e j
  rw [hk]
  apply le_trans _ (adjusted_step U e k.val i j)
  rcases eq_or_lt_of_le (show k.val+1 ≤ n from k.isLt) with he|hl
  · rw [he]
    obtain ⟨a,ha⟩ := h i
    exact (charge_le hd e i a).trans ha
  exact charge_le hd e i ⟨k.val+1,hl⟩

/-- At any attainable rational upper bound on the gain from misreporting
in a finite rational table, the computed charges give each honest type
nonnegative utility and are at least as high as every real schedule meeting
both requirements, with quasilinear payoffs and zero outside option. -/
theorem greatest (hd : Exact U D) (h : Stable U e) :
    IsGreatest {p | Bound U e p ∧ IR (realTable U) p} (fun i => (charge D e i : ℝ)) := by
  refine ⟨⟨charge_bound hd h,charge_ir hd _⟩,?_⟩
  rintro p ⟨hp,hr⟩ i
  obtain ⟨k,he⟩ := charge_eq hd e i
  change p i ≤ (charge D e i : ℝ)
  rw [he]
  exact adjusted_bound hp hr k.val i

/-- On a nonempty finite rational value table, a real upper bound on
every possible quasilinear reporting gain can be achieved by real charges
exactly when it is at least the computed rational target. -/
theorem possible_iff [NeZero n] (hd : Exact U D) (r : ℝ) :
    (∃ p, Bound U r p) ↔ (target D : ℝ) ≤ r := by
  constructor
  · rintro ⟨p,hp⟩
    exact (target_le hd r).mpr (necessary hp)
  intro h
  have hs := (target_le hd (target D)).mp le_rfl
  exact ⟨_, fun t s => (charge_bound hd hs t s).trans h⟩

end Vohra.Regret
