module

public import Vohra.Regret.Market
public import Vohra.Regret.WorstProfile

@[expose] public section

/-! Chapter 4. A charge schedule and a single worst deviation in a complete market. -/

namespace Vohra.Regret.Full
open Profiles Function
variable {m n k : ℕ} (M : Market m n k)

/-- Store one price vector per bidder and set of opposing reports, at
the profile in which the bidder has the first label. -/
def store (e : ℚ) : Vector (Vector (Option (Vector ℚ n)) m) (n ^ m) :=
  Vector.ofFn fun j =>
    let r : Profile m n := decode j
    Vector.ofFn fun i =>
      if (r i).val = 0 then some (Vector.ofFn (schedule (M.input i r) e)) else none

/-- Look up a bidder's price using only the other reports to select the vector. -/
def readPrices (a : Vector (Vector (Option (Vector ℚ n)) m) (n ^ m)) : Charges m n :=
  fun i r =>
    let z : Fin n := ⟨0, Nat.zero_lt_of_lt (r i).isLt⟩
    let j := encode (update r i z)
    match a[j.val][i.val] with
    | none => 0
    | some row => row[(r i).val]

/-- At every rational tolerance the stored charges agree at all profiles
with the formula that computes a new price vector at each report. -/
theorem read_store (e : ℚ) : readPrices (store M e) = pay M e := by
  funext i r
  simp [readPrices,store,pay,Market.input_update]

/-- For every finite private-value market and any rational charges the largest
gain from a unilateral misreport is nonnegative, counting honesty as a choice. -/
theorem largest_nonneg (p : Charges m n) : 0 ≤ profileGain M p (worstProfile M p) := by
  cases h : worstProfile M p with
  | none => exact le_rfl
  | some w =>
    obtain ⟨i,r,s⟩ := w
    exact sub_nonneg.mpr (worstProfile_spec M p h).1.le

/-- In a finite rational private-value market at given rational charges,
the selected gain is the least nonnegative bound on all gains in value
less payment from changing a single report. -/
theorem largest_le (p : Charges m n) (e : ℝ) :
    (profileGain M p (worstProfile M p) : ℝ) ≤ e ↔
      0 ≤ e ∧ Within M e (realCharges p) := by
  rw [within_charges_iff]
  constructor
  · intro h
    exact ⟨(Rat.cast_nonneg.mpr (largest_nonneg M p)).trans h, fun i r s =>
      (Rat.cast_le.mpr (le_worstProfile M p i r s)).trans h⟩
  rintro ⟨he,h⟩
  cases worstProfile M p with
  | none => simpa [profileGain] using he
  | some w =>
    obtain ⟨i,r,s⟩ := w
    exact h i r s

/-- For any finite rational private-value market at the computed charges,
the selected deviation has the smallest possible worst gain among all real
charges and subsidies, with zero used when nobody can gain. -/
theorem largest_exact :
    let p := readPrices (store M (limit M))
    profileGain M p (worstProfile M p) = limit M := by
  dsimp only
  rw [read_store]
  let p := pay M (limit M)
  let g := profileGain M p (worstProfile M p)
  apply le_antisymm
  · exact (Rat.cast_le (K := ℝ)).mp <| (largest_le M p (limit M)).mpr
      ⟨Rat.cast_nonneg.mpr (limit_nonneg M),(optimal M).1.1⟩
  have h := (largest_le M p g).mp le_rfl
  exact (Rat.cast_le (K := ℝ)).mp <| (limit_iff M g).mpr ⟨h.1,_,h.2⟩

end Vohra.Regret.Full
