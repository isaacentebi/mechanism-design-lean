module

public import Vohra.Polymatroid.Assignment

@[expose] public section

/-! Discrete types allow more than one truthful payment schedule.
The price of an extra unit between neighboring reports can be anywhere
between their two values. Use the same price per extra unit at each
profile and the same utility at the lowest report. -/

namespace Vohra.Polymatroid
open Finset Border Optimal IC
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {v d q p : T → ℝ}

def Rates (v d : T → ℝ) := ∀ t, v t ≤ d t ∧ d t ≤ v (nextType t)

def utilityStep (v d q : T → ℝ) (s : T) :=
  (v (nextType s) - d s) * q (nextType s) + (d s - v s) * q s

def bill (v d q : T → ℝ) (t : T) :=
  v t * q t - ∑ s with s < t, utilityStep v d q s

/-- For arbitrary values, rates and quantities on finitely many ordered types, the bill changes
between consecutive types by the lower type’s rate times the change in quantity. -/
theorem bill_step (v d q : T → ℝ) (s : T) :
    bill v d q (nextType s) - bill v d q s = d s * (q (nextType s) - q s) := by
  rcases (le_next s).eq_or_lt with he | hs
  · simp [← he]
  have next : univ.filter (fun t => t < nextType s) = insert s (univ.filter (fun t => t < s)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    exact ⟨fun h => (le_of_not_gt fun e => h.not_ge (next_le e)).eq_or_lt,
      by rintro (rfl | h); exact hs; exact h.trans hs⟩
  rw [bill, next, sum_insert (by simp), bill, utilityStep]
  ring

/-- On finite ordered types with strictly increasing values, any nondecreasing allocation is
truthful at every schedule charging each extra unit between neighboring values and subtracting a
constant. -/
theorem bill_honest (hv : StrictMono v) (hd : Rates v d) (hq : Monotone q) (k : ℝ) :
    Honest (table (linear v) q) (fun t => bill v d q t - k) := by
  apply (adjacent_iff (linear_dd hv)).mp
  intro t
  have h := sub_nonneg.mpr (hq (le_next t))
  have lo := mul_le_mul_of_nonneg_right (hd t).1 h
  have hi := mul_le_mul_of_nonneg_right (hd t).2 h
  unfold table linear
  constructor <;> linarith [bill_step v d q t]

/-- For nonnegative quantities on finite ordered types and rates between each type’s value and its
successor’s, subtracting any nonnegative constant from the bill leaves every type a nonnegative
truthful payoff. -/
theorem bill_ir (hd : Rates v d) (hq : ∀ t, 0 ≤ q t) {k : ℝ} (hk : 0 ≤ k) :
    IR (table (linear v) q) (fun t => bill v d q t - k) := by
  intro t
  have nn (s : T) : 0 ≤ utilityStep v d q s :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (hd s).2) (hq _))
      (mul_nonneg (sub_nonneg.mpr (hd s).1) (hq _))
  simp only [table, linear, bill, ← sub_add, sub_self, zero_add]
  exact add_nonneg (sum_nonneg fun s _ => nn s) hk

/-- Every truthful payment on finite ordered private types with strictly increasing values has a
schedule of neighboring unit prices and a constant bottom rent that is nonnegative under
participation. -/
theorem rates_exist (hv : StrictMono v) (hp : Honest (table (linear v) q) p) :
    ∃ (d : T → ℝ) (k : ℝ), Rates v d ∧ (∀ t, bill v d q t - k = p t) ∧
      (IR (table (linear v) q) p → 0 ≤ k) := by
  have chooseRate (s : T) : ∃ r : ℝ, (v s ≤ r ∧ r ≤ v (nextType s)) ∧
      p (nextType s) - p s = r * (q (nextType s) - q s) := by
    have low := hp s (nextType s)
    have high := hp (nextType s) s
    unfold table linear at low high
    rcases (hp.monotone (linear_dd hv) (le_next s)).eq_or_lt with e | lt
    · exact ⟨v s, ⟨le_rfl, hv.monotone (le_next s)⟩, by rw [← e] at low high ⊢; linarith⟩
    · have h := sub_pos.mpr lt
      refine ⟨(p (nextType s) - p s) / (q (nextType s) - q s),
        ⟨(le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩, (div_mul_cancel₀ _ h.ne').symm⟩ <;>
        linarith
  choose d hd step using chooseRate
  rcases isEmpty_or_nonempty T with e | ne
  · exact ⟨d, 0, hd, fun t => isEmptyElim t, fun _ => le_rfl⟩
  let m := (univ : Finset T).min' univ_nonempty
  have first (t : T) : m ≤ t := min'_le _ _ (mem_univ t)
  let k := bill v d q m - p m
  have base : bill v d q m = v m * q m := by
    refine sub_eq_self.mpr (sum_eq_zero fun j hj => ?_)
    exact ((mem_filter.mp hj).2.not_ge (first j)).elim
  refine ⟨d, k, hd, ?_, ?_⟩
  · intro t
    have reach (s : T) (st : s ≤ t) (eq : bill v d q s - k = p s) : bill v d q t - k = p t := by
      induction s using WellFoundedGT.induction with
      | ind s ih =>
        rcases st.eq_or_lt with rfl | lt
        · exact eq
        apply ih _ (lt_next lt) (next_le lt)
        linarith [step s, bill_step v d q s]
    exact reach m (first t) (by unfold k; ring)
  · intro ir
    unfold k
    rw [base]
    exact ir m

end
end Vohra.Polymatroid
