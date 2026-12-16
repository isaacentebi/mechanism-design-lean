module

public import Vohra.Budget.Cutoffs
public import Vohra.Border.Multipliers

@[expose] public section

/-! Page 139. For arbitrary positive masses the whole budget-adjusted
objective can be ironed. The top type carries a different correction
because increasing only its allocation raises the top charge. -/

namespace Vohra.Budget
open Finset Optimal Border
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {f v q w : T → ℝ} {n : ℕ} {b η : ℝ} {i : T}

def raw (f v : T → ℝ) (η : ℝ) (t : T) := virtual f v t - η * drop v t / f t

/-- With positive masses on finitely many ordered types, the payoff from the raw adjusted scores
equals the virtual value payoff minus the multiplier times the top charge. -/
theorem raw_payoff (hf : ∀ i, 0 < f i) (v q : T → ℝ) (η : ℝ) :
    payoff f (raw f v η) q = adjusted f v η q := by
  have bill' : bill v q = ∑ t, q t * drop v t := by
    rw [parts q (drop v), bill]
    exact sum_congr rfl fun i _ => by rw [drop_total, mul_comm]
  rw [adjusted, bill', payoff, payoff, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [raw, mul_sub, mul_div_cancel₀ _ (hf t).ne']
  ring

theorem raw_below_top (f : T → ℝ) (unit : UnitSteps v) (η : ℝ) (lt : i < nextType i) :
    raw f v η i = corrected f v η i := by
  have e : drop v i = -1 := by rw [drop, ite_eq_left lt]; linarith [unit i lt]
  simp [raw, corrected, e, neg_div]

/-- For a nondecreasing allocation on finitely many ordered types, ironing preserves the weighted
payoff exactly when adjacent types have equal allocations wherever their monotonicity multiplier
is positive. -/
theorem ironing_exact (iron : Ironed f v w) (mono : Monotone q) :
    payoff f w q = payoff f v q ↔ ∀ i, 0 < penalty f v w i → q (nextType i) = q i := by
  rw [← penalty_identity iron, lagrangian, add_eq_left]
  have nn (t : T) (_ : t ∈ univ) :
      0 ≤ penalty f v w t * (q (nextType t) - q t) :=
    mul_nonneg (penalty_nonneg iron t) (sub_nonneg.mpr (mono (le_next t)))
  constructor
  · intro eq i p
    have le := single_le_sum nn (mem_univ i)
    rw [eq] at le
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (le_antisymm le (nn i (mem_univ _)))).resolve_left p.ne')
  · intro h
    apply sum_eq_zero
    intro t _
    rcases (penalty_nonneg iron t).eq_or_lt with e | e
    · rw [← e, zero_mul]
    rw [h t e, sub_self, mul_zero]

theorem Support.ironing (h : Support n f v b η q) (hn : 0 < n) (hf : ∀ i, 0 < f i)
    (total : ∑ i, f i = 1) (iron : Ironed f (raw f v η) w) :
    Clears n f w q ∧ ∀ i, 0 < penalty f (raw f v η) w i → q (nextType i) = q i := by
  obtain ⟨a, ha, ma, clear, pooled⟩ := Clears.exists hn hf total iron.mono
  have eq : payoff f w a = payoff f (raw f v η) a := iron.exact_on_pools _ pooled
  have lower : payoff f w a ≤ payoff f (raw f v η) q := by
    rw [eq, raw_payoff hf, raw_payoff hf]
    exact h.best _ ha ma
  have upper := clear.best hn hf iron.mono h.feasible.relaxed
  have mid : payoff f (raw f v η) q ≤ payoff f w q := iron.bound q h.feasible.mono
  exact ⟨clear.of_best hn hf iron.mono h.feasible.relaxed (lower.trans mid),
    (ironing_exact iron h.feasible.mono).mp (le_antisymm (upper.trans lower) mid)⟩

/-- For n ≥ 1 bidders, finitely many strictly increasing positive values with positive probabilities
totaling one and a nonnegative budget, a feasible BOPT schedule is optimal exactly when, after
ironing scores adjusted by some multiplier in [0,1] that vanishes for a slack cap, it excludes
negative scores, exhausts upper-tail supply at every positive score jump and gives neighboring types
equal chances wherever their monotonicity multiplier is positive. -/
theorem ironing_iff [Nonempty T] (hn : 0 < n) (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (hb : 0 ≤ b) :
    Solves n f v b q ↔ BOPT n f v b q ∧ ∃ η w, 0 ≤ η ∧ η ≤ 1 ∧ η * (b - bill v q) = 0 ∧
      Ironed f (raw f v η) w ∧ Clears n f w q ∧
      ∀ i, 0 < penalty f (raw f v η) w i → q (nextType i) = q i := by
  rw [solves_iff hf total hv pos hb]
  constructor
  · rintro ⟨η, s⟩
    obtain ⟨w, iron⟩ := ironing_exists hf (raw f v η)
    exact ⟨s.feasible, η, w, s.nonneg, s.bounded, s.tight, iron, s.ironing hn hf total iron⟩
  · rintro ⟨ok, η, w, lo, hi, bind, iron, clear, flat⟩
    refine ⟨η, ok, lo, hi, bind, fun a ha ma => ?_⟩
    rw [← raw_payoff hf, ← raw_payoff hf, ← (ironing_exact iron ok.mono).mpr flat]
    exact (iron.bound _ ma).trans (clear.best hn hf iron.mono ha)

/-- With positive masses on finitely many ordered types, any ironing gives a positive monotonicity
multiplier to each adjacent pair whose original score falls from the lower type to the higher one. -/
theorem fall_penalty (hf : ∀ t, 0 < f t) (iron : Ironed f v w)
    (fall : v (nextType i) < v i) : 0 < penalty f v w i := by
  have change (t : T) : rise (penalty f v w) t = f t * v t - f t * w t :=
    congrFun (rise_cumul (fun j => f j * v j - f j * w j)) t
  have lt : i < nextType i := lt_of_le_of_ne (le_next _) fun e => fall.ne (congrArg v e.symm)
  by_contra! h
  have le : v i ≤ w i := by
    apply (mul_le_mul_iff_right₀ (hf i)).mp
    rw [← sub_nonpos, ← change]
    let j : T := nextType (T := Tᵒᵈ) i
    change penalty f v w i - (if j < i then penalty f v w j else 0) ≤ 0
    split
    · exact sub_nonpos.mpr (h.trans (penalty_nonneg iron _))
    exact sub_nonpos.mpr h
  have hi : w (nextType i) ≤ v (nextType i) := by
    apply (mul_le_mul_iff_right₀ (hf _)).mp
    rw [← sub_nonneg, ← change, rise_next _ lt]
    exact sub_nonneg.mpr (h.trans (penalty_nonneg iron _))
  exact fall.not_ge (le.trans ((iron.mono lt.le).trans hi))

/-- For n ≥ 1 bidders and finitely many positive values one unit apart with positive probabilities
totaling one, a feasible BOPT schedule with a supporting budget multiplier gives two neighboring
types equal chances whenever virtual value plus that multiplier divided by type probability falls
from the first type to the second. -/
theorem Support.pool_of_fall (h : Support n f v b η q) (hn : 0 < n) (hf : ∀ t, 0 < f t)
    (total : ∑ t, f t = 1) (pos : ∀ t, 0 < v t) (unit : UnitSteps v)
    (fall : corrected f v η (nextType i) < corrected f v η i) :
    q (nextType i) = q i := by
  have lt : i < nextType i := lt_of_le_of_ne (le_next _)
    fun e => fall.ne (congrArg (corrected f v η) e.symm)
  obtain ⟨w, iron⟩ := ironing_exists hf (raw f v η)
  apply (h.ironing hn hf total iron).2 i
  apply fall_penalty hf iron
  rw [raw_below_top f unit η lt]
  apply lt_of_le_of_lt _ fall
  by_cases l : nextType i < nextType (nextType i)
  · exact (raw_below_top f unit η l).le
  rw [raw, drop, ite_eq_right l, sub_zero, corrected]
  exact (sub_le_self _ (div_nonneg (mul_nonneg h.nonneg (pos _).le) (hf _).le)).trans
    (le_add_of_nonneg_right (div_nonneg h.nonneg (hf _).le))

end
end Vohra.Budget
