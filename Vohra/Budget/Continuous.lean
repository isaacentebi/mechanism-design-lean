module

public import Vohra.IC.Envelope
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! Section 6.3.1. The payment and pooling equations and the endpoint
convention in the conjectured continuous rule. -/

namespace Vohra.Budget.Continuous
open IC Set MeasureTheory intervalIntegral
noncomputable section

variable {q p f : ℝ → ℝ} {r s b C : ℝ} {n : ℕ}

theorem charge_mono (ic : HonestOn (Icc 0 1) q p) : MonotoneOn p (Icc 0 1) := by
  intro t ht u hu le
  linarith [ic t ht u hu, mul_le_mul_of_nonneg_left (ic.monotone ht hu le) ht.1]

/-- For nonnegative quantities on [0,1], charges within a common budget can make truth maximize
value times quantity minus payment with nonnegative payoff and zero payoff at value zero exactly
when quantities never decrease and the quantity at one minus the integral of quantities fits the
budget. -/
theorem budget_iff (nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q t) :
    (∃ p : ℝ → ℝ, HonestOn (Icc 0 1) q p ∧ p 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * q t - p t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t ≤ b)) ↔
    MonotoneOn q (Icc 0 1) ∧ q 1 - (∫ x in (0 : ℝ)..1, q x) ≤ b := by
  have z : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have u : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro ⟨p, ic, bottom, _, cap⟩
    have e := ((payment_formula ordConnected_Icc z).mp ic).2 _ u
    refine ⟨ic.monotone, ?_⟩
    simpa [e, bottom] using cap _ u
  · rintro ⟨mono, top⟩
    have ic := envelope_honest ordConnected_Icc z mono 0
    have bottom : envelope q 0 0 0 = 0 := by simp [envelope]
    refine ⟨_, ic, bottom, fun t ht => ?_, fun t ht => ?_⟩
    · have h := ic t ht 0 z
      rw [bottom, sub_zero] at h
      exact (mul_nonneg ht.1 (nn _ z)).trans h
    · apply (charge_mono ic ht u ht.2).trans
      simpa [envelope] using top

/-- If truth maximizes value times quantity minus payment on [0,1], all charges respect a common cap
and some positive type pays that cap, every higher type pays the cap and receives the same quantity. -/
theorem pool (ic : HonestOn (Icc 0 1) q p) (cap : ∀ t ∈ Icc (0 : ℝ) 1, p t ≤ b)
    (hs : 0 < s) (bind : p s = b) (t : ℝ) (ht : t ∈ Icc s 1) :
    p t = b ∧ q t = q s := by
  have sm : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, ht.1.trans ht.2⟩
  have tm : t ∈ Icc (0 : ℝ) 1 := ⟨hs.le.trans ht.1, ht.2⟩
  have eq := le_antisymm (cap _ tm) (bind.symm.trans_le (charge_mono ic sm tm ht.1))
  have hi := ic s sm t tm
  exact ⟨eq, le_antisymm ((mul_le_mul_iff_right₀ hs).mp (by linarith))
    (ic.monotone sm tm ht.1)⟩

/-- If truth maximizes value times quantity minus payment on [0,1], type zero pays nothing, nobody
below the reserve r receives anything and type s with 0 ≤ r ≤ s ≤ 1 pays the budget, then s times
its quantity minus the integral of quantities from r to s equals the budget as in (6.29). -/
theorem binding_equation (ic : HonestOn (Icc 0 1) q p) (bottom : p 0 = 0)
    (hr : 0 ≤ r) (le : r ≤ s) (hs : s ≤ 1) (z : ∀ t ∈ Ico (0 : ℝ) r, q t = 0)
    (bind : p s = b) : s * q s - (∫ x in r..s, q x) = b := by
  have low : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have sm : s ∈ Icc (0 : ℝ) 1 := ⟨hr.trans le, hs⟩
  have eq := ((payment_formula ordConnected_Icc low).mp ic).2 s sm
  have iz : (∫ x in (0 : ℝ)..r, q x) = 0 := by
    have h : (Ioo (0 : ℝ) r).EqOn q (fun _ => 0) := fun _ hx => z _ ⟨hx.1.le, hx.2⟩
    rw [integral_congr_Ioo_of_le hr h]
    simp
  have ir : IntervalIntegrable q volume 0 r :=
    (ic.monotone.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Icc le_rfl (le.trans hs))).intervalIntegrable
  have is : IntervalIntegrable q volume r s :=
    (ic.monotone.mono (by rw [uIcc_of_le le]; exact Icc_subset_Icc hr hs)).intervalIntegrable
  rw [← integral_add_adjacent_intervals ir is, iz, bottom] at eq
  linarith

def pooled (n : ℕ) (C : ℝ) := (1 - C^n) / ((n : ℝ) * (1 - C))

/-- For n ≥ 1 bidders, if every type from s through 1 has the same winning chance, the pool has mass
1 − C greater than zero and its total expected wins equal the supply bound 1 − Cⁿ, then its common
chance is (1 − Cⁿ) divided by n times the pool mass as in (6.30). -/
theorem pooled_formula (hn : 0 < n) (hs : s ≤ 1) (hc : C < 1)
    (mass : (∫ t in s..1, f t) = 1 - C) (same : ∀ t ∈ Icc s 1, q t = q s)
    (tight : (n : ℝ) * (∫ t in s..1, f t * q t) = 1 - C^n) :
    q s = pooled n C := by
  have e : (∫ t in s..1, f t * q t) = (∫ t in s..1, f t) * q s := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro t ht
    exact congrArg (f t * ·) (same t ht)
  rw [e, mass, ← mul_assoc, mul_comm _ (q s)] at tight
  exact (eq_div_iff (mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hc)).ne').mpr tight

/-- For at least two bidders and any cumulative probability below one, the upper pool in (6.30) has a strictly higher chance than the efficient formula at the same endpoint. -/
theorem endpoint_gap (hn : 1 < n) (hc : 0 ≤ C) (lt : C < 1) :
    C^(n-1) < pooled n C := by
  have n0 : 0 < n := by omega
  have e : (∑ _ ∈ Finset.range n, C^(n-1)) < ∑ j ∈ Finset.range n, C^j := by
    apply Finset.sum_lt_sum
    · intro j hj
      have l := Finset.mem_range.mp hj
      exact pow_le_pow_of_le_one hc lt.le (by omega)
    · refine ⟨0, Finset.mem_range.mpr n0, ?_⟩
      rw [pow_zero]
      exact pow_lt_one₀ hc lt (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e
  apply (lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr n0) (sub_pos.mpr lt))).mpr
  rw [← geom_sum_mul_neg C n, ← mul_assoc, mul_comm _ (n : ℝ)]
  exact mul_lt_mul_of_pos_right e (sub_pos.mpr lt)

/-- For n ≥ 2 bidders, a reserve r and pooling cutoff s with r ≤ s ≤ 1 and cumulative probability 0
≤ F(s) < 1, no rule can give both the efficient and the pooled chance at s as the two inclusive
branches of (6.30) require. -/
theorem overlap (hn : 1 < n) (F : ℝ → ℝ) (le : r ≤ s) (hs : s ≤ 1)
    (hc : 0 ≤ F s) (lt : F s < 1) :
    ¬∃ a : ℝ → ℝ, (∀ t ∈ Icc r s, a t = F t ^ (n-1)) ∧
      (∀ t ∈ Icc s 1, a t = pooled n (F s)) := by
  rintro ⟨a, mid, top⟩
  exact (endpoint_gap hn hc lt).ne ((mid s ⟨le, le_rfl⟩).symm.trans (top s ⟨le_rfl, hs⟩))

end
end Vohra.Budget.Continuous
