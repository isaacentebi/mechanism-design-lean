module

public import Vohra.OutsideReport.Revenue

@[expose] public section

/-! Page 111. Changing the dummy allocation changes the real types' participation
thresholds. Checking the dummy's own incentives separately can rule out subsidies. -/

namespace Vohra.OutsideReport
open IC
noncomputable section

/-- With one ordinary type of weight one and value two, letting it value the free dummy
allocation at one reduces maximum truthful revenue from two with a zero outside option to
one when the dummy values everything at zero. -/
theorem valuable_dummy :
    IsGreatest (original (fun _ _ : Unit => 2) 1) 2 ∧
    IsGreatest (augmented (fun _ _ : Unit => 2) 1 1) 1 := by
  constructor
  · refine ⟨⟨fun _ => 2, by norm_num [Honest], by norm_num [IR], by norm_num [revenue]⟩, ?_⟩
    rintro _ ⟨p, _, hi, rfl⟩
    simpa [revenue] using sub_nonneg.mp (hi ())
  · refine ⟨⟨withZero 1, rfl, ?_, ?_⟩, ?_⟩
    · rw [extended_iff _ rfl]
      norm_num [Honest, withZero]
    · rw [revenue_eq]
      simp [revenue, withZero]
    · rintro _ ⟨q, hq, hh, rfl⟩
      have h := ((extended_iff _ hq).mp hh).2.1 ()
      rw [revenue_eq]
      simp [revenue]
      norm_num at h
      linarith

/-- With one ordinary type valuing its assignment at zero and the free dummy allocation
at minus one, charging one makes honesty optimal for both types despite giving the ordinary
type a negative payoff relative to leaving for zero. -/
theorem harmful_dummy :
    Honest (extend (0 : Table Unit ℝ) (fun _ => -1)) (withZero 1) ∧
    ¬IR (0 : Table Unit ℝ) 1 := by
  rw [extended_iff _ rfl]
  norm_num [Honest, IR, withZero]

/-- With one ordinary type valuing everything at zero, paying it one makes truth optimal and
participation voluntary but lets a free zero-value dummy gain one by claiming that subsidy. -/
theorem subsidy :
    Honest (0 : Table Unit ℝ) (fun _ => -1) ∧ IR (0 : Table Unit ℝ) (fun _ => -1) ∧
    gain (extend (0 : Table Unit ℝ) 0) (withZero (fun _ => -1)) none (some ()) = 1 ∧
    ¬Honest (extend (0 : Table Unit ℝ) 0) (withZero (fun _ => -1)) := by
  rw [zero_iff]
  norm_num [Honest, IR, gain, extend, withZero]

/-- Two types have gross value zero for truth and respectively minus one and one for the other report. -/
def signed : Table Bool ℝ
  | false, false => 0
  | false, true => -1
  | true, false => 1
  | true, true => 0

/-- When two types value truth at zero and the other assignment at minus one and one
respectively, their highest truthful charges allowing participation at zero are zero and
minus one, so adding a free zero-value dummy row and column makes truthfulness infeasible. -/
theorem signed_failure :
    (∀ t, signed t t = 0) ∧
    IsGreatest {p | Honest signed p ∧ IR signed p} (fun t => if t then -1 else 0) ∧
    ¬∃ q, q none = 0 ∧ Honest (extend signed 0) q := by
  have high : IsGreatest {p | Honest signed p ∧ IR signed p}
      (fun t => if t then -1 else 0) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro t s
      cases t <;> cases s <;> norm_num [signed]
    · intro t
      cases t <;> norm_num [signed]
    · rintro p ⟨hp, hi⟩ t
      have ha := hi false
      have hb := hp true false
      norm_num [signed] at ha hb
      cases t <;> norm_num <;> linarith
  refine ⟨by intro t; cases t <;> rfl, high, ?_⟩
  rintro ⟨q, hq, hh⟩
  obtain ⟨hp, hi, hn⟩ := (extended_iff _ hq).mp hh
  have up : q ∘ some ≤ (fun t => if t then -1 else 0) := high.2 ⟨hp, hi⟩
  have h := up true
  norm_num at h
  linarith [hn true]

end
end Vohra.OutsideReport
