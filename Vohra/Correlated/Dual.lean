module

public import Vohra.Correlated.Extraction

@[expose] public section

/-! Page 132, corrected Farkas alternative for one report. Each report has
its own vector of payments. It suffices to find one infeasible report.
The multiplier z on truthful equality is initially unrestricted. -/

namespace Vohra.Correlated.Beliefs
open Finset
noncomputable section

variable {T S : Type} [Fintype T] [Fintype S]

def Balance (f : Beliefs T S) (r : T) (y : T → ℝ) (z : ℝ) : Prop :=
  0 ≤ y ∧ y r = 0 ∧ ∀ s, (∑ t, y t * f.prob t s) = z * f.prob r s

variable {f : Beliefs T S} {r : T} {y : T → ℝ} {z : ℝ}

/-- In the dual for a finite conditional law, summing over opponent states makes the equality multiplier exactly the sum of the nonnegative deviation multipliers. -/
theorem Balance.mass (h : f.Balance r y z) : ∑ t, y t = z := by
  have eq := sum_congr (s₁ := univ) rfl (fun s _ => h.2.2 s)
  rw [sum_comm] at eq
  simpa only [← mul_sum, f.total, mul_one] using eq

/-- For finite probability rows a balanced set of multipliers either vanishes or normalizes to a mixture of the other types' beliefs. -/
theorem Balance.normalize (h : f.Balance r y z) :
    (y = 0 ∧ z = 0) ∨ (0 < z ∧ f.Mixes r (fun t => y t / z)) := by
  by_cases zero : ∀ t, y t = 0
  · exact .inl ⟨funext zero,by rw [← h.mass]; simp [zero]⟩
  obtain ⟨a,ha⟩ := not_forall.mp zero
  have pos : 0 < z := by
    rw [← h.mass]
    exact sum_pos' (fun t _ => h.1 t) ⟨a,mem_univ _,(show 0 ≤ y a from h.1 a).lt_of_ne (Ne.symm ha)⟩
  refine .inr ⟨pos, fun t => div_nonneg (h.1 t) pos.le,by simp [h.2.1],fun s => ?_⟩
  simp only [div_mul_eq_mul_div, ← sum_div, h.2.2]
  rw [mul_comm, mul_div_cancel_right₀ _ pos.ne']

/-- For a finite family of probability rows the cone condition is equivalent to triviality of every balanced dual system, with the equality multiplier free in sign. -/
theorem cone_iff_balance (f : Beliefs T S) :
    f.Cone ↔ ∀ r y z, f.Balance r y z → y = 0 ∧ z = 0 := by
  constructor
  · intro hc r y z h
    rcases h.normalize with zero | ⟨_,mix⟩
    · exact zero
    · exact (hc r _ mix).elim
  intro trivial r y mix
  have h : f.Balance r y 1 := ⟨mix.1,mix.2.1,fun s => by rw [mix.2.2,one_mul]⟩
  exact one_ne_zero (trivial r y 1 h).2

/-- For finite types and states with arbitrary gross values by type, report and state, unrestricted
contingent charges cannot make honesty optimal at zero expected net payoff exactly when some
nonnegative weights on other types reproduce a multiple of one type’s beliefs and yield a greater
weighted expected value for its report than the same multiple of its own, each type using its own
conditional probabilities. -/
theorem infeasible_iff (f : Beliefs T S) (V : T → T → S → ℝ) :
    (¬ ∃ p, f.Extracts V p) ↔
      ∃ r y z, f.Balance r y z ∧
        z * f.mean r (V r r) - (∑ t, y t * f.mean t (V t r)) < 0 := by
  rw [extraction_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨r,y,mix,bad⟩ := h
    exact ⟨r,y,1,⟨mix.1,mix.2.1,fun s => by rw [mix.2.2,one_mul]⟩,
      by rw [one_mul]; exact sub_neg.mpr bad⟩
  rintro ⟨r,y,z,h,bad⟩ ok
  rcases h.normalize with ⟨rfl,rfl⟩ | ⟨pos,mix⟩
  · simp at bad
  · have le := ok r _ mix
    simp only [div_mul_eq_mul_div, ← sum_div] at le
    rw [div_le_iff₀ pos, mul_comm] at le
    exact bad.not_ge (sub_nonneg.mpr le)

end
end Vohra.Correlated.Beliefs
