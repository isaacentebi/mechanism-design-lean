module

public import Vohra.SymmetryLaw.Lottery

@[expose] public section

/-! Each bidder draws independently from the same finite lottery of types.
The draw labels need not cover every report, so the formulas also apply to
a dummy report of probability zero. -/

namespace Vohra.SymmetryLaw
open Finset Optimal Function
noncomputable section

variable {I T A : Type}

def Lottery.iid (D : Lottery T) (I : Type) : Prior I D.Seed where
  mass := fun _ => D.mass
  pos := fun _ => D.pos
  total := fun _ => D.total

variable [Fintype I] [DecidableEq I]

/-- Draw a profile and replace the named bidder's coordinate by the chosen report. -/
def atReport (D : Lottery T) (x : Rule I T) (i : I) (t : T) : ℝ :=
  ∑ r, (D.iid I).prob r * x (update (D.draw ∘ r) i t) i

/-- The interim expectation averages over both the other bidders' types and the mechanism draw. -/
def interim (D : Lottery T) (M : Mechanism I T A) (g : A × ℝ → ℝ) :=
  atReport D (score M g)

/-- At any type that can be drawn, fixing its report gives the usual interim expectation under the
independent product prior. -/
theorem atReport_draw (D : Lottery T) (x : Rule I T) (i : I) (s : D.Seed) :
    atReport D x i (D.draw s) = (D.iid I).interim (fun r => x (D.draw ∘ r)) i s := by
  simp only [atReport, Prior.interim, offers, comp_update]

/-- Relabeling bidders with identical independent draws carries each bidder's expected score to the
corresponding original bidder. -/
theorem iid_relabel (D : Lottery T) (x : Rule I D.Seed) (e : Equiv.Perm I) (i : I) :
    ∑ r, (D.iid I).prob r * Border.relabel e x r i =
      ∑ r, (D.iid I).prob r * x r (e.symm i) := by
  have law : Border.Common (D.iid I) D.mass := fun _ => rfl
  rw [← (D.iid I).resample i (fun r => Border.relabel e x r i),
    ← (D.iid I).resample (e.symm i) (fun r => x r (e.symm i))]
  exact sum_congr rfl fun s _ =>
    congrArg (D.mass s * ·) (Border.relabel_interim law x e i s)

/-- With independent draws from a common finite distribution, relabeling carries the expected score
at any fixed report to the corresponding original bidder, even if nobody draws that report. -/
theorem atReport_relabel (D : Lottery T) (x : Rule I T) (e : Equiv.Perm I) (i : I) (t : T) :
    atReport D (Border.relabel e x) i t = atReport D x (e.symm i) t := by
  let y : Rule I D.Seed := fun r j => x (update (D.draw ∘ r) j t) j
  refine Eq.trans ?_ (iid_relabel D y e i)
  apply sum_congr rfl
  intro r _
  have eq : update (D.draw ∘ r) i t ∘ e = update (D.draw ∘ (r ∘ e)) (e.symm i) t := by
    simpa only [e.apply_symm_apply, comp_assoc] using
      update_comp_eq_of_injective (D.draw ∘ r) e.injective (e.symm i) t
  exact congrArg (fun a => (D.iid I).prob r * x a (e.symm i)) eq

/-- Under identical independent type draws, every bidder in an anonymous mechanism faces the same
interim law of allocation and charge at every report. -/
theorem Anonymous.common {M : Mechanism I T A} (h : Anonymous M) (D : Lottery T)
    (g : A × ℝ → ℝ) (i j : I) (t : T) : interim D M g i t = interim D M g j t := by
  have eq := atReport_relabel D (score M g) (Equiv.swap i j) i t
  rw [h.score_anonymous g] at eq
  simpa [interim] using eq

/-- At each report under identical independent draws, shuffling bidder names preserves the sum
across bidders of any interim test of their own allocation and charge. -/
theorem total_symmetrize (D : Lottery T) (M : Mechanism I T A) (g : A × ℝ → ℝ) (t : T) :
    ∑ i, interim D (symmetrize M) g i t = ∑ i, interim D M g i t := by
  have pos : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have mean (i : I) : interim D (symmetrize M) g i t =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ *
        ∑ e, atReport D (Border.relabel e (score M g)) i t := by
    rw [interim, score_symmetrize]
    simp only [atReport, Border.average, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have same (e : Equiv.Perm I) :
      ∑ i, atReport D (Border.relabel e (score M g)) i t = ∑ i, interim D M g i t := by
    simp only [atReport_relabel]
    exact e.symm.sum_comp (fun i => interim D M g i t)
  simp only [mean, ← mul_sum]
  rw [sum_comm]
  simp only [same, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ pos.ne']

/-- At every report under identical independent draws, each shuffled bidder's interim distribution
of allocation and charge is the uniform mixture of all original bidders' distributions. -/
theorem interim_symmetrize (D : Lottery T) (M : Mechanism I T A) (g : A × ℝ → ℝ)
    (i : I) (t : T) :
    interim D (symmetrize M) g i t = (∑ j, interim D M g j t) / Fintype.card I := by
  let : Nonempty I := ⟨i⟩
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [eq_div_iff pos.ne', ← total_symmetrize D M g t]
  calc
    _ = ∑ _ : I, interim D (symmetrize M) g i t := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = _ := sum_congr rfl fun j _ => (symmetrize_anonymous M).common D g i j t

end
end Vohra.SymmetryLaw
