module

public import Vohra.Budget.Boundary
public import Vohra.Budget.Profiles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Theorem 6.3.1, pp. 135–139.  The proof defines the lower cutoff as the
first positive chance and the upper cutoff as the first binding payment.
Here both lie strictly inside the support.  Indices 0 through 3 represent
values 1 through 4, so equation (6.28) at upper cutoff 3 uses index 1,
the index immediately below it. -/

namespace Vohra.CutoffReading
open Finset Optimal Border Budget
noncomputable section

abbrev T := Fin 4

def f : T → ℝ := ![9/20, 5/20, 4/20, 2/20]
def budget : ℝ := 79/40
def q : T → ℝ := ![0, 23/40, 17/20, 17/20]

private theorem positive (t : T) : 0 < f t := by fin_cases t <;> norm_num [f]
private theorem total : ∑ t, f t = 1 := by norm_num [Fin.sum_univ_four, f]

/-- On values 1 through 4 with masses 9, 5, 4 and 2 divided by 20, all masses are positive and sum
to one, masses and ratios of strictly higher mass to own mass fall strictly, and virtual values rise
strictly. -/
theorem regular :
    (∀ i, 0 < f i) ∧ (∑ i, f i = 1) ∧ StrictAnti f ∧
      StrictAnti (fun i => tailMass f i / f i) ∧ StrictMono (virtual f value) := by
  have ratios : (fun i => tailMass f i / f i) = ![11/9, 6/5, 1/2, 0] := by
    funext i
    fin_cases i <;> norm_num [tailMass, sum_filter, Fin.sum_univ_four, f]
  have dec : StrictAnti f := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i <;> norm_num [f]
  have hazard : StrictAnti (fun i => tailMass f i / f i) := by
    rw [ratios, Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i <;> norm_num
  exact ⟨positive, total, dec, hazard,
    hazard_regular positive values_strict values_step hazard.antitone⟩

def prior : Prior Bool T := ⟨fun _ => f, fun _ => regular.1, fun _ => regular.2.1⟩

private theorem top (a : T → ℝ) :
    bill value a = 4 * a 3 - a 0 - a 1 - a 2 := by
  rw [bill_eq value a (show ∀ i : T, i ≤ 3 by decide), grid_price values_step]
  norm_num [value, sum_filter, Fin.sum_univ_four, Fin.lt_def]
  ring

private theorem revenue (a : T → ℝ) :
    payoff f (virtual f value) a = (-2 * a 0 + 4 * a 1 + 10 * a 2 + 8 * a 3) / 20 := by
  rw [payoff, ← virtual_identity positive]
  simp only [Fin.sum_univ_four, grid_price values_step]
  norm_num [value, sum_filter, Fin.sum_univ_four, f]
  ring

private theorem bounds {a : T → ℝ} (h : Relaxed 2 f a) :
    mass f a (tail 1) ≤ 319/800 ∧ mass f a (tail 2) ≤ 51/200 := by
  have h1 := h.2 1
  have h2 := h.2 2
  rw [outside_eq total] at h1 h2
  norm_num [mass, tail, sum_filter, Fin.sum_univ_four, Fin.le_def, f] at h1 h2 ⊢
  constructor <;> linarith

-- Increase the bottom chance or move probability from value 3 to value 4.
private def vary (l d : ℝ) : T → ℝ := ![l, 23/40, 17/20 - d, 17/20 + 2*d]

private theorem varies {l d : ℝ} (hl : 0 ≤ l) (hu : l ≤ 9/40) (hd : 0 ≤ d) (he : d ≤ 1/20) :
    Relaxed 2 f (vary l d) ∧ Monotone (vary l d) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [vary] <;> linarith
  · intro i
    rw [outside_eq total]
    fin_cases i <;>
      norm_num [mass, tail, sum_filter, Fin.sum_univ_four, Fin.le_def, f, vary] <;> linarith
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i <;> norm_num [vary] <;> linarith

/-- With two bidders and values 1 through 4 of probabilities 9, 5, 4 and 2 divided by 20,
the gap in revenue less any multiple of the top charge is a weighted sum of unused supply for
values at least 2 and at least 3, the chance given to 1 and the extra chance given to 4 over 3. -/
theorem gap (η : ℝ) (a : T → ℝ) :
    adjusted f value η q - adjusted f value η a =
      (4/5 + 4*η) * (319/800 - mass f a (tail 1)) +
      (11/5 - 14*η) * (51/200 - mass f a (tail 2)) +
      (1/10 - η) * a 0 + (3*η - 1/10) * (a 3 - a 2) := by
  simp only [adjusted, revenue, top]
  norm_num [q, mass, tail, sum_filter, Fin.sum_univ_four, Fin.le_def, f]
  ring

private theorem feasible : BOPT 2 f value budget q := by
  have eq : vary 0 0 = q := by funext i; fin_cases i <;> norm_num [vary, q]
  obtain ⟨rel, mono⟩ := varies (l := 0) (d := 0) le_rfl (by norm_num) le_rfl (by norm_num)
  rw [eq] at rel mono
  refine ⟨rel, mono, (bill_iff values_positive values_strict mono).mp ?_⟩
  rw [top]
  norm_num [q, budget]

/-- With two bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2 divided by 20 and
budget 79/40, the multipliers supporting the chances 0, 23/40, 17/20 and 17/20 form exactly the
closed interval from 1/30 to 1/10. -/
theorem support_iff (η : ℝ) : Support 2 f value budget η q ↔ 1/30 ≤ η ∧ η ≤ 1/10 := by
  constructor
  · intro h
    obtain ⟨l, lm⟩ := varies (l := 9/40) (d := 0) (by norm_num) le_rfl le_rfl (by norm_num)
    obtain ⟨d, dm⟩ := varies (l := 0) (d := 1/20) le_rfl (by norm_num) (by norm_num) le_rfl
    have low := h.best _ d dm
    have high := h.best _ l lm
    norm_num [adjusted, revenue, top, vary, q] at low high
    constructor <;> linarith
  · rintro ⟨lo, hi⟩
    refine ⟨feasible, by linarith, by linarith, by rw [top]; norm_num [q, budget], ?_⟩
    intro a h mono
    obtain ⟨u, v⟩ := bounds h
    rw [← sub_nonneg, gap]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by linarith) (sub_nonneg.mpr u))
      (mul_nonneg (by linarith) (sub_nonneg.mpr v)))
      (mul_nonneg (by linarith) (h.1 0)))
      (mul_nonneg (by linarith) (sub_nonneg.mpr (mono (by decide))))

/-- With two bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2 divided by 20
and budget 79/40, the unique BOPT optimum gives winning chances 0, 23/40, 17/20 and 17/20. -/
theorem unique (a : T → ℝ) : Solves 2 f value budget a ↔ a = q := by
  have opt := ((support_iff (1/20)).mpr (by norm_num)).solves values_positive values_strict
  constructor
  · intro h
    have better := h.2 _ feasible
    have cap := (bill_iff values_positive values_strict h.1.mono).mpr h.1.cap
    obtain ⟨u, v⟩ := bounds h.1.relaxed
    have high := h.1.mono (show (2 : T) ≤ 3 by decide)
    have low := h.1.relaxed.1 0
    rw [revenue, revenue] at better
    norm_num [top, budget, q, mass, tail, sum_filter, Fin.sum_univ_four,
      Fin.le_def, f] at better cap u v
    funext t
    fin_cases t <;> norm_num [q] <;> linarith
  · rintro rfl
    exact opt

end
end Vohra.CutoffReading
