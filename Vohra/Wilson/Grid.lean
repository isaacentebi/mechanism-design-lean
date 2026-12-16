module

public import Vohra.Wilson.Ray

@[expose] public section

/-! Section 6.5.1. The radial distribution is common to the angles.
Allow arbitrary positive masses and arbitrary finitely many angles. -/

namespace Vohra.Wilson
open Finset IC Optimal
noncomputable section

variable {T A : Type}

def values (r : T → ℝ) (angle : A → ℝ) (q : A → T → ℝ × ℝ) : Table (A × T) ℝ :=
  fun i j => gross (ray (angle i.1) (r i.2)) (q j.1 j.2)

def charges (p : A → T → ℝ) (i : A × T) := p i.1 i.2

def Feasible (r : T → ℝ) (angle : A → ℝ) (q : A → T → ℝ × ℝ) (p : A → T → ℝ) :=
  Honest (values r angle q) (charges p) ∧ IR (values r angle q) (charges p)

def RayFeasible (r : T → ℝ) (angle : A → ℝ) (q : A → T → ℝ × ℝ) (p : A → T → ℝ) :=
  ∀ a, Honest (table (linear r) (project (angle a) ∘ q a)) (p a) ∧
       IR (table (linear r) (project (angle a) ∘ q a)) (p a)

def aligned (angle : A → ℝ) (R : T → ℝ) (a : A) (i : T) := ray (angle a) (R i)

variable {r f R w : T → ℝ} {g angle : A → ℝ} {q : A → T → ℝ × ℝ} {p : A → T → ℝ}

theorem Feasible.rays (h : Feasible r angle q p) : RayFeasible r angle q p := by
  intro a
  constructor
  · intro i j
    simpa only [values, gross_ray, charges, table, linear, Function.comp_apply] using
      h.1 (a,i) (a,j)
  · intro i
    simpa only [values, gross_ray, charges, table, linear, Function.comp_apply] using h.2 (a,i)

variable [Fintype T] [LinearOrder T]

def tariff (r R : T → ℝ) (_ : A) := price r R

/-- On any finite polar grid, every nonnegative nondecreasing common length schedule with its discrete envelope charge is voluntary and truthful against all reports, including changes in angle. -/
theorem aligned_feasible (hr : StrictMono r) (hr0 : ∀ i, 0 ≤ r i)
    (hm : Monotone R) (hR : ∀ i, 0 ≤ R i) (angle : A → ℝ) :
    Feasible r angle (aligned angle R) (tariff r R) := by
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩
    simp only [values, aligned, charges, tariff, gross_ray, project_self]
    have h := price_IC hr hm i j
    unfold table linear at h
    exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
      (project_le (angle a) (angle b) (hR j)) (hr0 i)) le_rfl) h
  · rintro ⟨a,i⟩
    simp only [values, aligned, charges, tariff, gross_ray, project_self]
    exact price_IR hr hR i

variable [Fintype A]

def profit (f : T → ℝ) (g : A → ℝ) (q : A → T → ℝ × ℝ) (p : A → T → ℝ) :=
  ∑ a, g a * rayProfit f (q a) (p a)

def IsOpt (r f : T → ℝ) (angle g : A → ℝ) (q : A → T → ℝ × ℝ) (p : A → T → ℝ) :=
  Feasible r angle q p ∧ ∀ z b, Feasible r angle z b → profit f g z b ≤ profit f g q p

omit [LinearOrder T] in
/-- Without participation, the printed OPT-W has no maximizer on a nonempty finite grid with positive masses, since adding one to all charges preserves truth and raises profit. -/
theorem no_opt_without_participation [Nonempty T] [Nonempty A] (hf : ∀ i, 0 < f i)
    (hg : ∀ a, 0 < g a) (h : Honest (values r angle q) (charges p)) :
    ∃ b, Honest (values r angle q) (charges b) ∧ profit f g q p < profit f g q b := by
  refine ⟨fun a i => p a i + 1, ?_, ?_⟩
  · intro i j
    have hh := h i j
    unfold charges at *
    linarith
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro a _
  apply mul_lt_mul_of_pos_left _ (hg a)
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro i _
  exact mul_lt_mul_of_pos_left (by linarith) (hf i)

/-- Lemma 6.5.2. With positive product weights and strictly increasing nonnegative radii, even the relaxation keeping only same-ray comparisons and participation has a common upper bound attained solely by one length and one charge per radius. -/
theorem radial_bound (hr : StrictMono r) (hr0 : ∀ i, 0 ≤ r i) (hf : ∀ i, 0 < f i)
    (hg : ∀ a, 0 < g a) (hw : Ironed f (virtual f r) w) (h : RayFeasible r angle q p) :
    profit f g q p ≤ ∑ a, g a * rayBound f w ∧
    (profit f g q p = ∑ a, g a * rayBound f w →
      q = aligned angle (positivePart w) ∧ p = tariff r (positivePart w)) := by
  have hh (a : A) := ray_optimum hr hr0 hf hw (angle a) (q a) (h a).1 (h a).2
  refine ⟨sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hh a).1 (hg a).le), fun he => ?_⟩
  have heq := weighted_eq hg (fun a => (hh a).1) he
  exact ⟨funext fun a => ((hh a).2 (heq a)).1, funext fun a => ((hh a).2 (heq a)).2⟩

/-- With positive product masses on a finite polar grid of strictly increasing nonnegative radii, the truthful voluntary optimum consists exactly of radial bundles of lengths equal to the positive ironed virtual values and their discrete envelope charges. -/
theorem grid_solution (hr : StrictMono r) (hr0 : ∀ i, 0 ≤ r i) (hf : ∀ i, 0 < f i)
    (hg : ∀ a, 0 < g a) (hw : Ironed f (virtual f r) w) :
    IsOpt r f angle g q p ↔
      q = aligned angle (positivePart w) ∧ p = tariff r (positivePart w) := by
  have hfz := aligned_feasible hr hr0 (show Monotone (positivePart w) from
    monotone_const.max hw.mono) (fun _ => le_max_left _ _) angle
  have he : profit f g (aligned angle (positivePart w)) (tariff r (positivePart w)) =
      ∑ a, g a * rayBound f w := by
    exact sum_congr rfl fun a _ => congrArg (g a * ·) (ray_attains hf hw (angle a))
  constructor
  · rintro ⟨h,ho⟩
    obtain ⟨hle,heq⟩ := radial_bound hr hr0 hf hg hw h.rays
    exact heq (hle.antisymm (he.ge.trans (ho _ _ hfz)))
  · rintro ⟨rfl,rfl⟩
    exact ⟨hfz, fun z b h => (radial_bound hr hr0 hf hg hw h.rays).1.trans he.ge⟩

/-- Theorem 6.5.4. At any positive product weights on a finite polar grid of strictly increasing nonnegative radii, one nonnegative nondecreasing length schedule and its common radial prices give the unique truthful voluntary profit maximum. -/
theorem optimum_exists (hr : StrictMono r) (hr0 : ∀ i, 0 ≤ r i) (hf : ∀ i, 0 < f i)
    (hg : ∀ a, 0 < g a) (angle : A → ℝ) :
    ∃ R, Monotone R ∧ (∀ i, 0 ≤ R i) ∧
      ∀ q p, IsOpt r f angle g q p ↔ q = aligned angle R ∧ p = tariff r R := by
  obtain ⟨w,hw⟩ := ironing_exists hf (virtual f r)
  exact ⟨positivePart w, monotone_const.max hw.mono, fun i => le_max_left _ _,
    fun _ _ => grid_solution hr hr0 hf hg hw⟩

end
end Vohra.Wilson
