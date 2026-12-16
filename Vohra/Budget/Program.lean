module

public import Vohra.Budget.Payments

@[expose] public section

/-! Section 6.3, BOPT and the auction it models. A lottery assigns at
most one object at each profile. The charge is independent of the draw,
so the upper bound applies even to a losing bidder. Participation is
interim, with outside option zero. -/

namespace Vohra.Budget
open Finset Optimal Border IC
noncomputable section

variable {T I : Type} [Fintype T] [LinearOrder T] {f v q : T → ℝ} {n : ℕ} {b : ℝ}

structure BOPT (n : ℕ) (f v : T → ℝ) (b : ℝ) (q : T → ℝ) : Prop where
  relaxed : Relaxed n f q
  mono : Monotone q
  cap : ∀ t, price v q t ≤ b

def Solves (n : ℕ) (f v : T → ℝ) (b : ℝ) (q : T → ℝ) :=
  BOPT n f v b q ∧ ∀ a, BOPT n f v b a → payoff f (virtual f v) a ≤ payoff f (virtual f v) q

def HardBudget (b : ℝ) (p : Rule I T) := ∀ r i, p r i ≤ b

/-- A fixed charge for each own report, paid whether or not the bidder wins. -/
def collect (I : Type) (v q : T → ℝ) : Rule I T := fun r i => price v q (r i)

variable [Fintype I] [DecidableEq I] {F : Prior I T} {x p : Rule I T}

structure Admissible (F : Prior I T) (v : T → ℝ) (b : ℝ) (x p : Rule I T) : Prop where
  feasible : Feasible x
  truthful : BIC F (fun _ => v) x p
  voluntary : InterimIR F (fun _ => v) x p
  budget : HardBudget b p

def Maximizes (F : Prior I T) (v : T → ℝ) (b : ℝ) (x p : Rule I T) :=
  Admissible F v b x p ∧ ∀ y z, Admissible F v b y z → F.expected z ≤ F.expected p

omit [Fintype I] [DecidableEq I] in
theorem collect_anonymous (v q : T → ℝ) : Anonymous (collect I v q) := by
  intro e
  funext r i
  simp [collect, relabel]

theorem collect_interim (F : Prior I T) (v q : T → ℝ) (i : I) :
    F.interim (collect I v q) i = price v q := by
  funext t
  simp [Prior.interim, offers, collect, ← sum_mul, F.prob_sum]

omit [LinearOrder T] in
/-- If each bidder’s charge at every profile is at most the budget, the same bound holds for
every bidder’s interim charge at every report under any independent full-support prior. -/
theorem HardBudget.interim (cap : HardBudget b p) (F : Prior I T) (i : I) (t : T) :
    F.interim p i t ≤ b := by
  calc
    _ ≤ ∑ r, F.prob r * b := sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (cap _ i) (F.prob_pos r).le
    _ = _ := by rw [← sum_mul, F.prob_sum, one_mul]

variable [Nonempty I]

theorem expected_collect (law : Common F f) (v q : T → ℝ) :
    F.expected (collect I v q) = Fintype.card I * payoff f (virtual f v) q := by
  have same : ∀ i, F.mass i = f := law
  rw [F.expected_eq]
  simp only [collect_interim, same, virtual_identity law.positive, sum_const, card_univ,
    nsmul_eq_mul, payoff]

/-- For n ≥ 1 independent draws from a common finite list of strictly increasing values with full
support, any nonnegative nondecreasing chances satisfying the one-item upper-tail bounds and budget
on normalized charges admit an anonymous lottery charging by own report even on losses, making truth
maximize expected value won minus payment with nonnegative payoff and earning n times the BOPT
objective. -/
theorem implement (law : Common F f) (hv : StrictMono v)
    (h : BOPT (Fintype.card I) f v b q) :
    ∃ x : Rule I T, Anonymous x ∧ Anonymous (collect I v q) ∧
      F.interim x = (fun _ => q) ∧ Admissible F v b x (collect I v q) ∧
      F.expected (collect I v q) = Fintype.card I * payoff f (virtual f v) q := by
  have sets := (tails_iff (fun t => (law.positive t).le) law.normalized h.mono _).mpr h.relaxed.2
  obtain ⟨x, hx, anon, eq⟩ := (anonymous_border law).mpr ⟨h.relaxed.1, sets⟩
  refine ⟨x, anon, collect_anonymous _ _, eq, ⟨hx, ?_, ?_, fun _ _ => h.cap _⟩,
    expected_collect law _ _⟩
  · intro i
    rw [collect_interim, eq]
    exact price_IC hv h.mono
  · intro i
    rw [collect_interim, eq]
    exact price_IR hv h.relaxed.1

def mean (a : I → T → ℝ) (t : T) := (∑ i, a i t) / (Fintype.card I : ℝ)

omit [Fintype T] [LinearOrder T] [DecidableEq I] in
theorem mass_mean (f : T → ℝ) (a : I → T → ℝ) (s : Finset T) :
    (Fintype.card I : ℝ) * mass f (mean a) s = ∑ i, mass f (a i) s := by
  have n0 : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mass, mean, ← mul_div_assoc, ← sum_div, mul_div_cancel₀ _ n0, mul_sum]
  rw [sum_comm]

omit [DecidableEq I] [Nonempty I] in
theorem price_mean (v : T → ℝ) (a : I → T → ℝ) :
    price v (mean a) = mean (fun i => price v (a i)) := by
  funext t
  simp only [price_eq, mean, ← mul_div_assoc, ← sum_div, ← sub_div, sum_sub_distrib, mul_sum]
  rw [sum_comm]

/-- For n ≥ 1 independent draws from a common finite list of strictly increasing positive private
values with full support, every one-item auction respecting a common nonnegative budget at every
profile and making truth maximize expected value won minus payment with nonnegative payoff earns no
more per bidder than some feasible BOPT schedule, even if bidders are treated differently. -/
theorem reduce (law : Common F f) (hv : StrictMono v) (pos : ∀ t, 0 < v t)
    (hb : 0 ≤ b) (h : Admissible F v b x p) :
    ∃ a : T → ℝ, BOPT (Fintype.card I) f v b a ∧
      F.expected p ≤ Fintype.card I * payoff f (virtual f v) a := by
  choose a nn mono le eq cap using fun i => normalize pos hv hb
    (F.interim_nonneg h.feasible.1 i) (h.truthful i) (h.voluntary i) (h.budget.interim F i)
  have same : ∀ i, F.mass i = f := law
  have npos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨mean a, ⟨⟨fun t => div_nonneg (sum_nonneg fun i _ => nn i t) npos.le, ?_⟩,
    fun s t st => div_le_div_of_nonneg_right (sum_le_sum fun i _ => mono i st) npos.le, ?_⟩, ?_⟩
  · intro t
    rw [mass_mean]
    have cut := (independent_iff.mp (show Reduced F (F.interim x) from
      ⟨x, h.feasible, rfl⟩)).2 (fun _ => tail t)
    simp only [same, prod_const, card_univ] at cut
    exact le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le i j) (law.positive j).le) cut
  · intro t
    rw [price_mean]
    apply (div_le_iff₀ npos).mpr
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => cap i t)
  · rw [F.expected_eq, payoff, ← virtual_identity law.positive, price_mean,
      show (∑ t, f t * mean (fun i => price v (a i)) t) =
        mass f (mean (fun i => price v (a i))) univ from rfl, mass_mean]
    simp only [same, mass]
    exact sum_le_sum fun i _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans_eq (eq i t).symm) (law.positive t).le

/-- For n ≥ 1 independent draws from a common finite list of strictly increasing positive values
with full support and a nonnegative budget, every BOPT optimum gives an anonymous one-item lottery
charging by own report that maximizes revenue under the budget at every profile, Bayesian
truthfulness and nonnegative interim payoffs. -/
theorem optimal_auction (law : Common F f) (hv : StrictMono v) (pos : ∀ t, 0 < v t)
    (hb : 0 ≤ b) (h : Solves (Fintype.card I) f v b q) :
    ∃ x : Rule I T, Anonymous x ∧ F.interim x = (fun _ => q) ∧
      Maximizes F v b x (collect I v q) ∧
      F.expected (collect I v q) = Fintype.card I * payoff f (virtual f v) q := by
  obtain ⟨x, anon, _, eq, hx, rev⟩ := implement law hv h.1
  refine ⟨x, anon, eq, ⟨hx, ?_⟩, rev⟩
  intro y z hy
  obtain ⟨a, ha, bound⟩ := reduce law hv pos hb hy
  rw [rev]
  exact bound.trans (mul_le_mul_of_nonneg_left (h.2 a ha) (Nat.cast_nonneg _))

end
end Vohra.Budget
