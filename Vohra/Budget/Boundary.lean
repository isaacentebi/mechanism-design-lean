module

public import Vohra.Budget.Cutoffs

@[expose] public section

/-! No assumption that the budget binds, or that the cutoffs are distinct,
is needed. These extreme cases also work without distributional regularity. -/

namespace Vohra.Budget
open Finset Optimal Border IC
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {f v q : T → ℝ} {n : ℕ} {b : ℝ} {l : T}

/-- For any finite bidder count and nonempty finite list of strictly increasing positive values with
positive probabilities totaling one, a BOPT optimum whose top normalized charge falls short of a
nonnegative budget still maximizes revenue over all nonnegative nondecreasing chances satisfying the
one-item upper-tail supply bounds when the cap is removed. -/
theorem slack [Nonempty T] (hf : ∀ t, 0 < f t) (total : ∑ i, f i = 1)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (hb : 0 ≤ b) (opt : Solves n f v b q)
    (loose : bill v q < b) (a : T → ℝ) (ha : Relaxed n f a) (mono : Monotone a) :
    payoff f (virtual f v) a ≤ payoff f (virtual f v) q := by
  obtain ⟨η, s⟩ := (solves_iff hf total hv pos hb).mp opt
  have eq := (mul_eq_zero.mp s.tight).resolve_right (sub_pos.mpr loose).ne'
  simpa only [adjusted, eq, zero_mul, sub_zero] using s.best a ha mono

/-- On a finite unit grid every normalized charge is own value times own probability less the sum of all lower probabilities. -/
theorem grid_price (unit : UnitSteps v) (q : T → ℝ) (i : T) :
    price v q i = v i * q i - ∑ j with j < i, q j := by
  rw [price_eq]
  exact congrArg (v i * q i - ·) (sum_congr rfl fun j hj => by
    rw [unit j (lt_next (mem_filter.mp hj).2), one_mul])

theorem bottom_price (v q : T → ℝ) (bot : ∀ t, l ≤ t) :
    price v q l = v l * q l := by
  have e : (univ.filter fun t => t < l) = ∅ :=
    eq_empty_of_forall_notMem fun t h => (not_lt.mpr (bot t)) (mem_filter.mp h).2
  rw [price_eq, e, sum_empty, sub_zero]

theorem constant_price (hv : StrictMono v) (pos : ∀ t, 0 < v t) (bot : ∀ t, l ≤ t)
    (b : ℝ) (i : T) : price v (fun _ => b / v l) i = b := by
  have same := taxation (s := i) (t := l) (price_IC hv (show Monotone (fun _ : T => b / v l) from monotone_const))
    (show (fun _ : T => b / v l) i = (fun _ : T => b / v l) l from rfl)
  exact same.trans ((bottom_price _ _ bot).trans (mul_div_cancel₀ _ (pos l).ne'))

theorem budget_bound (hf : ∀ t, 0 < f t) (total : ∑ i, f i = 1) (h : BOPT n f v b q) :
    payoff f (virtual f v) q ≤ b := by
  rw [payoff, ← virtual_identity hf]
  calc
    _ ≤ ∑ t, f t * b := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h.cap t) (hf t).le
    _ = b := by rw [← sum_mul, total, one_mul]

theorem equal_at_budget (hf : ∀ t, 0 < f t) (total : ∑ i, f i = 1)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (bot : ∀ t, l ≤ t)
    (h : BOPT n f v b q) (e : payoff f (virtual f v) q = b) :
    q = fun _ => b / v l := by
  have equality : ∑ t, f t * price v q t = ∑ t, f t * b := by
    rw [← sum_mul, total, one_mul, virtual_identity hf]
    exact e
  have full (t : T) : price v q t = b := mul_left_cancel₀ (hf t).ne'
    ((sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) =>
      mul_le_mul_of_nonneg_left (h.cap i) (hf i).le)).mp equality t (mem_univ t))
  have p := full l
  rw [bottom_price _ _ bot] at p
  funext t
  rw [(binding_pool pos hv (price_IC hv h.mono) h.cap (full l) (bot t)).2]
  exact (eq_div_iff (pos l).ne').mpr ((mul_comm _ _).trans p)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {F : Prior I T}

/-- For n ≥ 1 independent draws from a common finite list of strictly increasing positive values
with full support, if the common nonnegative budget times n is at most the lowest value, the unique
BOPT optimum gives everyone a chance equal to the budget divided by that value and an anonymous
one-item auction charging the full budget maximizes revenue under Bayesian truthfulness and
nonnegative interim payoffs. -/
theorem small_budget (law : Common F f) (hv : StrictMono v) (pos : ∀ t, 0 < v t)
    (bot : ∀ t, l ≤ t) (hb : 0 ≤ b) (small : (Fintype.card I : ℝ) * b ≤ v l) :
    let a : T → ℝ := fun _ => b / v l
    (∀ q, Solves (Fintype.card I) f v b q ↔ q = a) ∧ (∀ t, price v a t = b) ∧
    ∃ x : Rule I T, Anonymous x ∧ F.interim x = (fun _ => a) ∧
      Maximizes F v b x (collect I v a) ∧ F.expected (collect I v a) = Fintype.card I * b := by
  intro a
  let y : Rule I T := fun _ _ => b / v l
  have feasible : Feasible y := by
    refine ⟨fun _ _ => div_nonneg hb (pos l).le, fun r => ?_⟩
    rw [show (∑ i, y r i) = (Fintype.card I : ℝ) * (b / v l) by simp [y], ← mul_div_assoc]
    exact (div_le_one (pos l)).mpr small
  have red : Reduced F (fun _ => a) := by
    refine ⟨y, feasible, ?_⟩
    funext i t
    simp [Prior.interim, offers, y, a, ← sum_mul, F.prob_sum]
  have mono : Monotone a := monotone_const
  have e : ∀ t, price v a t = b := constant_price hv pos bot b
  have ok : BOPT (Fintype.card I) f v b a :=
    ⟨(border_tails law mono).mp red, mono, fun t => (e t).le⟩
  have rev : payoff f (virtual f v) a = b := by
    rw [payoff, ← virtual_identity law.positive]
    simp only [e, ← sum_mul, law.normalized, one_mul]
  have opt : Solves (Fintype.card I) f v b a := ⟨ok, fun q h =>
    (budget_bound law.positive law.normalized h).trans_eq rev.symm⟩
  obtain ⟨x, anon, eq, best, earned⟩ := optimal_auction law hv pos hb opt
  rw [rev] at earned
  refine ⟨fun q => ⟨fun h => ?_, fun h => h.symm ▸ opt⟩, e, x, anon, eq, best, earned⟩
  exact equal_at_budget law.positive law.normalized hv pos bot h.1
    (le_antisymm (budget_bound law.positive law.normalized h.1) (rev.symm.trans_le (h.2 a ok)))

end
end Vohra.Budget
