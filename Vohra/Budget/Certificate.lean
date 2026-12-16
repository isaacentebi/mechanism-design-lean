module

public import Vohra.Budget.Scores

@[expose] public section

/-! The two upper bounds in the optimization proof have simple equality
conditions. The first pools the top of the score distribution. The
second puts weight only on positive increases of the clipped score.
A highest-score lottery attains both bounds before imposing the budget. -/

namespace Vohra.Budget
open Finset Optimal Border
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {f v q w a : T → ℝ}
  {n : ℕ} {η b : ℝ} {k : T}

def Tight (n : ℕ) (f q : T → ℝ) (i : T) :=
  (n : ℝ) * mass f q (tail i) = 1 - (outside f (tail i))^n

structure Clears (n : ℕ) (f w q : T → ℝ) : Prop where
  zero : ∀ i, w i < 0 → q i = 0
  fills : ∀ i, Jump w i → Tight n f q i

def Flat (f v : T → ℝ) (η : ℝ) (k : T) (q : T → ℝ) :=
  ∀ i, k < i → net f v η i < poolScore f v η k * survival f i → rise q i = 0

structure Certificate (n : ℕ) (f v : T → ℝ) (b η : ℝ) (k : T) (q : T → ℝ) : Prop where
  feasible : BOPT n f v b q
  nonneg : 0 ≤ η
  bounded : η ≤ 1
  tight : η * (b - bill v q) = 0
  peak : Peak f v η k
  clears : Clears n f (score f v η k) q
  flat : Flat f v η k q

private theorem score_parts (f w q : T → ℝ) :
    payoff f w q = ∑ r, rise w r * mass f q (tail r) := by
  unfold mass
  rw [← parts w (fun t => f t * q t)]
  exact sum_congr rfl fun _ _ => by ring

private def clip (w : T → ℝ) (i : T) := max (w i) 0

private theorem clip_nn (mono : Monotone w) (i : T) : 0 ≤ rise (clip w) i :=
  drop_nonneg (T := Tᵒᵈ) (fun _ => le_max_right _ _) (fun _ _ h => max_le_max (mono h) le_rfl) i

private theorem clip_pos {i : T} (h : Jump w i) : 0 < rise (clip w) i := by
  let j : T := nextType (T := Tᵒᵈ) i
  change 0 < max (w i) 0 - (if j < i then max (w j) 0 else 0)
  rw [max_eq_left h.1.le, sub_pos]
  split
  · rename_i e
    exact max_lt (h.2 _ e) h.1
  · exact h.1

theorem Clears.exists (hn : 0 < n) (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (mono : Monotone w) :
    ∃ a, Relaxed n f a ∧ Monotone a ∧ Clears n f w a ∧ Pooled w a := by
  let F : Prior (Fin n) T := ⟨fun _ => f, fun _ => hf, fun _ => total⟩
  let i : Fin n := ⟨0, hn⟩
  have law : Common F f := fun _ => rfl
  refine ⟨chances F w i, ?_, chances_monotone F mono i, ⟨fun _ l => none_below F i l, ?_⟩,
    pooled_interim F (fun _ => w) i⟩
  · simpa only [Fintype.card_fin] using chances_relaxed law mono i
  · intro j h
    have sep : Separated w (tail j) := by
      intro t ht
      have m := mono (mem_tail.mp ht)
      exact ⟨h.1.le.trans m, fun u hu =>
        (h.2 u (lt_of_not_ge (mt mem_tail.mpr hu))).trans_le m⟩
    simpa only [Tight, Fintype.card_fin] using tight_score_set law i sep

private theorem clip_comparison (h : Clears n f w a) (hn : 0 < n) (hf : ∀ i, 0 < f i)
    (mono : Monotone w) (hq : Relaxed n f q) :
    (∀ i, f i * w i * q i ≤ f i * clip w i * q i) ∧
    (∀ i, rise (clip w) i * mass f q (tail i) ≤ rise (clip w) i * mass f a (tail i)) ∧
    payoff f (clip w) a = payoff f w a := by
  refine ⟨fun i => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (hf i).le) (hq.1 i), ?_, ?_⟩
  · intro i
    rcases (clip_nn mono i).eq_or_lt with he | hp
    · rw [← he, zero_mul, zero_mul]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hn').mp
      ((hq.2 i).trans_eq (h.fills i (rise_positive mono hp)).symm)) hp.le
  · refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (w i) 0 with l | l
    · rw [h.zero i l, mul_zero, mul_zero]
    · rw [clip, max_eq_left l]

theorem Clears.best (h : Clears n f w a) (hn : 0 < n) (hf : ∀ i, 0 < f i)
    (mono : Monotone w) (hq : Relaxed n f q) : payoff f w q ≤ payoff f w a := by
  obtain ⟨lo, hi, eq⟩ := clip_comparison h hn hf mono hq
  calc
    _ ≤ payoff f (clip w) q := sum_le_sum fun i _ => lo i
    _ ≤ payoff f (clip w) a := by
      rw [score_parts, score_parts]
      exact sum_le_sum fun i _ => hi i
    _ = _ := eq

theorem Clears.of_best (h : Clears n f w a) (hn : 0 < n) (hf : ∀ i, 0 < f i)
    (mono : Monotone w) (hq : Relaxed n f q) (best : payoff f w a ≤ payoff f w q) :
    Clears n f w q := by
  obtain ⟨lo, hi, eq⟩ := clip_comparison h hn hf mono hq
  have t : payoff f w q ≤ payoff f (clip w) q := sum_le_sum fun i _ => lo i
  have u : payoff f (clip w) q ≤ payoff f (clip w) a := by
    rw [score_parts, score_parts]
    exact sum_le_sum fun i _ => hi i
  have lower := le_antisymm t (u.trans (eq.trans_le best))
  have upper := le_antisymm u ((eq.trans_le best).trans t)
  constructor
  · intro i neg
    have e := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => lo j)).mp lower i (mem_univ i)
    rw [clip, max_eq_right neg.le, mul_zero, zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (hf i).ne' neg.ne)
  · intro i jump
    rw [score_parts, score_parts] at upper
    have e := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => hi j)).mp upper i (mem_univ i)
    rw [Tight, mul_left_cancel₀ (clip_pos jump).ne' e]
    exact h.fills i jump

private theorem increment_bound (peak : Peak f v η k) (hf : ∀ i, 0 < f i)
    (unit : UnitSteps v) (nn : ∀ i, 0 ≤ q i) (mono : Monotone q) (i : T) :
    rise q i * net f v η i ≤ rise q i * ∑ j ∈ tail i, f j * score f v η k j :=
  mul_le_mul_of_nonneg_left (peak.tail_bound hf unit i) (rise_nn nn mono i)

theorem Peak.upper (peak : Peak f v η k) (hf : ∀ i, 0 < f i)
    (unit : UnitSteps v) (nn : ∀ i, 0 ≤ q i) (mono : Monotone q) :
    adjusted f v η q ≤ payoff f (score f v η k) q := by
  rw [adjusted_steps hf, by_increments]
  exact sum_le_sum fun i _ => increment_bound peak hf unit nn mono i

/-- On a finite unit grid with positive masses, a nonnegative nondecreasing allocation attains
the pooled score bound on adjusted revenue exactly when every increase after the first maximum
of the adjusted upper-tail average occurs at another maximum. -/
theorem Peak.exact_iff (peak : Peak f v η k) (hf : ∀ i, 0 < f i)
    (unit : UnitSteps v) (nn : ∀ i, 0 ≤ q i) (mono : Monotone q) :
    adjusted f v η q = payoff f (score f v η k) q ↔ Flat f v η k q := by
  rw [adjusted_steps hf, by_increments, sum_eq_sum_iff_of_le
    (fun i (_ : i ∈ univ) => increment_bound peak hf unit nn mono i)]
  constructor
  · intro eq i ki lt
    have e := eq i (mem_univ i)
    rw [score_tail hf unit, ite_eq_right (not_le.mpr ki)] at e
    exact (mul_eq_mul_left_iff.mp e).resolve_left lt.ne
  · intro flat i _
    rw [score_tail hf unit]
    split
    · rfl
    · rename_i h
      rcases (peak.bound hf i).eq_or_lt with e | e
      · rw [e]
      · rw [flat i (lt_of_not_ge h) e, zero_mul, zero_mul]

theorem Flat.of_pooled (hp : Pooled (score f v η k) q) : Flat f v η k q := by
  intro i ki _
  let j : T := nextType (T := Tᵒᵈ) i
  have l : j < i := lt_next (T := Tᵒᵈ) ki
  have ge : k ≤ j := next_le (T := Tᵒᵈ) ki
  change q i - (if j < i then q j else 0) = 0
  rw [ite_eq_left l, sub_eq_zero]
  exact hp _ _ (by simp [score, not_lt.mpr ge, not_lt.mpr ki.le])

/-- For n ≥ 1 bidders, a finite unit grid with positive masses and a multiplier in [0,1] that
vanishes for a slack cap, a feasible BOPT schedule with nondecreasing corrected scores maximizes
revenue minus that multiple of the top charge without the cap if it excludes negative scores,
exhausts supply at each positive score jump and raises chances beyond the first maximum of the
adjusted upper-tail average only at another maximum. -/
theorem Certificate.support (h : Certificate n f v b η k q) (hn : 0 < n)
    (hf : ∀ i, 0 < f i) (unit : UnitSteps v) (mono : Monotone (corrected f v η)) :
    Support n f v b η q := by
  refine ⟨h.feasible, h.nonneg, h.bounded, h.tight, fun a ha ma => ?_⟩
  have exact' := (h.peak.exact_iff hf unit h.feasible.relaxed.1 h.feasible.mono).mpr h.flat
  exact (h.peak.upper hf unit ha.1 ma).trans
    ((h.clears.best hn hf (h.peak.monotone hf unit mono) ha).trans_eq exact'.symm)

/-- With at least one bidder, positive probabilities totaling one on a finite unit grid and
nondecreasing corrected scores, a schedule with a supporting multiplier excludes negative scores,
fills the upper tail at each positive score jump and raises chances after the first maximum of
the adjusted upper-tail average only at another maximum. -/
theorem Support.certificate (h : Support n f v b η q) (hn : 0 < n)
    (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1) (unit : UnitSteps v)
    (mono : Monotone (corrected f v η)) (peak : Peak f v η k) :
    Certificate n f v b η k q := by
  have m := peak.monotone hf unit mono
  obtain ⟨a, ha, ma, clear, pooled⟩ := Clears.exists hn hf total m
  have eq := (peak.exact_iff hf unit ha.1 ma).mpr (Flat.of_pooled pooled)
  have lower := eq.symm.trans_le (h.best a ha ma)
  have upper := peak.upper hf unit h.feasible.relaxed.1 h.feasible.mono
  have top := clear.best hn hf m h.feasible.relaxed
  exact ⟨h.feasible, h.nonneg, h.bounded, h.tight, peak,
    clear.of_best hn hf m h.feasible.relaxed (lower.trans upper),
    (peak.exact_iff hf unit h.feasible.relaxed.1 h.feasible.mono).mp
      (le_antisymm upper (top.trans lower))⟩

/-- For n ≥ 1 bidders, finitely many positive values one unit apart, positive nonincreasing
probabilities totaling one, strictly increasing virtual values and a nonnegative budget, a feasible
BOPT schedule is optimal exactly when some multiplier in [0,1], zero for a slack cap, makes the
schedule exclude negative scores, exhaust supply at every positive score jump and raise chances
beyond the first maximum of the adjusted upper-tail average only at another maximum. -/
theorem certificate_iff [Nonempty T] (hn : 0 < n) (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (unit : UnitSteps v) (hb : 0 ≤ b)
    (dec : Antitone f) (reg : StrictMono (virtual f v)) :
    Solves n f v b q ↔ ∃ η k, Certificate n f v b η k q := by
  rw [solves_iff hf total hv pos hb]
  constructor
  · rintro ⟨η, h⟩
    obtain ⟨k, peak⟩ := peak_exists f v η
    exact ⟨η, k, h.certificate hn hf total unit
      (corrected_strict hf dec h.nonneg reg).monotone peak⟩
  · rintro ⟨η, k, h⟩
    exact ⟨η, h.support hn hf unit (corrected_strict hf dec h.nonneg reg).monotone⟩

end
end Vohra.Budget
