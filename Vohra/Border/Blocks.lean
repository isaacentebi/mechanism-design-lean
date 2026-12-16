module

public import Vohra.Border.Score

@[expose] public section

namespace Vohra.Border
open Finset Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  {F : Prior I T} {f w : T → ℝ}

def atLeast (w : T → ℝ) (r : ℝ) := univ.filter (fun t => r ≤ w t)
def block (w : T → ℝ) (t : T) := univ.filter (fun z => w z = w t)

/-- When n ≥ 1 bidders draw independently from one finite type distribution with positive
probabilities and share one object equally at the highest nonnegative common score, a type with
nonnegative score wins with probability equal to the unconditional chance that its score is the
maximum divided by the expected number of bidders with that score. -/
theorem block_chance (law : Common F f) (i : I) (t : T) (pos : 0 ≤ w t) :
    chances F w i t =
      ((outside f (above w (w t))) ^ Fintype.card I -
        (outside f (atLeast w (w t))) ^ Fintype.card I) /
      ((Fintype.card I : ℝ) * ∑ z ∈ block w t, f z) := by
  let L := atLeast w (w t)
  let H := above w (w t)
  have low : Separated w L := by
    intro z hz
    have le : w t ≤ w z := (mem_filter.mp hz).2
    exact ⟨pos.trans le, fun u hu =>
      (lt_of_not_ge (fun e => hu (mem_filter.mpr ⟨mem_univ _, e⟩))).trans_le le⟩
  have high : Separated w H := by
    intro z hz
    have lt : w t < w z := (mem_filter.mp hz).2
    exact ⟨pos.trans lt.le, fun u hu =>
      (le_of_not_gt (fun e => hu (mem_filter.mpr ⟨mem_univ _, e⟩))).trans_lt lt⟩
  have sub : H ⊆ L := fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.le⟩
  have eq : L \ H = block w t := by
    ext z
    simp [L, H, atLeast, above, block, le_antisymm_iff, and_comm]
  have same := pooled_interim F (fun _ => w) i
  have diff : mass f (chances F w i) L - mass f (chances F w i) H =
      (∑ z ∈ block w t, f z) * chances F w i t := by
    unfold mass
    rw [← sum_sdiff_eq_sub sub, eq, sum_mul]
    exact sum_congr rfl fun z hz => congrArg (f z * ·) (same z t (mem_filter.mp hz).2)
  let : Nonempty I := ⟨i⟩
  have pop : 0 < ∑ z ∈ block w t, f z :=
    sum_pos (fun z _ => law.positive z) ⟨t, by simp [block]⟩
  have n : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (eq_div_iff (mul_pos n pop).ne').mpr
  rw [mul_comm, mul_assoc, ← diff, mul_sub, tight_score_set law i low, tight_score_set law i high]
  unfold L H
  ring

variable [LinearOrder T]

omit [DecidableEq T] in
/-- For finite independent draws with positive type probabilities and nondecreasing common scores,
each bidder’s interim winning chance under equal sharing at the highest nonnegative score is
nondecreasing in type. -/
theorem chances_monotone (F : Prior I T) (mono : Monotone w) (i : I) :
    Monotone (chances F w i) := by
  intro t u e
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (award_monotone (w := fun _ : I => w) (fun _ => mono) i r e) (F.prob_pos r).le

def Relaxed (n : ℕ) (f x : T → ℝ) := (∀ t, 0 ≤ x t) ∧ TailBounds n f x

/-- For independent draws from a common positive finite ordered type distribution and nondecreasing
scores, equal sharing at the highest nonnegative score gives nonnegative interim chances satisfying
all upper-tail Border bounds. -/
theorem chances_relaxed (law : Common F f) (mono : Monotone w) (i : I) :
    Relaxed (Fintype.card I) f (chances F w i) := by
  let : Nonempty I := ⟨i⟩
  exact (border_tails law (chances_monotone F mono i)).mp
    ⟨_, award_feasible _, identical_chances law w i⟩

def payoff (f w x : T → ℝ) := ∑ t, f t * w t * x t

/-- For n ≥ 1 bidders drawing independently from one finite ordered type distribution with positive
probabilities and common nondecreasing scores, sharing one object equally at the highest nonnegative
score and withholding if all scores are negative maximizes expected score even among nonnegative
interim chances required only to keep each upper tail’s total probability-weighted promises within
its chance of appearing. -/
theorem best_relaxed (law : Common F f) (mono : Monotone w) (i : I) {x : T → ℝ}
    (hx : Relaxed (Fintype.card I) f x) :
    payoff f w x ≤ payoff f w (chances F w i) := by
  let : Nonempty I := ⟨i⟩
  let y t := f t * chances F w i t
  have neg (t : T) (k : w t < 0) : y t = 0 := by simp [y, none_below F i k]
  have tight (r : T) (k : Jump w r) :
      ∑ t ∈ tail r, f t * x t ≤ ∑ t ∈ tail r, y t := by
    have sep : Separated w (tail r) := by
      intro t ht
      have l := mono (mem_tail.mp ht)
      exact ⟨k.1.le.trans l, fun u hu =>
        (k.2 u (lt_of_not_ge (mt mem_tail.mpr hu))).trans_le l⟩
    have n : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    exact (mul_le_mul_iff_right₀ n).mp ((hx.2 r).trans_eq (tight_score_set law i sep).symm)
  have nn (t : T) : 0 ≤ f t * x t := mul_nonneg (law.positive t).le (hx.1 _)
  have k := compare_scores (x := fun t => f t * x t) mono nn neg tight
  have eq (z : T → ℝ) : payoff f w z = ∑ t, w t * (f t * z t) := by
    exact sum_congr rfl fun _ _ => by ring
  rw [eq, eq]
  exact k

end
end Vohra.Border
