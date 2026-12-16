module

public import Vohra.LotteryValues.Families

@[expose] public section

/-! The precise scope of a test based on means. We quantify over arbitrary
finite lotteries for one agent on a nondegenerate interval [0,H]. Restricted
families, such as those in Families.lean, can satisfy the test more often. -/

namespace Vohra.LotteryValues
open IC Finset Set
noncomputable section

variable {H : ℝ} {S T : Type} [Fintype S] {μ x : S → ℝ}

private theorem mean_mem (nn : ∀ s, 0 ≤ μ s) (one : ∑ s, μ s = 1)
    (hx : ∀ s, x s ∈ Icc 0 H) : (∑ s, μ s * x s) ∈ Icc 0 H := by
  refine ⟨sum_nonneg (fun s _ => mul_nonneg (nn s) (hx s).1), ?_⟩
  calc
    _ ≤ ∑ s, μ s * H := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hx s).2 (nn s)
    _ = H := by rw [← sum_mul, one, one_mul]

private theorem mean_affine (one : ∑ s, μ s = 1) (x : S → ℝ) (a b : ℝ) :
    ∑ s, μ s * (a * x s + b) = a * (∑ s, μ s * x s) + b := by
  calc
    _ = ∑ s, (a * (μ s * x s) + μ s * b) := by
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, one, one_mul]

def PreservesMeans (H : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] (μ x : S → ℝ), (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 →
    (∀ s, x s ∈ Icc 0 H) → ∑ s, μ s * g (x s) = g (∑ s, μ s * x s)

/-- For H > 0, expected value equals value at the mean quantity for every finite lottery on [0,H]
exactly when value is a straight-line function of quantity on that interval. -/
theorem preservesMeans_iff (pos : 0 < H) (g : ℝ → ℝ) :
    PreservesMeans H g ↔ ∀ z ∈ Icc 0 H, g z = (g H - g 0) / H * z + g 0 := by
  constructor
  · intro h z hz
    let p : Bool → ℝ := fun s => if s then z/H else 1-z/H
    let y : Bool → ℝ := fun s => if s then H else 0
    have nn (s : Bool) : 0 ≤ p s := by
      cases s
      · exact sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa using hz.2))
      exact div_nonneg hz.1 pos.le
    have one : ∑ s, p s = 1 := by simp [p]
    have bounds (s : Bool) : y s ∈ Icc 0 H := by cases s <;> simp [y, pos.le]
    have e := h Bool p y nn one bounds
    have avg : ∑ s, p s * y s = z := by simp [p, y, div_mul_cancel₀ _ pos.ne']
    rw [avg, Fintype.sum_bool] at e
    rw [← e]
    simp only [p, y, Bool.false_eq_true, ↓reduceIte]
    ring
  intro h S _ μ x nn one hx
  rw [h _ (mean_mem nn one hx), ← mean_affine one]
  exact sum_congr rfl fun s _ => congrArg (μ s * ·) (h _ (hx s))

variable [LinearOrder T] {v : T → ℝ → ℝ}

/-- The raw mean test is required to hold for every menu of lotteries,
with no cross-report restrictions beyond the bounds on quantities. -/
def MeanTest (H : ℝ) (v : T → ℝ → ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] (μ : S → ℝ) (x : T → S → ℝ),
    (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → (∀ r s, x r s ∈ Icc 0 H) →
    ((∃ P, Bayesian μ (gross v x) P) ↔ Monotone (mean μ id x))

def slope (H : ℝ) (v : T → ℝ → ℝ) (t : T) := (v t H - v t 0) / H

def AffineGaps (H : ℝ) (v : T → ℝ → ℝ) : Prop :=
  StrictMono (slope H v) ∧ ∀ i j z, z ∈ Icc 0 H →
    v j z - v i z = (slope H v j - slope H v i) * z + (v j 0 - v i 0)

/-- If monotone means always characterize Bayesian implementation on a bounded quantity interval, every difference between two types' values preserves the mean of every finite lottery there. -/
theorem MeanTest.gaps (h : MeanTest H v) (i j : T) :
    PreservesMeans H (fun q => v j q - v i q) := by
  intro S _ μ x nn one hx
  by_cases ij : i = j
  · simp [ij]
  have order (y z : S → ℝ) (hy : ∀ s, y s ∈ Icc 0 H) (hz : ∀ s, z s ∈ Icc 0 H)
      (eq : ∑ s, μ s * y s = ∑ s, μ s * z s) :
      ∑ s, μ s * (v j (y s) - v i (y s)) ≤ ∑ s, μ s * (v j (z s) - v i (z s)) := by
    let X : T → S → ℝ := fun r => if r = j then z else y
    have bounds (r : T) (s : S) : X r s ∈ Icc 0 H := by
      by_cases e : r = j <;> simp [X, e, hy s, hz s]
    have same (r : T) : mean μ id X r = ∑ s, μ s * z s := by
      by_cases e : r = j <;> simp [mean, X, e, eq]
    have mono : Monotone (mean μ id X) := fun r t _ => (same r).trans (same t).symm |>.le
    obtain ⟨P, hp⟩ := (h S μ X nn one bounds).mpr mono
    have cycle := ((bayesian_interim _ _ _).mp hp).two_cycle i j
    simp only [interim, gross, X, ij, ↓reduceIte, mul_sub, sum_sub_distrib] at cycle ⊢
    linarith
  let z := fun _ : S => ∑ s, μ s * x s
  have hz (s : S) : z s ∈ Icc 0 H := mean_mem nn one hx
  have eq : ∑ s, μ s * x s = ∑ s, μ s * z s := by simp [z, ← sum_mul, one]
  have e := le_antisymm (order x z hx hz eq) (order z x hz hx eq.symm)
  simpa only [z, ← sum_mul, one, one_mul] using e

-- A price equal to the lower type's value gain lets that type buy H.
-- If the higher type values H no more, it can truthfully choose zero.
private theorem MeanTest.strict (h : MeanTest H v) (pos : 0 < H) :
    StrictMono (slope H v) := by
  classical
  intro i j ij
  apply (div_lt_div_iff_of_pos_right pos).mpr
  by_contra! bad
  let b := v i H - v i 0
  let buys (t : T) : Prop := t = i ∨ b < v t H - v t 0
  let X : T → Unit → ℝ := fun t _ => if buys t then H else 0
  let P : T → Unit → ℝ := fun t _ => if buys t then b else 0
  have truthful : Bayesian (fun _ => 1) (gross v X) P := by
    intro t r
    simp only [Fintype.sum_unique, one_mul, gross, X, P]
    by_cases ht : buys t
    · have ge : b ≤ v t H - v t 0 := by
        rcases ht with rfl | lt
        · exact le_rfl
        exact lt.le
      by_cases hr : buys r <;> simp [ht, hr]
      linarith
    have le : v t H - v t 0 ≤ b := le_of_not_gt fun lt => ht (.inr lt)
    by_cases hr : buys r <;> simp [ht, hr]
    linarith
  have bounds (t : T) (s : Unit) : X t s ∈ Icc 0 H := by
    by_cases ht : buys t <;> simp [X, ht, pos.le]
  have mono := (h Unit (fun _ => 1) X (by simp) (by simp) bounds).mp ⟨P, truthful⟩
  have hi : buys i := .inl rfl
  have hj : ¬ buys j := not_or.mpr ⟨ij.ne.symm, not_lt.mpr bad⟩
  exact pos.not_ge (by simpa [mean, X, hi, hj] using mono ij.le)

/-- With ordered types and affine value gaps of strictly positive slope between higher and lower types, every finite menu on the interval under a common probability law has its raw mean as a valid index. -/
theorem AffineGaps.indexed (h : AffineGaps H v) (one : ∑ s, μ s = 1)
    {X : T → S → ℝ} (hx : ∀ t s, X t s ∈ Icc 0 H) :
    Indexed (interim μ (gross v X)) (mean μ id X) := by
  let U := interim μ (gross v X)
  let m := mean μ id X
  refine ⟨fun t y => slope H v t * y + v t 0,
    fun r => U r r - (slope H v r * m r + v r 0), ?_, ?_⟩
  · intro i j ij x y xy
    linarith [linear_increasing (h.1 ij) xy]
  intro t r
  have e : U t r - U r r = (slope H v t - slope H v r) * m r + (v t 0 - v r 0) := by
    calc
      _ = ∑ s, μ s * (v t (X r s) - v r (X r s)) := by
        simp only [U, interim, gross, mul_sub, sum_sub_distrib]
      _ = ∑ s, μ s * ((slope H v t - slope H v r) * X r s + (v t 0 - v r 0)) :=
        sum_congr rfl fun s _ => congrArg (μ s * ·) (h.2 r t _ (hx r s))
      _ = _ := mean_affine one (X r) _ _
  change U t r = slope H v t * m r + v t 0 + _
  linarith

/-- For ordered private types maximizing expected value minus payment under common state
probabilities, nondecreasing mean quantities characterize when unrestricted contingent charges can
make honesty optimal for every menu of finite lotteries on [0,H] with H > 0 exactly when each higher
type’s extra value over each lower type is a straight-line function of quantity with positive slope. -/
theorem meanTest_iff (pos : 0 < H) (v : T → ℝ → ℝ) : MeanTest H v ↔ AffineGaps H v := by
  constructor
  · intro h
    refine ⟨h.strict pos, ?_⟩
    intro i j z hz
    rw [(preservesMeans_iff pos _).mp (h.gaps i j) z hz]
    unfold slope
    ring
  intro h S _ μ X nn one hx
  exact (h.indexed one hx).bayesian_iff nn one

/-- For quantities in [0,H] with H positive and linear coefficients strictly increasing in type, adding q² to every value preserves the implementation test even though no individual value preserves means. -/
theorem shared_square (pos : 0 < H) {θ : T → ℝ} (hθ : StrictMono θ) :
    MeanTest H (fun t q => θ t * q + q ^ 2) ∧
    ∀ t, ¬ PreservesMeans H (fun q => θ t * q + q ^ 2) := by
  constructor
  · intro S _ μ X nn one _
    simpa only [id_eq, add_zero] using
      (indexed_transform μ hθ id (fun q : ℝ => q ^ 2) (fun _ => 0) X).bayesian_iff nn one
  intro t h
  have e := (preservesMeans_iff pos _).mp h (H/2) (show H/2 ∈ Icc 0 H from
    ⟨by linarith, by linarith⟩)
  have half (a : ℝ) : a / H * (H/2) = a/2 := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ pos.ne']
  rw [half] at e
  nlinarith [sq_pos_of_pos pos]

end
end Vohra.LotteryValues
