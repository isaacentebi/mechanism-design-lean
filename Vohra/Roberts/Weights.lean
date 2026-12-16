module

public import Vohra.Roberts.Threshold
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

namespace Vohra.Roberts
open Function Finset
noncomputable section

variable {I T A : Type}

/-- The reduction of a comparison threshold relative to zero advantage. -/
def score (v : I → T → A → ℝ) (g : (I → T) → A) (a b : A) (x : I → ℝ) :=
  threshold v g a b 0 - threshold v g a b x

variable [Fintype I] [DecidableEq I] {v : I → T → A → ℝ} {g : (I → T) → A}
    {a b c d : A}

theorem Rule.right (h : Rule v g) (ab : a ≠ b) (ac : a ≠ c) :
    score v g a b = score v g a c := by
  by_cases bc : b = c
  · rw [bc]
  funext x
  have k := h.add ab bc ac x 0
  have l := h.add ab bc ac 0 0
  rw [add_zero] at k l
  unfold score
  linarith

theorem Rule.left (h : Rule v g) (ab : a ≠ b) (cb : c ≠ b) :
    score v g a b = score v g c b := by
  by_cases ca : c = a
  · rw [ca]
  funext x
  have k := h.add ca ab cb 0 x
  have l := h.add ca ab cb 0 0
  rw [zero_add] at k l
  unfold score
  linarith

theorem Rule.same_score (h : Rule v g) (three : Arrow.Three A) (ab : a ≠ b) (cd : c ≠ d) :
    score v g a b = score v g c d := by
  by_cases cb : c = b
  · obtain ⟨z, az, cz⟩ := three.fresh a c
    exact (h.right ab az).trans ((h.left az cz).trans (h.right cz cd))
  exact (h.left ab cb).trans (h.right cb cd)

def Rule.total (h : Rule v g) (three : Arrow.Three A) (ab : a ≠ b) : (I → ℝ) →+ ℝ where
  toFun := score v g a b
  map_zero' := sub_self _
  map_add' x y := by
    obtain ⟨c, ac, bc⟩ := three.fresh a b
    have e : score v g a c (x + y) = score v g a b x + score v g b c y := by
      have k := h.add ab bc ac 0 0
      rw [add_zero] at k
      unfold score
      rw [h.add ab bc ac]
      linarith
    rwa [← h.same_score three ab ac, ← h.same_score three ab bc] at e

theorem Rule.mono (h : Rule v g) (three : Arrow.Three A) (ab : a ≠ b) :
    Monotone (h.total three ab) :=
  fun _ _ le => sub_le_sub le_rfl (h.antitone ab le)

theorem Rule.constant (h : Rule v g) (three : Arrow.Three A) (ab : a ≠ b) (c : ℝ) :
    h.total three ab (fun _ => c) = c := by
  have k := h.shift ab 0 c
  simp only [Pi.zero_apply, zero_add] at k
  change score v g a b _ = _
  rw [score, k]
  ring

/-- A monotone additive total preserving constant vectors is a convex
combination of the coordinates on any finite real product. -/
theorem weighted (f : (I → ℝ) →+ ℝ) (mono : Monotone f)
    (norm : ∀ c : ℝ, f (fun _ => c) = c) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ x, f x = ∑ i, w i * x i := by
  have le (x y : I → ℝ) : f x - f y ≤ dist x y := by
    rw [← map_sub]
    apply le_trans _ (norm (dist x y)).le
    apply mono
    intro i
    have k := dist_le_pi_dist x y i
    rw [Real.dist_eq] at k
    exact (le_abs_self _).trans k
  have cont : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro x ε pos
    refine ⟨ε, pos, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have e := le x y
    have k := le y x
    rw [dist_comm x y] at e
    constructor <;> linarith
  let basis (i j : I) := if i = j then (1:ℝ) else 0
  have expansion (x : I → ℝ) : ∑ i, x i • basis i = x := by
    funext j
    simp [Finset.sum_apply, basis]
  have eval (x : I → ℝ) : f x = ∑ i, f (basis i) * x i := by
    calc
      _ = f (∑ i, x i • basis i) := (congrArg f (expansion x)).symm
      _ = _ := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [map_real_smul f cont, smul_eq_mul, mul_comm]
  refine ⟨fun i => f (basis i), ?_, ?_, eval⟩
  · intro i
    rw [← map_zero f]
    apply mono
    intro j
    unfold basis
    split <;> simp
  · simpa [norm] using (eval fun _ => 1).symm

/-- A common set of nonnegative weights summing to one describes how every
pair's threshold changes with the vector of individual advantages. -/
theorem Rule.weights (h : Rule v g) (three : Arrow.Three A) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ a b, a ≠ b → ∀ x, score v g a b x = ∑ i, w i * x i := by
  obtain ⟨a, b, _, ab, _, _⟩ := id three
  obtain ⟨w, hw, one, eq⟩ := weighted (h.total three ab) (h.mono three ab) (h.constant three ab)
  refine ⟨w, hw, one, ?_⟩
  intro c d cd x
  rw [← h.same_score three ab cd]
  exact eq x

end
end Vohra.Roberts
