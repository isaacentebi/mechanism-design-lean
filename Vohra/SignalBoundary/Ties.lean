module

public import Vohra.SignalBoundary.Square

@[expose] public section

/-! A threshold touching only an edge of the signal set need not
impose alignment. A tie there can still affect truthfulness. -/

namespace Vohra.SignalBoundary.Square
open IC.Interdependent Function
noncomputable section

def edgeWeights (k : ℝ) : Weights (Fin 2) :=
  fun i _ => if i then ![1, 1] else ![1+k, 1]

def secondAtZero (r : Bool → Signal) : Bool :=
  if vector (r false) 0 + vector (r true) 0 = 0 then true else false

/-- At reports (x,y) and (u,w), bidder one's lead is k times x+u, so zero
gives a tie everywhere and positive k gives a tie only when x and u vanish. -/
theorem edge_gap (k : ℝ) (r : Bool → Signal) :
    value (edgeWeights k) vector false r - value (edgeWeights k) vector true r =
      k * (vector (r false) 0 + vector (r true) 0) := by
  simp only [value, Matrix.vec2_dotProduct]
  simp [edgeWeights]
  ring

/-- For nonnegative k neither bidder can switch strictly at a fixed rival signal,
and neither own vector is a scalar multiple of its advantage vector. -/
theorem no_cut {k : ℝ} (hk : 0 ≤ k) (i : Bool) :
    ¬ Crosses (edgeWeights k) vector i ∧
      ¬ ∃ c : ℝ, edgeWeights k i i = c • advantage (edgeWeights k) i := by
  have cmp (s t : Signal) :
      score (edgeWeights k) vector true t ≤ score (edgeWeights k) vector false s := by
    let r : Bool → Signal := fun j => if j then t else s
    have le : 0 ≤ k * (vector (r false) 0 + vector (r true) 0) :=
      mul_nonneg hk (add_nonneg ((r false).property.1 0) ((r true).property.1 0))
    have gap := value_gap (edgeWeights k) vector false r
    simp only [Bool.not_false] at gap
    rw [← edge_gap k r, gap, sub_nonneg] at le
    exact le
  constructor
  · rintro ⟨y, s, t, lo, hi⟩
    cases i
    · exact lo.not_ge (cmp t y)
    · exact hi.not_ge (cmp y s)
  · rintro ⟨c, eq⟩
    have h := congrFun eq 1
    cases i <;> norm_num [edgeWeights, advantage] at h

/-- For nonnegative k, always awarding to bidder one for free is efficient and truthful,
but switching to bidder two when both first coordinates vanish preserves efficiency
and destroys ex-post implementation. -/
theorem tie_matters {k : ℝ} (hk : 0 ≤ k) :
    let v := value (edgeWeights k) vector
    Highest v (fun _ => false) ∧ EPIC (utility v) (award (fun _ => false)) (fun _ _ => 0) ∧
    Highest v secondAtZero ∧ ¬ ∃ p, EPIC (utility v) (award secondAtZero) p := by
  intro v
  have first : Highest v (fun _ => false) := by
    intro r j
    cases j
    · exact le_rfl
    · rw [← sub_nonneg, edge_gap]
      exact mul_nonneg hk (add_nonneg ((r false).property.1 0) ((r true).property.1 0))
  refine ⟨first, fun _ _ _ _ => le_rfl, ?_, ?_⟩
  · intro r j
    unfold secondAtZero
    split
    · rename_i eq
      have h := edge_gap k r
      rw [eq, mul_zero, sub_eq_zero] at h
      cases j
      · exact h.le
      · exact le_rfl
    · exact first r j
  · intro ep
    have h := epic_iff_switches.mp ep true (fun _ => low) low high
      (by simp [secondAtZero, vector, low]) (by norm_num [secondAtZero, vector, low, high])
    rw [Matrix.vec2_dotProduct, Matrix.vec2_dotProduct] at h
    norm_num [edgeWeights, low, high, vector] at h

end
end Vohra.SignalBoundary.Square
