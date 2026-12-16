module

public import Vohra.SignalBoundary.Binary
public import Vohra.IC.Crossing

@[expose] public section

/-! The closed unit square separates the effects of dimension, sign,
the presence of a boundary, and the handling of ties. All coefficients
in these examples are positive. -/

namespace Vohra.SignalBoundary.Square
open IC.Interdependent Function Set
noncomputable section

abbrev Signal := ↥(Icc (0 : Fin 2 → ℝ) 1)

def vector : Signal → Fin 2 → ℝ := Subtype.val
def low : Signal := ⟨0, le_rfl, zero_le_one⟩
def high : Signal := ⟨1, zero_le_one, le_rfl⟩
def middle : Signal := ⟨fun _ => 1/2, by
  constructor <;> intro k <;> norm_num⟩
local instance : Nonempty Signal := ⟨low⟩

/-- The midpoint lies in the ordinary two-dimensional interior of the unit square. -/
theorem midpoint : vector middle ∈ interior (range vector) := by
  unfold vector
  rw [Subtype.range_coe, mem_interior_iff_mem_nhds]
  refine Metric.mem_nhds_iff.mpr ⟨1/2, by norm_num, ?_⟩
  intro z hz
  have dist := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1/2)).mp (Metric.mem_ball.mp hz)
  constructor <;> intro k <;> have h := dist k <;>
    norm_num [Real.dist_eq, abs_lt, middle] at h ⊢ <;> linarith

/-- Matching nonzero advantage vectors give both bidders a genuine boundary
against the midpoint signal. -/
theorem common_cut {a : Weights (Fin 2)} (i : Bool)
    (ne : advantage a i ≠ 0) (eq : advantage a i = advantage a (!i)) :
    Boundary a vector i := by
  exact ⟨ne, middle, vector middle, midpoint, by unfold score; rw [eq]⟩

/-- Extending the four binary signals to the whole unit square with the very same
values makes truthful efficient allocation impossible under every tie rule. -/
theorem same_weights_impossible :
    (∀ i, Boundary Binary.weights vector i) ∧
    ∀ w, Highest (value Binary.weights vector) w →
      ¬ ∃ p, EPIC (utility (value Binary.weights vector)) (award w) p := by
  have cut (i : Bool) : Boundary Binary.weights vector i :=
    common_cut i (by rw [(Binary.nonparallel.2 i).2.1]; intro h; norm_num at h)
      (by rw [(Binary.nonparallel.2 i).2.1, (Binary.nonparallel.2 (!i)).2.1])
  refine ⟨cut, fun w hw ep => ?_⟩
  obtain ⟨c, _, eq⟩ := necessary hw ep (cut false)
  exact (Binary.nonparallel.2 false).2.2 ⟨c, eq⟩

def symmetric (own other : ℝ) : Weights (Fin 2) :=
  fun i j => if i = j then ![own, own] else ![other, other]

/-- Distinct own and cross coefficients on the sum of the two coordinates
give both bidders a boundary at the midpoint. -/
theorem symmetric_cut {p q : ℝ} (ne : p ≠ q) (i : Bool) :
    Boundary (symmetric p q) vector i := by
  apply common_cut
  · intro eq
    have h := congrFun eq 0
    simp [advantage, symmetric, sub_eq_zero, ne] at h
  · simp [advantage, symmetric]

/-- With own coefficient two and cross coefficient one on both coordinates,
either bidder can win strictly and every efficient rule is truthful at three times
the rival's coordinate sum for the winner and zero for the loser. -/
theorem aligned_square :
    let a := symmetric 2 1
    (∀ i, Boundary a vector i) ∧ Highest (value a vector) (priority (value a vector)) ∧
    ∀ w, Highest (value a vector) w →
      (∀ i, ∃ r, w r = i) ∧
      EPIC (utility (value a vector)) (award w)
        (charge w (fun _ t => 3 * (vector t 0 + vector t 1))) := by
  intro a
  have cut (i : Bool) : Boundary a vector i := symmetric_cut (by norm_num) i
  refine ⟨cut, priority_highest _, fun w hw => ⟨?_, ?_⟩⟩
  · intro i
    obtain ⟨y, s, _, _, hi⟩ := (cut i).crosses
    refine ⟨update (fun _ => y) i s, ?_⟩
    by_contra lose
    exact hi.not_ge ((efficient_scores hw i (fun _ => y) s).2 lose)
  · have eq : criticalPrice a vector (fun _ => 2) =
        fun _ t => 3 * (vector t 0 + vector t 1) := by
      funext i t
      simp only [criticalPrice, score, Matrix.vec2_dotProduct]
      simp [advantage, a, symmetric]
      ring
    rw [← eq]
    apply aligned_prices hw (fun _ => by norm_num)
    intro i
    funext k
    fin_cases k <;> norm_num [a, advantage, symmetric]

/-- With own coefficient one and cross coefficient two on both coordinates,
the vectors are parallel with the wrong sign and no efficient tie rule is implementable. -/
theorem wrong_sign :
    let a := symmetric 1 2
    (∀ i, Boundary a vector i ∧ a i i = (-1 : ℝ) • advantage a i) ∧
    ∀ w, Highest (value a vector) w →
      ¬ ∃ p, EPIC (utility (value a vector)) (award w) p := by
  intro a
  have cut (i : Bool) : Boundary a vector i := symmetric_cut (by norm_num) i
  refine ⟨fun i => ⟨cut i, ?_⟩, fun w hw ep => ?_⟩
  · funext k
    fin_cases k <;> norm_num [a, advantage, symmetric]
  · obtain ⟨c, hc, eq⟩ := necessary hw ep (cut false)
    have h := congrFun eq 0
    norm_num [a, advantage, symmetric] at h
    linarith

end
end Vohra.SignalBoundary.Square
