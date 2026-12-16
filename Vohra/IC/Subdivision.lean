module

public import Vohra.IC.Polygon
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

/-! A local-to-global argument for zero circulation. Subdivide a triangle
into four at the edge midpoints. Interior edges cancel in opposite pairs.
Only the convex hull of the three vertices needs to be compact. -/

namespace Vohra.IC.Geometry
open Set Metric
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {w : E → E → ℝ}

def LocalTriangles (S : Set E) (w : E → E → ℝ) :=
  ∀ a ∈ S, ∃ U, IsOpen U ∧ a ∈ U ∧ Triangles (S ∩ U) w

private def Small (K : Set E) (w : E → E → ℝ) (r : ℝ) :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dist x y < r → dist y z < r → dist z x < r →
    w x y + w y z + w z x = 0

private theorem half_dist (x y z : E) :
    dist (midpoint ℝ x y) (midpoint ℝ x z) = dist y z / 2 := by
  rw [dist_eq_norm, midpoint_eq_smul_add, midpoint_eq_smul_add, ← smul_sub,
    add_sub_add_left_eq_sub, norm_smul, dist_eq_norm]
  norm_num [invOf_eq_inv]
  ring

private theorem double_radius (hS : Convex ℝ S) (rev : ∀ a ∈ S, ∀ b ∈ S, w a b + w b a = 0)
    (mid : ∀ a ∈ S, ∀ b ∈ S, w a (midpoint ℝ a b) + w (midpoint ℝ a b) b = w a b)
    {r : ℝ} (h : Small S w r) : Small S w (r * 2) := by
  intro a ha b hb c hc ab bc ca
  let x := midpoint ℝ a b
  let y := midpoint ℝ b c
  let z := midpoint ℝ c a
  have hx : x ∈ S := hS.midpoint_mem ha hb
  have hy : y ∈ S := hS.midpoint_mem hb hc
  have hz : z ∈ S := hS.midpoint_mem hc ha
  have split {i j : E} (k : dist i j < r * 2) :
      dist i (midpoint ℝ i j) < r ∧ dist (midpoint ℝ i j) j < r := by
    have l := half_dist i i j
    have u := half_dist j i j
    rw [midpoint_self] at l
    rw [midpoint_self, midpoint_comm j i] at u
    constructor <;> linarith
  obtain ⟨ax, xb⟩ := split ab
  obtain ⟨by', yc⟩ := split bc
  obtain ⟨cz, za⟩ := split ca
  have across (i j k : E) (d : dist k i < r * 2) :
      dist (midpoint ℝ i j) (midpoint ℝ j k) < r := by
    rw [midpoint_comm i j, half_dist, dist_comm i k]
    linarith
  have xy : dist x y < r := across a b c ca
  have yz : dist y z < r := across b c a ab
  have zx : dist z x < r := across c a b bc
  have t₁ := h a ha x hx z hz ax ((dist_comm x z).trans_lt zx) za
  have t₂ := h b hb y hy x hx by' ((dist_comm y x).trans_lt xy) xb
  have t₃ := h c hc z hz y hy cz ((dist_comm z y).trans_lt yz) yc
  have t₄ := h x hx y hy z hz xy yz zx
  have m₁ : w a x + w x b = w a b := mid a ha b hb
  have m₂ : w b y + w y c = w b c := mid b hb c hc
  have m₃ : w c z + w z a = w c a := mid c hc a ha
  linarith only [t₁, t₂, t₃, t₄, m₁, m₂, m₃, rev x hx y hy, rev y hy z hz, rev z hz x hx]

/-- On a convex subset of a normed real space, signed segment costs that
reverse sign and add at midpoints sum to zero around every triangle if
they do so in some neighborhood of each point. -/
theorem LocalTriangles.global (localZero : LocalTriangles S w) (hS : Convex ℝ S)
    (rev : ∀ a ∈ S, ∀ b ∈ S, w a b + w b a = 0)
    (mid : ∀ a ∈ S, ∀ b ∈ S, w a (midpoint ℝ a b) + w (midpoint ℝ a b) b = w a b) :
    Triangles S w := by
  classical
  intro a ha b hb c hc
  let V : Set E := {a, b, c}
  let K := convexHull ℝ V
  have fin : V.Finite := by simp [V]
  have compact : IsCompact K := fin.isCompact_convexHull ℝ
  have sub : K ⊆ S := convexHull_min (by simp [V, insert_subset_iff, ha, hb, hc]) hS
  have inside : V ⊆ K := subset_convexHull ℝ V
  choose U hU using fun x : S => localZero x x.property
  have cover : K ⊆ ⋃ x : S, U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, sub hx⟩, (hU ⟨x, sub hx⟩).2.1⟩
  obtain ⟨δ, pos, num⟩ := lebesgue_number_lemma_of_metric compact (fun x => (hU x).1) cover
  have base : Small K w δ := by
    intro x hx y hy z hz xy _ zx
    obtain ⟨i, hi⟩ := num x hx
    exact (hU i).2.2 x ⟨sub hx, hi (mem_ball_self pos)⟩
      y ⟨sub hy, hi (mem_ball.mpr ((dist_comm y x).trans_lt xy))⟩ z ⟨sub hz, hi (mem_ball.mpr zx)⟩
  have all (n : ℕ) : Small K w (2^n * δ) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ, mul_right_comm]
      exact double_radius (convex_convexHull ℝ V) (fun x hx y hy => rev x (sub hx) y (sub hy))
        (fun x hx y hy => mid x (sub hx) y (sub hy)) ih
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt
    (max (dist a b) (max (dist b c) (dist c a)) / δ) (by norm_num : (1:ℝ) < 2)
  have size := (div_lt_iff₀ pos).mp large
  rw [max_lt_iff, max_lt_iff] at size
  exact all n a (inside (by simp [V])) b (inside (by simp [V])) c (inside (by simp [V]))
    size.1 size.2.1 size.2.2

end
end Vohra.IC.Geometry
