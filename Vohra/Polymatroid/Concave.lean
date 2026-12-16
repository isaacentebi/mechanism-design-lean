module

public import Vohra.Polymatroid.Corners
public import Mathlib.Analysis.Convex.Function

@[expose] public section

/-! Page 126. A concave objective can have an interior optimum.
A greedy linear optimization still evaluates its supporting upper bound. -/

namespace Vohra.Polymatroid
open Finset
noncomputable section

variable {E : Type} [Fintype E] {g : Finset E → ℝ} {U : (E → ℝ) → ℝ} {x : E → ℝ}

def score (c x : E → ℝ) := ∑ i, c i * x i

private theorem supporting_prices (hc : ConcaveOn ℝ Set.univ U) (ct : Continuous U)
    (hx : x ∈ poly g) (best : ∀ y ∈ poly g, U y ≤ U x) :
    ∃ c, (∀ y, U y - score c y ≤ U x - score c x) ∧
      ∀ y ∈ poly g, score c y ≤ score c x := by
  classical
  let A : Set ((E → ℝ) × ℝ) := {z | z.2 < U z.1}
  let B := poly g ×ˢ ({U x} : Set ℝ)
  have convexA : Convex ℝ A := by
    intro y hy z hz a b ha hb one
    change y.2 < U y.1 at hy
    change z.2 < U z.1 at hz
    change a * y.2 + b * z.2 < U (a • y.1 + b • z.1)
    apply lt_of_lt_of_le _ (hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb one)
    change a * y.2 + b * z.2 < a * U y.1 + b * U z.1
    rcases ha.eq_or_lt with e | e
    · rw [← e, zero_add] at one
      simpa [← e, one] using hz
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy e)
      (mul_le_mul_of_nonneg_left hz.le hb)
  have openA : IsOpen A := isOpen_lt continuous_snd (ct.comp continuous_fst)
  have convexB : Convex ℝ B := (convex_poly g).prod (convex_singleton _)
  have disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ⟨y, t⟩ low ⟨hy, ht⟩
    exact (best y hy).not_gt ((show t = U x from ht).symm.trans_lt low)
  obtain ⟨L, b, low, high⟩ := geometric_hahn_banach_open convexA openA convexB disj
  let s := L (0, 1)
  have split (y : E → ℝ) (t : ℝ) : L (y, t) = L (y, 0) + t * s := by
    have e : (y, t) = (y, (0 : ℝ)) + t • ((0 : E → ℝ), (1 : ℝ)) := by ext <;> simp
    rw [e, map_add, map_smul, smul_eq_mul]
  have atX : b ≤ L (x, U x) := high _ ⟨hx, rfl⟩
  have pos : 0 < s := by
    have h := low (x, U x - 1) (show U x - 1 < U x by linarith)
    rw [split] at h atX
    linarith
  have top (y : E → ℝ) : L (y, U y) ≤ b := by
    by_contra! lt
    rw [split] at lt
    have test : (b - L (y, 0)) / s < U y := (div_lt_iff₀ pos).mpr (by linarith)
    have h := low (y, (b - L (y, 0)) / s) test
    rw [split, div_mul_cancel₀ _ pos.ne'] at h
    linarith
  let c (i : E) := -L (Pi.single i 1, 0) / s
  have eval (y : E → ℝ) (t : ℝ) : L (y, t) = (t - score c y) * s := by
    have expand : (y, (0 : ℝ)) = ∑ i, y i • (Pi.single i 1, (0 : ℝ)) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply, mul_ite]
    have eq : L (y, 0) = -(score c y * s) := by
      rw [expand, map_sum, score, sum_mul, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_right_comm (c i) (y i)]
      unfold c
      rw [div_mul_cancel₀ _ pos.ne']
      ring
    rw [split, eq]
    ring
  refine ⟨c, fun y => ?_, fun y hy => ?_⟩
  · have cmp := (top y).trans atX
    rw [eval, eval] at cmp
    exact (mul_le_mul_iff_left₀ pos).mp cmp
  · have cmp := (top x).trans (high (y, U x) ⟨hy, rfl⟩)
    rw [eval, eval] at cmp
    exact (sub_le_sub_iff_left _).mp ((mul_le_mul_iff_left₀ pos).mp cmp)

/-- For a continuous concave objective on the whole finite coordinate space, a feasible vector
maximizes it exactly when some supporting linear objective has the same value there as at its greedy
optimum. -/
theorem concave_greedy_iff [DecidableEq E] (h : IsRank g)
    (hc : ConcaveOn ℝ Set.univ U) (ct : Continuous U) (hx : x ∈ poly g) :
    (∀ y ∈ poly g, U y ≤ U x) ↔
      ∃ (c z : E → ℝ), (∀ y, U y - score c y ≤ U x - score c x) ∧ z ∈ corners g ∧
        (∀ y ∈ poly g, score c y ≤ score c z) ∧ score c z = score c x := by
  constructor
  · intro best
    obtain ⟨c, sup, opt⟩ := supporting_prices hc ct hx best
    obtain ⟨z, corner, mem, win⟩ := greedy_optimum h c
    exact ⟨c, z, sup, corner, win, le_antisymm (opt z mem) (win x hx)⟩
  · rintro ⟨c, z, sup, _, win, eq⟩ y hy
    linarith [sup y, win y hy]

/-- On a finite normalized polymatroid every continuous concave objective on the ambient space
attains its maximum and has a supporting linear bound that is tight there. -/
theorem concave_optimum [DecidableEq E] (h : IsRank g)
    (hc : ConcaveOn ℝ Set.univ U) (ct : Continuous U) :
    ∃ x ∈ poly g, (∀ y ∈ poly g, U y ≤ U x) ∧
      ∃ (c z : E → ℝ), (∀ y, U y - score c y ≤ U x - score c x) ∧ z ∈ corners g ∧
        (∀ y ∈ poly g, score c y ≤ score c z) ∧ score c z = score c x := by
  have compact : IsCompact (poly g) := by
    rw [poly_hull h]
    exact (finite_corners g).isCompact_convexHull ℝ
  obtain ⟨y, _, mem, _⟩ := greedy_optimum h (fun _ => 0)
  obtain ⟨x, hx, best⟩ := compact.exists_isMaxOn ⟨y, mem⟩ ct.continuousOn
  have b : ∀ z ∈ poly g, U z ≤ U x := fun _ hz => best hz
  exact ⟨x, hx, b, (concave_greedy_iff h hc ct hx).mp b⟩

end
end Vohra.Polymatroid
