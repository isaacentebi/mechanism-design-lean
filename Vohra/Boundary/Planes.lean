module

public import Vohra.Boundary.Corners

@[expose] public section

namespace Vohra.Boundary
open IC IC.Geometry Set Module
noncomputable section

/-- A set of affine dimension at most two misses at least one of
the four linearly independent exceptional corners. -/
theorem misses (D : Set E) (hd : finrank ℝ (vectorSpan ℝ D) ≤ 2) :
    ∃ k : Fin 4, corner k.castSucc ∉ D := by
  by_contra! h
  have ai : AffineIndependent ℝ (fun i : Fin 4 => corner i.castSucc) :=
    ((Pi.linearIndependent_single_one A ℝ).comp _ (Fin.castSucc_injective 4)).affineIndependent
  have sub : range (fun i : Fin 4 => corner i.castSucc) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    exact h i
  have k := Submodule.finrank_mono (vectorSpan_mono ℝ sub)
  have f := ai.finrank_vectorSpan_add_one
  rw [Fintype.card_fin] at f
  omega

def rate (k : Fin 4) (i : A) : ℕ := if i = 4 then 0 else (i.val + 3 - k.val) % 4

private theorem finite_test :
    ∀ (k : Fin 4) (i j : A), i ≠ k.castSucc → j ≠ k.castSucc →
      row i j + rate k i ≤ row i i + rate k j := by decide +kernel

/-- On every subset missing a specified special corner, charging
zero to the default outcome and 0,1,2 in order after the missing
corner makes every report weakly prefer honesty. -/
theorem missing_prices {D : Set E} {k : Fin 4} (miss : corner k.castSucc ∉ D) :
    Obeys D value give (fun t => rate k (give t)) := by
  have avoids {t} (ht : t ∈ D) : give t ≠ k.castSucc := by
    intro e
    have ne : give t ≠ 4 := by rw [e]; exact Fin.castSucc_ne_last k
    apply miss
    rwa [← e, ← actual ne]
  intro t ht s hs
  have le : value t (give s) + (rate k (give t) : ℝ) ≤
      value t (give t) + (rate k (give s) : ℝ) := by
    unfold value
    exact_mod_cast finite_test k (give t) (give s) (avoids ht) (avoids hs)
  linarith

/-- For these private values a truthful price list exists on every
type subset of affine dimension at most two, with no shape restriction. -/
theorem every_plane (D : Set E) (hd : finrank ℝ (vectorSpan ℝ D) ≤ 2) :
    Implementable (restricted D value give) := by
  obtain ⟨k, miss⟩ := misses D hd
  exact implements_iff.mpr ⟨_,missing_prices miss⟩

/-- Four incentive inequalities, one at each of the special corners,
would make charges rise strictly around a closed loop. -/
theorem no_prices : ¬ Implementable (restricted cube value give) := by
  intro h
  obtain ⟨p,hp⟩ := implements_iff.mp h
  have move (i j : A) := hp (corner i) (cube_corner _) (corner j) (cube_corner _)
  have a := move 0 1
  have b := move 1 2
  have c := move 2 3
  have d := move 3 0
  norm_num [value, row] at a b c d
  linarith

/-- For one quasilinear buyer on [0,1]⁵, if the first four unit reports get distinct outcomes worth
2 each and value the next cyclically at 3, all other reports get a fifth outcome and all unlisted
values are zero, private values are convex and every subset of affine dimension at most two admits
truthful prices, yet no real prices work globally (Theorem 4.2.12). -/
theorem plane_counterexample :
    Convex ℝ cube ∧ (∀ j, ConvexOn ℝ cube (fun t => value t j)) ∧
    Function.Surjective (fun t : cube => give t) ∧
    (∀ D ⊆ cube, finrank ℝ (vectorSpan ℝ D) ≤ 2 → Implementable (restricted D value give)) ∧
    ¬Implementable (restricted cube value give) :=
  ⟨convex, value_convex, fun i => ⟨⟨corner i, cube_corner i⟩,given_corner i⟩,
    fun D _ => every_plane D, no_prices⟩

end
end Vohra.Boundary
