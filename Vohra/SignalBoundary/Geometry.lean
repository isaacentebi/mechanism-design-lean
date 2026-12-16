module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Section 4.5, pages 76–77. The two comparisons in print concern a win
and a loss at one fixed rival report. An interior cut through the signal
set supplies such a pair in every direction of strictly increasing lead. -/

namespace Vohra.SignalBoundary
open Set Filter Topology
noncomputable section

variable {D S : Type} [Fintype D] {a d z : D → ℝ} {x : S → D → ℝ} {b : ℝ}

/-- The own-value vector is a nonnegative multiple of the advantage vector. -/
def Aligned (a d : D → ℝ) : Prop := ∃ c : ℝ, 0 ≤ c ∧ a = c • d

omit [Fintype D] in
/-- For a nonzero own-value vector the multiplier in the alignment condition is positive. -/
theorem Aligned.positive (h : Aligned a d) (ne : a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ a = c • d := by
  obtain ⟨c, hc, eq⟩ := h
  rcases hc.eq_or_lt with e | pos
  · exact (ne (by simpa [← e] using eq)).elim
  · exact ⟨c, pos, eq⟩

/-- A nonzero vector has a direction in which its dot product is one. -/
theorem unit_direction (hd : d ≠ 0) : ∃ u, d ⬝ᵥ u = 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  exact ⟨Pi.single j (d j)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ hj]⟩

/-- A linear value that never falls in any direction of strictly increasing nonconstant
advantage is exactly a nonnegative multiple of that advantage. -/
theorem increasing_directions_iff (hd : d ≠ 0) :
    (∀ v, 0 < d ⬝ᵥ v → 0 ≤ a ⬝ᵥ v) ↔ Aligned a d := by
  classical
  constructor
  · intro order
    obtain ⟨u, hu⟩ := unit_direction hd
    have ker (v : D → ℝ) (hv : d ⬝ᵥ v = 0) : a ⬝ᵥ v = 0 := by
      by_contra ne
      have h := order (u - ((a ⬝ᵥ u + 1) / (a ⬝ᵥ v)) • v) (by
        simp [dotProduct_sub, dotProduct_smul, hv, hu])
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ne] at h
      linarith
    refine ⟨a ⬝ᵥ u, order u (by rw [hu]; exact zero_lt_one), ?_⟩
    funext j
    have h := ker (Pi.single j 1 - d j • u) (by
      simp [dotProduct_sub, dotProduct_single, dotProduct_smul, hu])
    simpa [dotProduct_sub, dotProduct_single, dotProduct_smul, sub_eq_zero, mul_comm] using h
  · rintro ⟨c, hc, rfl⟩ v hv
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_nonneg hc hv.le

/-- On the whole vector space the book’s implication between weak comparisons holds
exactly for a nonnegative multiple, including when the advantage vector vanishes. -/
theorem all_pairs_iff :
    (∀ s t, d ⬝ᵥ t ≤ d ⬝ᵥ s → a ⬝ᵥ t ≤ a ⬝ᵥ s) ↔ Aligned a d := by
  classical
  constructor
  · intro h
    by_cases hd : d = 0
    · refine ⟨0, le_rfl, ?_⟩
      funext j
      have eq := le_antisymm (h 0 (Pi.single j 1) (by simp [hd]))
        (h (Pi.single j 1) 0 (by simp [hd]))
      simpa [dotProduct_single] using eq
    apply (increasing_directions_iff hd).mp
    intro v hv
    simpa using h v 0 (by simpa using hv.le)
  · rintro ⟨c, hc, rfl⟩ s t le
    simp only [smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left le hc

/-- At an interior threshold every direction increasing the lead is a positive rescaling
of the difference between a strict winner and a strict loser. -/
theorem across_interior (hz : z ∈ interior (range x)) (cut : d ⬝ᵥ z = b)
    {v : D → ℝ} (hv : 0 < d ⬝ᵥ v) :
    ∃ (s t : S) (k : ℝ), d ⬝ᵥ x t < b ∧ b < d ⬝ᵥ x s ∧ 0 < k ∧ x s - x t = k • v := by
  have move (w : D → ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, z + ε • w ∈ range x := by
    have cont : Continuous (fun ε : ℝ => z + ε • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have lim : Tendsto (fun ε : ℝ => z + ε • w) (𝓝[>] 0) (𝓝 z) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using cont.tendsto 0)
    exact lim.eventually (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨ε, hε, ⟨s, hs⟩, ⟨t, ht⟩⟩ :=
    (eventually_mem_nhdsWithin.and ((move v).and (move (-v)))).exists
  have pos : 0 < ε := hε
  refine ⟨s, t, ε + ε, ?_, ?_, add_pos pos pos, ?_⟩
  · rw [ht, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, cut]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg pos (neg_lt_zero.mpr hv))
  · rw [hs, dotProduct_add, dotProduct_smul, smul_eq_mul, cut]
    exact lt_add_of_pos_right _ (mul_pos pos hv)
  · rw [hs, ht, smul_neg, add_sub_add_left_eq_sub, sub_neg_eq_add, add_smul]

/-- At a nonconstant interior threshold, comparing only strict winners to strict losers
already forces and is implied by nonnegative proportionality. -/
theorem strict_pairs_iff (hd : d ≠ 0) (hz : z ∈ interior (range x)) (cut : d ⬝ᵥ z = b) :
    (∀ s t, d ⬝ᵥ x t < b → b < d ⬝ᵥ x s → a ⬝ᵥ x t ≤ a ⬝ᵥ x s) ↔ Aligned a d := by
  constructor
  · intro h
    apply (increasing_directions_iff hd).mp
    intro v hv
    obtain ⟨s, t, k, lt, gt, hk, eq⟩ := across_interior hz cut hv
    have le := sub_nonneg.mpr (h s t lt gt)
    rw [← dotProduct_sub, eq, dotProduct_smul, smul_eq_mul] at le
    exact nonneg_of_mul_nonneg_right le hk
  · exact fun h s t lt gt => all_pairs_iff.mpr h _ _ (lt.trans gt).le

/-- In a convex signal set with nonempty interior, strict advantage on both sides
of a threshold guarantees an interior point exactly at the threshold. -/
theorem interior_cut (conv : Convex ℝ (range x)) (rich : (interior (range x)).Nonempty)
    {s t : S} (lo : d ⬝ᵥ x t < b) (hi : b < d ⬝ᵥ x s) :
    ∃ z ∈ interior (range x), d ⬝ᵥ z = b := by
  obtain ⟨z, hz⟩ := rich
  rcases lt_trichotomy (d ⬝ᵥ z) b with l | e | g
  · obtain ⟨p, q, hp, hq, sum, eq⟩ :=
      Ioo_subset_openSegment (show b ∈ Ioo (d ⬝ᵥ z) (d ⬝ᵥ x s) from ⟨l, hi⟩)
    refine ⟨_, conv.combo_interior_self_mem_interior hz (mem_range_self s) hp hq.le sum, ?_⟩
    rwa [dotProduct_add, dotProduct_smul, dotProduct_smul]
  · exact ⟨z, hz, e⟩
  · obtain ⟨p, q, hp, hq, sum, eq⟩ :=
      Ioo_subset_openSegment (show b ∈ Ioo (d ⬝ᵥ x t) (d ⬝ᵥ z) from ⟨lo, g⟩)
    refine ⟨_, conv.combo_self_interior_mem_interior (mem_range_self t) hz hp.le hq sum, ?_⟩
    rwa [dotProduct_add, dotProduct_smul, dotProduct_smul]

end
end Vohra.SignalBoundary
