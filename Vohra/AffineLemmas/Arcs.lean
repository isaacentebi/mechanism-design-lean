module

public import Vohra.AffineLemmas.Geometry
public import Mathlib.Data.EReal.Operations

@[expose] public section

/-! Pages 55–58. The infimum of a nonempty set of weighted gaps can be
minus infinity. We use extended reals until the real arc costs in the
outcome network have been justified. -/

namespace Vohra.Roberts
open IC Network Quiver Set
open scoped Pointwise
attribute [local instance] Network.complete
noncomputable section

variable {I T A : Type} [Fintype I] {v : I → T → A → ℝ} {g : (I → T) → A}
    {w q x : I → ℝ} {a b c d : A}

/-- The book's length on the arc from a to b, including unbounded infima. -/
def arcInf (v : I → T → A → ℝ) (g : (I → T) → A) (w : I → ℝ) (a b : A) : EReal :=
  sInf (Real.toEReal '' (dotProduct w '' U v g a b))

/-- For finitely many agents, any real weights, private values and choice rule, the
differences in weighted total value between b and a when b wins are exactly the weighted sums
of individual differences at those profiles. -/
theorem weighted_differences (v : I → T → A → ℝ) (g : (I → T) → A) (w : I → ℝ) (a b : A) :
    differences (aggregate v w) g a b = dotProduct w '' U v g a b := by
  have eq (r : I → T) : w ⬝ᵥ gap v r b a = aggregate v w r b - aggregate v w r a := by
    simp only [dotProduct, gap, mul_sub, Finset.sum_sub_distrib, aggregate]
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ⟨r, hr, rfl⟩, eq r⟩
  rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  exact ⟨r, hr, (eq r).symm⟩

theorem arcInf_le (hx : x ∈ U v g a b) : arcInf v g w a b ≤ ↑(w ⬝ᵥ x) :=
  sInf_le ⟨_, ⟨x, hx, rfl⟩, rfl⟩

theorem le_arcInf_iff {z : ℝ} :
    ↑z ≤ arcInf v g w a b ↔ z ∈ lowerBounds (dotProduct w '' U v g a b) := by
  constructor
  · rintro le _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (le.trans (arcInf_le hx))
  intro bound
  apply le_sInf
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (bound ht)

variable [DecidableEq I]

/-- If finitely many agents can report arbitrary value differences, every outcome can win
and swapping one agent’s outcomes across two own reports never raises combined value, every
arc from an outcome to itself has length zero under any real agent weights. -/
theorem Rule.arcInf_self (h : Rule v g) (w : I → ℝ) (a : A) : arcInf v g w a a = 0 := by
  simp [arcInf, h.U_self]

theorem Rule.arcInf_ne_top (h : Rule v g) (w : I → ℝ) (a b : A) : arcInf v g w a b ≠ ⊤ := by
  obtain ⟨x, hx⟩ := h.U_nonempty a b
  exact ((arcInf_le (w := w) hx).trans_lt (EReal.coe_lt_top _)).ne

theorem Rule.arcInf_glb (h : Rule v g) (fin : arcInf v g w a b ≠ ⊥) :
    IsGLB (dotProduct w '' U v g a b) (arcInf v g w a b).toReal := by
  have eq := EReal.coe_toReal (h.arcInf_ne_top w a b) fin
  refine ⟨le_arcInf_iff.mp eq.le, fun _ lower => ?_⟩
  exact EReal.coe_le_coe_iff.mp ((le_arcInf_iff.mpr lower).trans eq.ge)

/-- If finitely many agents can report arbitrary value differences, every outcome can win
and swapping one agent’s outcomes across two own reports never raises combined value, the
arc from a to b has length above minus infinity exactly when the weighted advantages of b
over a when b wins are bounded below. -/
theorem Rule.arcInf_finite_iff (h : Rule v g) :
    arcInf v g w a b ≠ ⊥ ↔ BddBelow (differences (aggregate v w) g a b) := by
  rw [weighted_differences]
  refine ⟨fun fin => ⟨_, (h.arcInf_glb fin).1⟩, ?_⟩
  rintro ⟨z, lower⟩
  exact ((EReal.bot_lt_coe z).trans_le (le_arcInf_iff.mpr lower)).ne'

/-- If finitely many agents can report arbitrary value differences, every outcome can win
and swapping one agent’s outcomes across two own reports never raises combined value,
whenever the advantages of b over a when b wins are bounded below under given real weights,
the extended arc length equals their ordinary real infimum. -/
theorem Rule.arcInf_real (h : Rule v g) (bd : BddBelow (differences (aggregate v w) g a b)) :
    arcInf v g w a b = ↑(outcomeArc (aggregate v w) g a b) := by
  have fin := h.arcInf_finite_iff.mpr bd
  rw [weighted_differences] at bd
  have eq := (isGLB_csInf ((h.U_nonempty a b).image (dotProduct w)) bd).unique (h.arcInf_glb fin)
  rw [outcomeArc, weighted_differences, eq, EReal.coe_toReal (h.arcInf_ne_top w a b) fin]

/-- For finitely many agents with unrestricted differences, an onto rule
satisfying unilateral two-cycle inequalities and feasible weights, finite
arc lengths obey the triangle inequality between distinct endpoints. -/
theorem Rule.arc_triangle (h : Rule v g) (hw : Feasible w) (ac : a ≠ c)
    (bd : BddBelow (differences (aggregate v w) g a c)) (b : A) :
    outcomeArc (aggregate v w) g a c ≤
      outcomeArc (aggregate v w) g a b + outcomeArc (aggregate v w) g b c := by
  rw [weighted_differences] at bd
  simp only [outcomeArc, weighted_differences]
  rw [← sub_le_iff_le_add]
  apply le_csInf ((h.U_nonempty a b).image (dotProduct w))
  rintro _ ⟨x, hx, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf ((h.U_nonempty b c).image (dotProduct w))
  rintro _ ⟨y, hy, rfl⟩
  rw [sub_le_iff_le_add']
  apply le_of_forall_pos_le_add
  intro ε pos
  have le := csInf_le bd (mem_image_of_mem (dotProduct w) (h.chain_U ac hx hy pos))
  rwa [dotProduct_add, dotProduct_add, hw.dot_const] at le

/-- If finitely many agents can each report any private value vector up to a constant, every outcome
can win, no two types of one agent gain combined value by swapping outcomes with other reports fixed
and nonnegative agent weights sum to one, all two-arc round trips cost at least zero exactly when
arc costs are finite and all finite cycles cost at least zero, where each arc costs the infimum of
its destination’s weighted advantage when it wins, possibly −∞ (Lemma 4.2.20). -/
theorem Rule.pairs_iff (h : Rule v g) (hw : Feasible w) :
    (∀ a b, 0 ≤ arcInf v g w a b + arcInf v g w b a) ↔
      (∀ a b, BddBelow (differences (aggregate v w) g a b)) ∧
      NoNegative (outcomeArc (aggregate v w) g) := by
  constructor
  · intro pairs
    have bd (a b : A) : BddBelow (differences (aggregate v w) g a b) := by
      apply h.arcInf_finite_iff.mp
      intro bot
      have nn := pairs a b
      rw [bot, EReal.bot_add] at nn
      exact EReal.bot_lt_zero.not_ge nn
    refine ⟨bd, ?_⟩
    intro a p
    have pot : Potential (outcomeArc (aggregate v w) g)
        (outcomeArc (aggregate v w) g a) := by
      intro b c _
      rw [sub_le_iff_le_add']
      rcases eq_or_ne a c with rfl | ac
      · have nn := pairs a b
        rw [h.arcInf_real (bd a b), h.arcInf_real (bd b a), ← EReal.coe_add,
          EReal.coe_nonneg] at nn
        simpa [outcomeArc, weighted_differences, h.U_self] using nn
      exact h.arc_triangle hw ac (bd a c) b
    exact pot.noNegative a p
  rintro ⟨bd, nn⟩ a b
  rw [h.arcInf_real (bd a b), h.arcInf_real (bd b a), ← EReal.coe_add, EReal.coe_nonneg]
  have walk := nn a ((show a ⟶ b from ()).toPath.cons (show b ⟶ a from ()))
  rwa [cost_cons, cost_edge] at walk

/-- For finitely many agents, unrestricted differences and an onto rule
satisfying unilateral two-cycle inequalities, a pair's infima have a negative
sum exactly when some attainable round trip has negative weighted value,
even for unbounded arcs. -/
theorem Rule.negative_iff_sum (h : Rule v g) (w : I → ℝ) (a b : A) :
    arcInf v g w a b + arcInf v g w b a < 0 ↔
      ∃ z ∈ U v g a b + U v g b a, w ⬝ᵥ z < 0 := by
  constructor
  · intro neg
    by_contra! nn
    have lower (x : I → ℝ) (hx : x ∈ U v g a b) :
        ↑(-(w ⬝ᵥ x)) ≤ arcInf v g w b a := by
      apply le_arcInf_iff.mpr
      rintro _ ⟨y, hy, rfl⟩
      have k := nn _ (Set.add_mem_add hx hy)
      rw [dotProduct_add] at k
      linarith
    obtain ⟨x, hx⟩ := h.U_nonempty a b
    have fin := ((EReal.bot_lt_coe _).trans_le (lower x hx)).ne'
    have eq := EReal.coe_toReal (h.arcInf_ne_top w b a) fin
    have back : ↑(-(arcInf v g w b a).toReal) ≤ arcInf v g w a b := by
      apply le_arcInf_iff.mpr
      rintro _ ⟨y, hy, rfl⟩
      have le := EReal.coe_le_coe_iff.mp ((lower y hy).trans eq.ge)
      linarith
    have le := add_le_add back eq.le
    rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero] at le
    exact neg.not_ge le
  rintro ⟨z, mem, neg⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp mem
  apply lt_of_le_of_lt (add_le_add (arcInf_le hx) (arcInf_le hy))
  rwa [← EReal.coe_add, ← dotProduct_add, EReal.coe_neg']

/-- For finitely many agents, unrestricted differences, an onto rule
satisfying unilateral two-cycle inequalities and feasible weights, a
distinct pair has negative total length exactly when its interior of
round trips contains a point of negative weighted value. -/
theorem Rule.negative_iff_interior (h : Rule v g) (hw : Feasible w) (ab : a ≠ b) :
    arcInf v g w a b + arcInf v g w b a < 0 ↔
      ∃ z ∈ interior (U v g a b + U v g b a), w ⬝ᵥ z < 0 := by
  rw [h.negative_iff_sum]
  constructor
  · rintro ⟨z, mem, neg⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp mem
    obtain ⟨ε, pos, small⟩ := exists_between (neg_pos.mpr neg)
    refine ⟨x + y + ε • (1 : I → ℝ), ?_, ?_⟩
    · apply mem_interior_iff_mem_nhds.mpr
      refine Metric.mem_nhds_iff.mpr ⟨ε, pos, ?_⟩
      intro t ht
      refine Set.mem_add.mpr ⟨x, hx, t - x, h.U_upper ab.symm ?_ hy, add_sub_cancel _ _⟩
      intro i
      have bound := (dist_pi_lt_iff pos).mp (Metric.mem_ball.mp ht) i
      simp only [Real.dist_eq, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one, abs_lt] at bound
      rw [Pi.sub_apply]
      linarith
    rw [dotProduct_add, hw.dot_const]
    linarith
  rintro ⟨z, hz, neg⟩
  exact ⟨z, interior_subset hz, neg⟩

private theorem Feasible.two_values (hw : Feasible w) (hq : Feasible q) (ne : q ≠ w)
    (r s : ℝ) : ∃ x, w ⬝ᵥ x = r ∧ q ⬝ᵥ x = s := by
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬∀ i, q i = w i from fun e => ne (funext e))
  -- Move along a direction of zero w-value and nonzero q-value.
  refine ⟨r • (1 : I → ℝ) + ((s - r) / (q i - w i)) • (Pi.single i 1 - w i • 1), ?_, ?_⟩
  · rw [dotProduct_add, hw.dot_const, dotProduct_smul, dotProduct_sub, dotProduct_single,
      hw.dot_const, mul_one, sub_self, smul_zero, add_zero]
  rw [dotProduct_add, hq.dot_const, dotProduct_smul, dotProduct_sub, dotProduct_single,
    hq.dot_const, mul_one, smul_eq_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
  ring

variable [Nonempty I]

/-- For a finite nonempty set of agents, at least three outcomes, unrestricted
differences and an onto rule satisfying unilateral two-cycle inequalities, one
feasible vector gives exactly the heights as arc lengths and every other
feasible vector gives minus infinity on every arc between distinct outcomes. -/
theorem Rule.arc_dichotomy (h : Rule v g) (three : Arrow.Three A) :
    ∃ w, Feasible w ∧ (∀ a b, arcInf v g w a b = ↑(height v g a b)) ∧
      ∀ q, Feasible q → q ≠ w → ∀ a b, a ≠ b → arcInf v g q a b = ⊥ := by
  obtain ⟨w, hw, cut⟩ := h.support three
  refine ⟨w, hw, ?_, ?_⟩
  · intro a b
    rcases eq_or_ne a b with rfl | ab
    · rw [h.arcInf_self, h.height_self, EReal.coe_zero]
    have lower : ↑(height v g a b) ≤ arcInf v g w a b := by
      apply le_arcInf_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact (cut a b ab).bound hx
    have fin := ((EReal.bot_lt_coe _).trans_le lower).ne'
    apply le_antisymm _ lower
    rw [← EReal.coe_toReal (h.arcInf_ne_top w a b) fin, EReal.coe_le_coe_iff]
    apply le_of_forall_pos_le_add
    intro ε pos
    have hx := h.above_height ab (lt_add_of_pos_right (height v g a b) pos)
    have le := (h.arcInf_glb fin).1 (mem_image_of_mem (dotProduct w) hx)
    rwa [hw.dot_const] at le
  · intro q hq ne a b ab
    apply (EReal.eq_bot_iff_forall_lt _).mpr
    intro t
    obtain ⟨x, high, low⟩ := hw.two_values hq ne (height v g a b + 1) (t - 1)
    have hx := (cut a b ab).above (show height v g a b < w ⬝ᵥ x by linarith)
    exact (arcInf_le hx).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- For a finite nonempty group of agents with unrestricted private value differences, at least
three outcomes, every outcome attainable, no gain in combined value from swapping two types’
outcomes for one agent with other reports fixed and nonnegative agent weights summing to one, one
negative round trip forces a negative round trip for every distinct pair if each arc costs the
infimum of its destination’s weighted advantage when it wins, possibly −∞ (Lemma 4.2.23). -/
theorem Rule.negative_pairs (h : Rule v g) (three : Arrow.Three A) (hw : Feasible w)
    (bad : arcInf v g w a b + arcInf v g w b a < 0) (cd : c ≠ d) :
    arcInf v g w c d + arcInf v g w d c < 0 := by
  rcases eq_or_ne a b with rfl | ab
  · simp [h.arcInf_self] at bad
  rw [h.negative_iff_interior hw ab, h.interior_sum_eq three ab cd] at bad
  exact (h.negative_iff_interior hw cd).mpr bad

/-- For a finite nonempty group of agents with unrestricted private value differences, at least
three outcomes, every outcome attainable, no gain in combined value from swapping two types’
outcomes for one agent with other reports fixed and nonnegative agent weights summing to one, if
each arc costs the infimum of its destination’s weighted advantage when it wins and every two-arc
walk to one fixed outcome costs at least zero, all arcs have finite costs and no finite cycle is
negative (Lemma 4.2.20). -/
theorem Rule.fixed_endpoint (h : Rule v g) (three : Arrow.Three A) (hw : Feasible w) (o : A)
    (pairs : ∀ a b, 0 ≤ arcInf v g w a b + arcInf v g w b o) :
    (∀ a b, BddBelow (differences (aggregate v w) g a b)) ∧
    NoNegative (outcomeArc (aggregate v w) g) := by
  apply (h.pairs_iff hw).mp
  intro a b
  by_contra! bad
  obtain ⟨c, oc, _⟩ := three.fresh o o
  exact (h.negative_pairs three hw bad oc).not_ge (pairs o c)

end
end Vohra.Roberts
