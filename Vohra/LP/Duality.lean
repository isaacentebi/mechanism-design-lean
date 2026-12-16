module

public import Vohra.LP.Farkas

@[expose] public section

/-! Page 90. The primal and dual have arbitrary finite real coefficients.
Farkas' alternative applied with one extra row proves attainment. -/

namespace Vohra.LP
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {A : I → J → ℝ}
  {b : I → ℝ} {c : J → ℝ} {x : J → ℝ} {y : I → ℝ}

private def augmented (A : I → J → ℝ) (c : J → ℝ) : Option I → J → ℝ
  | none => -c
  | some i => A i

private def limit (b : I → ℝ) (r : ℝ) : Option I → ℝ
  | none => -r
  | some i => b i

omit [Fintype I] in
private theorem augmented_iff (r : ℝ) :
    Primal (augmented A c) (limit b r) x ↔ Primal A b x ∧ r ≤ dot c x := by
  constructor
  · rintro ⟨p, h⟩
    exact ⟨⟨p, fun i => h (some i)⟩, by simpa [augmented, limit, dot, sum_neg_distrib] using h none⟩
  · rintro ⟨⟨p, h⟩, e⟩
    refine ⟨p, ?_⟩
    rintro (_|i)
    · simpa [augmented, limit, dot, sum_neg_distrib] using e
    · exact h i

omit [Fintype J] in
private theorem normalized (w : Option I → ℝ) (hw : Dual (augmented A c) 0 w)
    (pos : 0 < w none) :
    Dual A c (fun i => (w none)⁻¹ * w (some i)) := by
  refine ⟨fun i => mul_nonneg (inv_nonneg.mpr pos.le) (hw.1 _), fun j => ?_⟩
  have cmp := hw.2 j
  rw [Fintype.sum_option] at cmp
  simp only [augmented, Pi.neg_apply, Pi.zero_apply] at cmp
  simp only [mul_assoc, ← mul_sum]
  exact (le_inv_mul_iff₀ pos).mpr (by linarith)

/-- For a feasible finite real maximization problem with linear constraints, some feasible
solution reaches or exceeds a given linear objective target exactly when every feasible dual
cost is at least that target, even if the dual has no feasible solution. -/
theorem target_iff (ok : ∃ x, Primal A b x) (c : J → ℝ) (r : ℝ) :
    (∃ x, Primal A b x ∧ r ≤ dot c x) ↔ ∀ y, Dual A c y → r ≤ dot b y := by
  constructor
  · rintro ⟨x, hx, e⟩ y hy
    exact e.trans (weak hx hy)
  · intro h
    simp_rw [← augmented_iff]
    apply farkas.mpr
    intro w hw
    rw [dot, Fintype.sum_option]
    simp only [limit]
    have k : 0 ≤ w none := hw.1 _
    rcases k.eq_or_lt with z | pos
    · have g : Dual A 0 (fun i => w (some i)) := by
        refine ⟨fun i => hw.1 _, fun j => ?_⟩
        have cmp := hw.2 j
        rw [Fintype.sum_option, ← z, zero_mul, zero_add] at cmp
        exact cmp
      rw [← z, mul_zero, zero_add]
      exact farkas.mp ok _ g
    · have a := h _ (normalized w hw pos)
      unfold dot at a
      have e : ∑ i, b i * ((w none)⁻¹ * w (some i)) =
          (w none)⁻¹ * ∑ i, b i * w (some i) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      rw [e, le_inv_mul_iff₀ pos] at a
      linarith

def opposite (A : I → J → ℝ) : J → I → ℝ := fun j i => -A i j

omit [Fintype J] in
theorem opposite_primal : Primal (opposite A) (-c) y ↔ Dual A c y := by
  simp only [Primal, Dual, opposite, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_le_neg_iff]
  simp [mul_comm]

omit [Fintype I] in
theorem opposite_dual : Dual (opposite A) (-b) x ↔ Primal A b x := by
  simp only [Primal, Dual, opposite, Pi.neg_apply, mul_neg, sum_neg_distrib, neg_le_neg_iff]
  simp [mul_comm]

theorem dot_neg (b x : I → ℝ) : dot (-b) x = -dot b x := by simp [dot, sum_neg_distrib]

/-- If a finite real linear program and its dual are both feasible, the primal maximum and
dual minimum are both attained and equal. -/
theorem strong (hp : ∃ x, Primal A b x) (hd : ∃ y, Dual A c y) :
    ∃ x y, Primal A b x ∧ Dual A c y ∧ dot c x = dot b y := by
  let values := {t | ∃ y, Dual A c y ∧ dot b y = t}
  have ne : values.Nonempty := by
    obtain ⟨y, hy⟩ := hd
    exact ⟨_, y, hy, rfl⟩
  have lower (x : J → ℝ) (hx : Primal A b x) : dot c x ∈ lowerBounds values := by
    rintro _ ⟨y, hy, rfl⟩
    exact weak hx hy
  have bd : BddBelow values := by
    obtain ⟨x, hx⟩ := hp
    exact ⟨_, lower x hx⟩
  obtain ⟨x, hx, u⟩ := (target_iff hp c (sInf values)).mpr
    (fun y hy => csInf_le bd ⟨y, hy, rfl⟩)
  have dualOK : ∃ y, Primal (opposite A) (-c) y := by simpa only [opposite_primal]
  have target : ∀ z, Dual (opposite A) (-b) z → -sInf values ≤ dot (-c) z := by
    intro z hz
    rw [dot_neg, neg_le_neg_iff]
    exact le_csInf ne (lower z (opposite_dual.mp hz))
  obtain ⟨y, hy, l⟩ := (target_iff dualOK (-b) _).mpr target
  rw [opposite_primal] at hy
  rw [dot_neg, neg_le_neg_iff] at l
  exact ⟨x, y, hx, hy, le_antisymm (weak hx hy) (l.trans u)⟩

def Complementary (A : I → J → ℝ) (b : I → ℝ) (c x : J → ℝ) (y : I → ℝ) :=
  (∀ i, 0 < y i → ∑ j, A i j * x j = b i) ∧
  (∀ j, c j < ∑ i, y i * A i j → x j = 0)

/-- For feasible finite real primal and dual choices, equality of value
and cost is equivalent to complementary slackness on every row and column. -/
theorem complementary_iff (hx : Primal A b x) (hy : Dual A c y) :
    dot c x = dot b y ↔ Complementary A b c x y := by
  have l (j : J) (_ : j ∈ univ) := mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)
  have u (i : I) (_ : i ∈ univ) := mul_le_mul_of_nonneg_left (hx.2 i) (hy.1 i)
  have split : dot c x = dot b y ↔
      (∀ j, c j * x j = (∑ i, y i * A i j) * x j) ∧
      (∀ i, y i * (∑ j, A i j * x j) = y i * b i) := by
    rw [dot_comm b]
    have el := sum_eq_sum_iff_of_le l
    have eu := sum_eq_sum_iff_of_le u
    simp only [mem_univ, forall_const] at el eu
    rw [← el, ← eu, regroup]
    unfold dot
    constructor
    · intro e
      have t := sum_le_sum u
      rw [regroup] at t
      exact ⟨le_antisymm (sum_le_sum l) (t.trans_eq e.symm),
        le_antisymm t (e.symm.trans_le (sum_le_sum l))⟩
    · exact fun ⟨a, k⟩ => a.trans k
  rw [split]
  constructor
  · rintro ⟨a, k⟩
    refine ⟨fun i h => mul_left_cancel₀ h.ne' (k i), fun j h => ?_⟩
    exact (mul_eq_mul_right_iff.mp (a j)).resolve_left h.ne
  · rintro ⟨a, k⟩
    constructor
    · intro j
      rcases (hy.2 j).eq_or_lt with e | e
      · rw [e]
      · rw [k j e, mul_zero, mul_zero]
    · intro i
      rcases (show 0 ≤ y i from hy.1 i).eq_or_lt with e | e
      · rw [← e, zero_mul, zero_mul]
      · rw [a i e]

/-- For any feasible dual prices, even if the primal is infeasible,
failure to find a complementary primal solution is equivalent to being
able to reduce the dual cost strictly while staying feasible. -/
theorem improve_iff (hy : Dual A c y) :
    (¬∃ x, Primal A b x ∧ Complementary A b c x y) ↔
      ∃ z, Dual A c z ∧ dot b z < dot b y := by
  constructor
  · intro no
    rcases alternative A b with hp | ⟨z, hz, bad⟩
    · obtain ⟨x, z, hx, h, k⟩ := strong hp ⟨y, hy⟩
      exact ⟨z, h, k ▸ (weak hx hy).lt_of_ne (fun e => no ⟨x, hx, (complementary_iff hx hy).mp e⟩)⟩
    · refine ⟨y + z, ⟨add_nonneg hy.1 hz.1, ?_⟩, ?_⟩
      · intro j
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
        exact (hy.2 j).trans (le_add_of_nonneg_right (hz.2 j))
      · unfold dot at bad ⊢
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
        exact add_lt_of_neg_right _ bad
  · rintro ⟨z, hz, h⟩ ⟨x, hx, cp⟩
    exact h.not_ge (((complementary_iff hx hy).mpr cp).symm.trans_le (weak hx hz))

/-- For a finite real linear program, if a feasible dual solution has no feasible primal
solution satisfying complementary slackness with it, one fixed direction of negative cost
preserves dual feasibility and strictly lowers cost at every positive step size up to one. -/
theorem direction (hy : Dual A c y) (no : ¬∃ x, Primal A b x ∧ Complementary A b c x y) :
    ∃ d : I → ℝ, dot b d < 0 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Dual A c (fun i => y i + t * d i) ∧ dot b (fun i => y i + t * d i) < dot b y := by
  obtain ⟨z, hz, h⟩ := (improve_iff hy).mp no
  refine ⟨z - y, ?_, ?_⟩
  · simpa only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_neg] using h
  · intro t a e
    have mix (x u v : ℝ) (hu : x ≤ u) (hv : x ≤ v) : x ≤ u + t * (v - u) := by
      linarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hu),
        mul_nonneg a.le (sub_nonneg.mpr hv)]
    refine ⟨⟨fun i => mix 0 _ _ (hy.1 i) (hz.1 i), ?_⟩, ?_⟩
    · intro j
      simp only [Pi.sub_apply, add_mul, mul_assoc, sub_mul, sum_add_distrib, ← mul_sum,
        sum_sub_distrib]
      exact mix _ _ _ (hy.2 j) (hz.2 j)
    · unfold dot at h ⊢
      have eq (i : I) : b i * (y i + t * ((z - y) i)) =
          b i * y i + t * (b i * z i - b i * y i) := by simp only [Pi.sub_apply]; ring
      simp only [eq, sum_add_distrib, ← mul_sum, sum_sub_distrib]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg a (sub_neg.mpr h))

end
end Vohra.LP
