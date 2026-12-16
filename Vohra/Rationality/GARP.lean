module

public import Vohra.Network.Flow

@[expose] public section

/-! Chapter 7. A directed closed walk made entirely of weakly nonpositive
entries violates GARP precisely when at least one entry is strictly negative. -/

namespace Vohra.Rationality
open Network Quiver Finset
noncomputable section

variable {I : Type} {A : I → I → ℝ}

abbrev graph (E : I → I → Prop) : Quiver.{0} I := ⟨fun i j => PLift (E i j)⟩

def GARP (A : I → I → ℝ) : Prop :=
  @NoNegative I (graph (fun i j => A i j ≤ 0)) A

def Afriat (A : I → I → ℝ) (y s : I → ℝ) :=
  (∀ i, 0 < s i) ∧ (∀ i j, y j - y i ≤ s i * A i j)

def Respects (A : I → I → ℝ) (u : I → ℝ) : Prop :=
  (∀ i j, A i j ≤ 0 → u j ≤ u i) ∧ (∀ i j, A i j < 0 → u j < u i)

theorem Respects.garp {u : I → ℝ} (h : Respects A u) : GARP A := by
  let : Quiver I := graph (fun i j => A i j ≤ 0)
  have path {i j : I} (p : Path i j) : u j ≤ u i ∧ (cost A p < 0 → u j < u i) := by
    induction p with
    | nil => simp
    | @cons a b p e ih =>
      have hw : A a b ≤ 0 := e.down
      refine ⟨(h.1 a b hw).trans ih.1, ?_⟩
      rw [cost_cons]
      intro k
      rcases hw.eq_or_lt with he | hl
      · exact lt_of_le_of_lt (h.1 a b hw) (ih.2 (by linarith))
      · exact lt_of_lt_of_le (h.2 a b hl) ih.1
  intro i p
  exact le_of_not_gt fun k => (lt_irrefl (u i)) ((path p).2 k)

theorem Afriat.garp {y s : I → ℝ} (h : Afriat A y s) : GARP A := by
  apply Respects.garp (u := y)
  constructor
  · intro i j k
    exact sub_nonpos.mp ((h.2 i j).trans (mul_nonpos_of_nonneg_of_nonpos (h.1 i).le k))
  · intro i j k
    exact sub_neg.mp ((h.2 i j).trans_lt (mul_neg_of_pos_of_neg (h.1 i) k))

variable [Fintype I]

theorem GARP.respects (h : GARP A) : ∃ u, Respects A u := by
  let : Quiver I := graph (fun i j => A i j ≤ 0)
  obtain ⟨u, hu⟩ := finite_feasible_iff.mpr h
  exact ⟨u, fun i j k => sub_nonpos.mp ((hu (show i ⟶ j from ⟨k⟩)).trans k),
    fun i j k => sub_neg.mp ((hu (show i ⟶ j from ⟨k.le⟩)).trans_lt k)⟩

/-- Count the observations ranked at least as highly as i. -/
def depth (u : I → ℝ) (i : I) := #{k | u i ≤ u k}

theorem depth_mono {u : I → ℝ} {i j : I} (h : u j ≤ u i) : depth u i ≤ depth u j := by
  apply card_le_card
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hk).2⟩

theorem depth_strict {u : I → ℝ} {i j : I} (h : u j < u i) : depth u i < depth u j := by
  apply card_lt_card
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _, h.le.trans (mem_filter.mp hk).2⟩
  · intro e
    have := e (show j ∈ univ.filter (fun k => u j ≤ u k) by simp)
    exact h.not_ge (mem_filter.mp this).2

/-- A common factor makes every positive entry at least one and a common base
bounds the effect of every negative entry, including when either class is empty. -/
theorem scales (A : I → I → ℝ) :
    ∃ L B : ℝ, 0 < L ∧ 1 ≤ B ∧ (∀ i j, 0 < A i j → 1 ≤ L * A i j) ∧
      (∀ i j, 1 - L * A i j ≤ B) := by
  obtain ⟨l, hl⟩ := (Set.finite_range fun ij : I × I => 1 / A ij.1 ij.2).bddAbove
  let L := max 1 l
  obtain ⟨b, hb⟩ := (Set.finite_range fun ij : I × I => 1 - L * A ij.1 ij.2).bddAbove
  refine ⟨L, max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), le_max_left _ _, ?_, ?_⟩
  · intro i j k
    exact (div_le_iff₀ k).mp ((hl (Set.mem_range_self (i, j))).trans (le_max_right _ _))
  · intro i j
    exact (hb (Set.mem_range_self (i, j))).trans (le_max_right _ _)

/-- For a finite square real matrix, levels and strictly positive row factors can make every
destination level minus its starting level at most the corresponding entry times its row
factor, including on the diagonal, exactly when every cycle of negative total weight has a
positive entry (Theorem 7.2.1). -/
theorem afriat_iff : (∃ y s, Afriat A y s) ↔ GARP A := by
  refine ⟨fun ⟨_, _, h⟩ => h.garp, ?_⟩
  intro h
  obtain ⟨u, hu⟩ := h.respects
  obtain ⟨L, B, l, b, pos, neg⟩ := scales A
  have bpos : 0 < B := zero_lt_one.trans_le b
  let D (i : I) := B ^ depth u i
  have dp (i : I) : 0 < D i := pow_pos bpos _
  refine ⟨fun i => - D i, fun i => D i * L, fun i => mul_pos (dp i) l, ?_⟩
  intro i j
  rcases lt_trichotomy (A i j) 0 with k | k | k
  · have step : D i * B ≤ D j := by
      unfold D
      rw [← pow_succ]
      exact pow_le_pow_right₀ b (depth_strict (hu.2 i j k))
    have key := (mul_le_mul_of_nonneg_left (neg i j) (dp i).le).trans step
    linarith
  · have step : D i ≤ D j := pow_le_pow_right₀ b (depth_mono (hu.1 i j k.le))
    rw [k, mul_zero]
    linarith
  · have key := mul_le_mul_of_nonneg_left (pos i j k) (dp i).le
    linarith [dp j]

/-- For a finite square real matrix with all directed edges including loops, strictly positive
row factors can make all cycle sums nonnegative exactly when each cycle with a negative
original sum includes a positive entry (Theorem 7.2.2). -/
theorem scaled_iff :
    (∃ s : I → ℝ, (∀ i, 0 < s i) ∧ @NoNegative I (complete I) (fun i j => s i * A i j)) ↔
      GARP A := by
  let : Quiver I := complete I
  rw [← afriat_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨y, hy⟩ := (feasible_iff (connected_complete I)).mpr h
    exact ⟨y, s, hs, fun i j => @hy i j ()⟩
  · rintro ⟨y, s, hs, h⟩
    exact ⟨s, hs, (feasible_iff (connected_complete I)).mp ⟨y, fun i j _ => h i j⟩⟩

end
end Vohra.Rationality
