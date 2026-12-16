module

public import Vohra.Rationality.GARP

@[expose] public section

/-! Pages 163–164. Compare every pair of distinct ranks so the rule also covers
the second row, tied ranks and empty sets of positive or negative entries. -/

namespace Vohra.Rationality
open Network Finset
noncomputable section

variable {I : Type} [Fintype I] {A : I → I → ℝ} {φ s : I → ℝ}

/-- A lower rank's factor times any positive entry covers n − 1 times a higher
rank's factor times the magnitude of any negative entry. -/
def ScaleSeparation (A : I → I → ℝ) (φ s : I → ℝ) : Prop :=
  ∀ i k, φ i < φ k → ∀ a b c d, 0 < A a b → A c d < 0 →
    ((Fintype.card I - 1 : ℕ) : ℝ) * (s k * -A c d) ≤ s i * A a b

variable [Nonempty I]

/-- For a real n × n matrix with n at least 1, ranks that never rise along nonpositive edges
and strictly fall along negative edges, and positive row factors, all scaled cycle sums are
nonnegative if each lower rank’s factor times any positive entry covers n − 1 times each
higher rank’s factor times the magnitude of any negative entry. -/
theorem ScaleSeparation.noNegative (sep : ScaleSeparation A φ s)
    (rank : Respects A φ) (pos : ∀ i, 0 < s i) :
    @NoNegative I (complete I) (fun i j => s i * A i j) := by
  classical
  let : Quiver I := complete I
  -- D k is the largest scaled loss from a rank strictly above k, or zero.
  let loss (k : I) (e : I × I) :=
    if φ k < φ e.1 ∧ A e.1 e.2 < 0 then s e.1 * -A e.1 e.2 else 0
  let D (k : I) := univ.sup' univ_nonempty (loss k)
  have nn (k : I) : 0 ≤ D k := by
    apply le_trans _ (le_sup' (loss k) (mem_univ (k, k)))
    simp [loss]
  have down {i k : I} (le : φ i ≤ φ k) : D k ≤ D i := by
    apply sup'_le
    intro e _
    by_cases h : φ k < φ e.1 ∧ A e.1 e.2 < 0
    · have h' := And.intro (le.trans_lt h.1) h.2
      simpa only [loss, ite_eq_left h, ite_eq_left h'] using le_sup' (loss i) (mem_univ e)
    · simpa only [loss, ite_eq_right h] using nn i
  -- Moving down to j pays for a negative edge from the j term alone.
  -- Moving up from i can recover at most D i at each of the n − 1 other terms.
  let term (i k : I) := if φ i ≤ φ k then -D k else 0
  have mono {i j : I} (le : φ j ≤ φ i) (k : I) : term j k ≤ term i k := by
    by_cases h : φ i ≤ φ k
    · simp [term, h, le.trans h]
    · simp only [term, ite_eq_right h]
      split <;> simp [nn]
  apply Potential.noNegative (u := fun i => ∑ k, term i k)
  intro i j _
  rw [← sum_sub_distrib, ← sum_erase_add _ _ (mem_univ j)]
  rcases le_or_gt (φ j) (φ i) with le | lt
  · have rest : ∑ k ∈ univ.erase j, (term j k - term i k) ≤ 0 :=
      sum_nonpos fun k _ => sub_nonpos.mpr (mono le k)
    apply (add_le_of_nonpos_left rest).trans
    rcases lt_or_ge (A i j) 0 with neg | ge
    · have strict := rank.2 i j neg
      have key : s i * -A i j ≤ D j := by
        apply le_trans _ (le_sup' (loss j) (mem_univ (i, j)))
        simp [loss, strict, neg]
      simp only [term, le_refl, ite_true, ite_eq_right strict.not_ge]
      linarith
    · exact (sub_nonpos.mpr (mono le j)).trans (mul_nonneg (pos i).le ge)
  · have positive : 0 < A i j := lt_of_not_ge fun h => lt.not_ge (rank.1 i j h)
    have bound (k : I) : term j k - term i k ≤ D i := by
      have top : term j k ≤ 0 := by unfold term; split <;> simp [nn]
      have base : -D i ≤ term i k := by
        unfold term
        split
        · rename_i h
          exact neg_le_neg (down h)
        · exact neg_nonpos.mpr (nn i)
      linarith
    have same : term j j - term i j = 0 := by simp [term, lt.le]
    rw [same, add_zero]
    apply (sum_le_sum (s := univ.erase j) (fun k _ => bound k)).trans
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ]
    obtain ⟨e, _, he⟩ := exists_mem_eq_sup' univ_nonempty (loss i)
    rw [show D i = loss i e from he]
    unfold loss
    split
    · rename_i h
      exact sep i e.1 h.1 i j e.1 e.2 positive h.2
    · rw [mul_zero]
      exact (mul_pos (pos i) positive).le

/-- For a real n × n matrix with n at least 1 and ranks that never rise along nonpositive
edges and strictly fall along negative edges, row factors can start at 1 on top, agree on ties
and never decrease down the ranks while meeting the separation bound between distinct ranks
and making every scaled cycle sum nonnegative. -/
theorem Respects.ranked_scaling (rank : Respects A φ) :
    ∃ s : I → ℝ, (∀ i, 1 ≤ s i) ∧ (∀ i, (∀ j, φ j ≤ φ i) → s i = 1) ∧
      (∀ i j, φ j ≤ φ i → s i ≤ s j) ∧ ScaleSeparation A φ s ∧
      @NoNegative I (complete I) (fun i j => s i * A i j) := by
  let n : ℝ := ↑(Fintype.card I - 1)
  obtain ⟨L, hL⟩ := (Set.finite_range fun t : (I × I) × (I × I) =>
    n * -A t.2.1 t.2.2 / A t.1.1 t.1.2).bddAbove
  let R := max 1 L
  have one : 1 ≤ R := le_max_left _ _
  obtain ⟨r, _, top⟩ := exists_max_image univ φ univ_nonempty
  let s (i : I) := R ^ (depth φ i - depth φ r)
  have hs (i : I) : 1 ≤ s i := one_le_pow₀ one
  have pos (i : I) := zero_lt_one.trans_le (hs i)
  have sep : ScaleSeparation A φ s := by
    intro i k lt a b c d gain _
    have jump : s k * R ≤ s i := by
      unfold s
      rw [← pow_succ]
      apply pow_le_pow_right₀ one
      have lower := depth_mono (top k (mem_univ k))
      have strict := depth_strict lt
      omega
    have step : n * -A c d ≤ R * A a b := (div_le_iff₀ gain).mp
      ((hL (Set.mem_range_self ((a, b), (c, d)))).trans (le_max_right _ _))
    calc
      _ = s k * (n * -A c d) := by unfold n; ring
      _ ≤ s k * (R * A a b) := mul_le_mul_of_nonneg_left step (pos k).le
      _ = s k * R * A a b := (mul_assoc _ _ _).symm
      _ ≤ s i * A a b := mul_le_mul_of_nonneg_right jump gain.le
  refine ⟨s, hs, ?_, ?_, sep, sep.noNegative rank pos⟩
  · intro i hi
    simp [s, Nat.sub_eq_zero_of_le (depth_mono (hi r))]
  · intro i j le
    exact pow_le_pow_right₀ one (Nat.sub_le_sub_right (depth_mono le) _)

end
end Vohra.Rationality
