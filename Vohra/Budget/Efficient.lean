module

public import Vohra.Budget.Certificate

@[expose] public section

/-! Winning probabilities at efficient types are probability differences
divided by the expected number of bidders of the corresponding type. -/

namespace Vohra.Budget
open Finset Optimal Border
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {f v q : T → ℝ} {n : ℕ} {i : T}

def efficient (n : ℕ) (f : T → ℝ) (i : T) :=
  ((1 - tailMass f i)^n - (1 - survival f i)^n) / ((n : ℝ) * f i)

def pooledChance (n : ℕ) (f : T → ℝ) (i : T) :=
  (1 - (1 - survival f i)^n) / ((n : ℝ) * survival f i)

theorem outside_eq (total : ∑ i, f i = 1) (s : Finset T) :
    outside f s = 1 - ∑ t ∈ s, f t :=
  eq_sub_iff_add_eq.mpr ((sum_compl_add_sum s f).trans total)

/-- With nonempty finite i.i.d. full-support bidders and positive strictly increasing values, equal sharing among the highest types gives exactly the discrete efficient winning probabilities. -/
theorem efficient_chance {I : Type} [Fintype I] [DecidableEq I] {F : Prior I T} (law : Common F f)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (i : I) (t : T) :
    chances F v i t = efficient (Fintype.card I) f t := by
  let : Nonempty I := ⟨i⟩
  have up : above v (v t) = univ.filter (fun u => t < u) := by
    ext u
    simp [above, hv.lt_iff_lt]
  have ge : atLeast v (v t) = tail t := by
    ext u
    simp [atLeast, hv.le_iff_le]
  have eq : block v t = {t} := by
    ext u
    simp [block, hv.injective.eq_iff]
  rw [block_chance law i t (pos t).le, up, ge, eq, sum_singleton,
    outside_eq law.normalized, outside_eq law.normalized]
  rfl

theorem Tight.value (h : Tight n f q i) (total : ∑ i, f i = 1) :
    (n : ℝ) * mass f q (tail i) = 1 - (1 - survival f i)^n := by
  rw [h, outside_eq total]; rfl

theorem mass_step (f q : T → ℝ) (lt : i < nextType i) :
    mass f q (tail i) = f i * q i + mass f q (tail (nextType i)) :=
  survival_step (fun t => f t * q t) lt

theorem mass_pooled {q : T → ℝ} (f : T → ℝ) (h : ∀ t, i ≤ t → q t = q i) :
    mass f q (tail i) = survival f i * q i := by
  rw [survival, sum_mul]
  exact sum_congr rfl fun t ht => by rw [h t (mem_tail.mp ht)]

theorem Tight.pooled (h : Tight n f q i) (hn : 0 < n) (hf : ∀ t, 0 < f t)
    (total : ∑ i, f i = 1) (pool : ∀ t, i ≤ t → q t = q i) :
    q i = pooledChance n f i := by
  apply (eq_div_iff (mul_pos (Nat.cast_pos.mpr hn) (survival_pos hf i)).ne').mpr
  rw [mul_comm, mul_assoc, ← mass_pooled f pool]
  exact h.value total

private theorem next_bound (h : TailBounds n f q) (total : ∑ i, f i = 1) (i : T) :
    (n : ℝ) * (mass f q (tail i) - f i * q i) ≤ 1 - (1 - tailMass f i)^n := by
  by_cases lt : i < nextType i
  · rw [mass_step _ _ lt, add_sub_cancel_left, ← survival_next f lt]
    have hi := h (nextType i)
    rw [outside_eq total] at hi
    exact hi
  · have eq : tail i = {i} := by
      ext t
      simp only [mem_tail, mem_singleton]
      exact ⟨fun le => (le.eq_or_lt.resolve_right fun h => lt (lt_next h)).symm,
        fun e => e.ge⟩
    simp [no_tail f lt, eq, mass]

theorem Tight.lower (h : Tight n f q i) (hn : 0 < n) (hf : ∀ t, 0 < f t)
    (total : ∑ i, f i = 1) (bounds : TailBounds n f q) :
    efficient n f i ≤ q i := by
  apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) (hf i))).mpr
  linarith [h.value total, next_bound bounds total i]

theorem Tight.upper (h : Tight n f q (nextType i)) (hn : 0 < n) (hf : ∀ t, 0 < f t)
    (total : ∑ i, f i = 1) (bounds : TailBounds n f q) (lt : i < nextType i) :
    q i ≤ efficient n f i := by
  have e := h.value total
  have hi := bounds i
  rw [mass_step f q lt, outside_eq total] at hi
  rw [survival_next f lt] at e
  apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) (hf i))).mpr
  unfold survival
  linarith

theorem efficient_pos (hn : 0 < n) (hf : ∀ t, 0 < f t) (total : ∑ i, f i = 1) (i : T) :
    0 < efficient n f i := by
  have lt : 1 - survival f i < 1 - tailMass f i := by
    rw [survival_split]; linarith [hf i]
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ lt
    (sub_nonneg.mpr (survival_le hf total i)) hn.ne')) (mul_pos (Nat.cast_pos.mpr hn) (hf i))

/-- With at least two i.i.d. bidders and positive probability on every ordered type, winning chances at an efficient equal-tie sale increase strictly with a bidder’s type. -/
theorem efficient_strict (hn : 1 < n) (hf : ∀ t, 0 < f t) (total : ∑ i, f i = 1)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) : StrictMono (efficient n f) := by
  let F : Prior (Fin n) T := ⟨fun _ => f, fun _ => hf, fun _ => total⟩
  let i : Fin n := ⟨0, by omega⟩
  have law : Common F f := fun _ => rfl
  have eq (t : T) : chances F v i t = efficient n f t := by
    simpa only [Fintype.card_fin] using efficient_chance law hv pos i t
  intro t u lt
  rw [← eq, ← eq]
  apply sum_lt_sum
  · exact fun r _ => mul_le_mul_of_nonneg_left
      (award_monotone (w := fun _ : Fin n => v) (fun _ => hv.monotone) i r lt.le) (F.prob_pos r).le
  let r : Fin n → T := fun _ => t
  refine ⟨r, mem_univ _, mul_lt_mul_of_pos_left ?_ (F.prob_pos _)⟩
  have low : (fun j => v (Function.update r i t j)) = fun _ => v t := by
    funext j
    by_cases h : j = i <;> simp [h, r, Function.update]
  have all : winners (fun _ : Fin n => v t) = univ := by ext; simp [(pos t).le]
  have single : winners (fun j => v (Function.update r i u j)) = {i} := by
    ext j
    rw [mem_winners, mem_singleton]
    by_cases h : j = i
    · subst j
      refine iff_of_true ⟨by simpa using (pos u).le, fun l => ?_⟩ rfl
      by_cases e : l = i
      · rw [e]
      · simpa [Function.update_of_ne e, r] using (hv lt).le
    · refine iff_of_false (fun h' => ?_) h
      have e := h'.2 i
      exact (hv lt).not_ge (by simpa [Function.update_of_ne h, r] using e)
  unfold offers sale award
  simp only [low, share, all, single, mem_univ, mem_singleton, ↓reduceIte,
    card_univ, Fintype.card_fin, card_singleton, Nat.cast_one, div_one]
  exact (div_lt_one (by exact_mod_cast (show 0 < n by omega) : 0 < (n : ℝ))).mpr
    (by exact_mod_cast hn)

end
end Vohra.Budget
