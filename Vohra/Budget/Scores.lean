module

public import Vohra.Budget.Dual

@[expose] public section

/-! The multiplier raises each score below the top pool. The pool is
located by the largest average net return to a quantity increase.
The printed multiplier (6.28) is a tie between neighboring averages. -/

namespace Vohra.Budget
open Finset Optimal Border
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {f v : T → ℝ} {η : ℝ} {k i : T}

def UnitSteps (v : T → ℝ) := ∀ i, i < nextType i → v (nextType i) - v i = 1

def corrected (f v : T → ℝ) (η : ℝ) (i : T) := virtual f v i + η / f i

def poolScore (f v : T → ℝ) (η : ℝ) (i : T) := net f v η i / survival f i

/-- The first maximizer breaks ties toward the larger pool. -/
structure Peak (f v : T → ℝ) (η : ℝ) (k : T) : Prop where
  best : ∀ i, poolScore f v η i ≤ poolScore f v η k
  first : ∀ i, i < k → poolScore f v η i < poolScore f v η k

def score (f v : T → ℝ) (η : ℝ) (k i : T) :=
  if i < k then corrected f v η i else poolScore f v η k

def tieRate (f v : T → ℝ) (i : T) :=
  survival f (nextType i) * survival f i /
    (v (nextType i) * f i + survival f (nextType i))

theorem peak_exists [Nonempty T] (f v : T → ℝ) (η : ℝ) : ∃ k, Peak f v η k := by
  let c := poolScore f v η
  obtain ⟨j, _, max⟩ := exists_max_image univ c univ_nonempty
  let s := univ.filter (fun t => c t = c j)
  obtain ⟨k, hk, low⟩ := exists_min_image s id ⟨j, by simp [s]⟩
  have eq : c k = c j := (mem_filter.mp hk).2
  have best (t : T) : c t ≤ c k := (max t (mem_univ t)).trans_eq eq.symm
  exact ⟨k, best, fun i h => (best i).lt_of_ne fun e =>
    h.not_ge (low i (mem_filter.mpr ⟨mem_univ i, e.trans eq⟩))⟩

theorem pool_net (hf : ∀ t, 0 < f t) (v : T → ℝ) (η : ℝ) (i : T) :
    poolScore f v η i * survival f i = net f v η i :=
  div_mul_cancel₀ _ (survival_pos hf i).ne'

theorem Peak.bound (peak : Peak f v η k) (hf : ∀ t, 0 < f t) (i : T) :
    net f v η i ≤ poolScore f v η k * survival f i :=
  (div_le_iff₀ (survival_pos hf i)).mp (peak.best i)

theorem Peak.nonneg (peak : Peak f v η k) (total : ∑ i, f i = 1)
    (pos : ∀ t, 0 < v t) (le : η ≤ 1) : 0 ≤ poolScore f v η k := by
  obtain ⟨l, _, hl⟩ := exists_min_image (univ : Finset T) id ⟨k, mem_univ k⟩
  have e : tail l = univ := by
    ext t
    exact iff_of_true (mem_tail.mpr (hl t (mem_univ t))) (mem_univ t)
  have h : survival f l = 1 := by rw [survival, e, total]
  apply le_trans _ (peak.best l)
  rw [poolScore, net, h, div_one]
  exact mul_nonneg (pos l).le (sub_nonneg.mpr le)

/-- With positive nonincreasing masses and a nonnegative budget multiplier, strictly increasing virtual values remain strictly increasing after adding the multiplier divided by each type’s mass. -/
theorem corrected_strict (hf : ∀ t, 0 < f t) (dec : Antitone f) (hη : 0 ≤ η)
    (reg : StrictMono (virtual f v)) : StrictMono (corrected f v η) := by
  intro i j ij
  exact add_lt_add_of_lt_of_le (reg ij) (div_le_div_of_nonneg_left hη (hf j) (dec ij.le))

theorem corrected_step (hf : ∀ t, 0 < f t) (unit : UnitSteps v) (η : ℝ)
    (h : i < nextType i) :
    net f v η i = f i * corrected f v η i + net f v η (nextType i) := by
  have e : v (nextType i) = v i + 1 := by linarith [unit i h]
  rw [net, net, corrected, virtual, unit i h, one_mul, mul_add, mul_sub (f i),
    mul_div_cancel₀ _ (hf i).ne', mul_div_cancel₀ _ (hf i).ne', survival_split,
    survival_next f h, e]
  ring

theorem survival_step (f : T → ℝ) (h : i < nextType i) :
    survival f i = f i + survival f (nextType i) := by
  rw [survival_split, survival_next f h]

theorem predecessor {i j : T} (h : i < j) : ∃ t, i ≤ t ∧ t < j ∧ nextType t = j := by
  let t : T := nextType (T := Tᵒᵈ) j
  have lt : t < j := lt_next (T := Tᵒᵈ) h
  exact ⟨t, next_le (T := Tᵒᵈ) h, lt, le_antisymm (next_le lt)
    (le_of_not_gt fun l => (lt_next lt).not_ge (next_le (T := Tᵒᵈ) l))⟩

theorem Peak.before (peak : Peak f v η k) (hf : ∀ t, 0 < f t) (unit : UnitSteps v)
    (mono : Monotone (corrected f v η)) (h : i < k) :
    corrected f v η i < poolScore f v η k := by
  obtain ⟨j, le, lt, e⟩ := predecessor h
  apply lt_of_le_of_lt (mono le)
  have cmp := (div_lt_iff₀ (survival_pos hf j)).mp (peak.first j lt)
  rw [corrected_step hf unit η (lt_next lt), survival_step f (lt_next lt), e,
    ← pool_net hf v η k] at cmp
  exact (mul_lt_mul_iff_right₀ (hf j)).mp (by linarith)

theorem Peak.at_pool (peak : Peak f v η k) (hf : ∀ t, 0 < f t)
    (pos : ∀ t, 0 < v t) (unit : UnitSteps v) (hη : 0 ≤ η) :
    poolScore f v η k ≤ corrected f v η k := by
  by_cases h : k < nextType k
  · have eq := pool_net hf v η k
    rw [corrected_step hf unit η h, survival_step f h] at eq
    exact (mul_le_mul_iff_right₀ (hf k)).mp (by linarith [peak.bound hf (nextType k)])
  · apply le_trans (b := v k)
    · apply (div_le_iff₀ (survival_pos hf k)).mpr
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hη) (pos k).le
    · simpa [corrected, virtual, no_tail f h] using div_nonneg hη (hf k).le

theorem Peak.monotone (peak : Peak f v η k) (hf : ∀ t, 0 < f t) (unit : UnitSteps v)
    (mono : Monotone (corrected f v η)) : Monotone (score f v η k) := by
  intro i j le
  unfold score
  split_ifs with hi hj hj
  · exact mono le
  · exact (peak.before hf unit mono hi).le
  · exact (hi (le.trans_lt hj)).elim
  · exact le_rfl

theorem Peak.after (peak : Peak f v η k) (hf : ∀ t, 0 < f t) (pos : ∀ t, 0 < v t)
    (unit : UnitSteps v) (hη : 0 ≤ η) (strict : StrictMono (corrected f v η))
    (h : nextType k < i) : net f v η i < poolScore f v η k * survival f i := by
  obtain ⟨j, le, lt, e⟩ := predecessor h
  have kj : k < j := (lt_next ((le_next k).trans_lt h)).trans_le le
  have hi := mul_lt_mul_of_pos_left ((peak.at_pool hf pos unit hη).trans_lt (strict kj)) (hf j)
  have cmp := peak.bound hf j
  rw [corrected_step hf unit η (lt_next lt), survival_step f (lt_next lt), e] at cmp
  linarith

/-- For finitely many positive values spaced one unit apart with positive mass on each, the budget
multiplier satisfies equation (6.28) whenever the adjusted upper-tail averages at two successive
types tie. -/
theorem tie_formula (hf : ∀ t, 0 < f t) (pos : ∀ t, 0 < v t) (unit : UnitSteps v)
    (h : i < nextType i) (tie : poolScore f v η i = poolScore f v η (nextType i)) :
    η = tieRate f v i := by
  have den := add_pos (mul_pos (pos (nextType i)) (hf i)) (survival_pos hf (nextType i))
  have eq : net f v η i * survival f (nextType i) = net f v η (nextType i) * survival f i := by
    rw [← pool_net hf v η i, ← pool_net hf v η (nextType i), tie]
    ring
  have step : v (nextType i) = v i + 1 := by linarith [unit i h]
  apply (eq_div_iff den.ne').mpr
  unfold net at eq
  rw [survival_step f h, step] at eq ⊢
  linarith

theorem score_tail (hf : ∀ t, 0 < f t) (unit : UnitSteps v) (η : ℝ) (k i : T) :
    ∑ j ∈ tail i, f j * score f v η k j =
      if i ≤ k then net f v η i else poolScore f v η k * survival f i := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    rcases lt_or_ge i k with l | l
    · let g j := f j * score f v η k j
      change survival g i = _
      rw [survival_step g (lt_next l), ite_eq_left l.le, corrected_step hf unit η (lt_next l)]
      have e := ih _ (lt_next l)
      rw [ite_eq_left (next_le l)] at e
      exact congrArg₂ (· + ·) (by simp [g, score, l]) e
    · have eq : ∑ j ∈ tail i, f j * score f v η k j = poolScore f v η k * survival f i := by
        rw [survival, mul_sum]
        exact sum_congr rfl fun j hj => by
          rw [score, ite_eq_right (not_lt.mpr (l.trans (mem_tail.mp hj))), mul_comm]
      rw [eq]
      split
      · rename_i h
        rw [le_antisymm h l, pool_net hf]
      · rfl

theorem Peak.tail_bound (peak : Peak f v η k) (hf : ∀ t, 0 < f t) (unit : UnitSteps v)
    (i : T) : net f v η i ≤ ∑ j ∈ tail i, f j * score f v η k j := by
  rw [score_tail hf unit]
  split
  · exact le_rfl
  · exact peak.bound hf i

end
end Vohra.Budget
