module

public import Vohra.Optimal.Auction

@[expose] public section

/-! Chapter 6.2.2, OPT5. Withhold on strictly negative scores, split a tie for
the highest nonnegative score uniformly, including ties at zero. -/

namespace Vohra.Optimal
open Finset Function
noncomputable section
variable {I T : Type} [Fintype I]

def winners (s : I → ℝ) : Finset I :=
  univ.filter fun i => 0 ≤ s i ∧ ∀ j, s j ≤ s i

@[simp] theorem mem_winners {s : I → ℝ} {i : I} :
    i ∈ winners s ↔ 0 ≤ s i ∧ ∀ j, s j ≤ s i := by simp [winners]

variable [DecidableEq I]

def share (s : I → ℝ) (i : I) := if i ∈ winners s then (1:ℝ) / (winners s).card else 0

def award (w : I → T → ℝ) : Rule I T := fun r => share fun i => w i (r i)

theorem share_nn (s : I → ℝ) (i : I) : 0 ≤ share s i := by
  unfold share
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  exact le_rfl

theorem share_sum (s : I → ℝ) (h : (winners s).Nonempty) : ∑ i, share s i = 1 := by
  have hn : ((winners s).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  simp only [share, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hn

theorem award_feasible (w : I → T → ℝ) : Feasible (award w) := by
  refine ⟨fun _ _ => share_nn _ _, fun r => ?_⟩
  let s := fun i => w i (r i)
  change ∑ i, share s i ≤ 1
  rcases (winners s).eq_empty_or_nonempty with he | hn
  · simp only [share, he, notMem_empty, ↓reduceIte, sum_const_zero, zero_le_one]
  exact (share_sum _ hn).le

/-- For one object and finitely many bidders with arbitrary scores, splitting equally among the
highest nonnegative scores and withholding if all are negative maximizes expected score over all
nonnegative winning chances totaling at most one (OPT5). -/
theorem share_best (s y : I → ℝ) (hy : ∀ i, 0 ≤ y i) (hs : ∑ i, y i ≤ 1) :
    ∑ i, s i * y i ≤ ∑ i, s i * share s i := by
  rcases (winners s).eq_empty_or_nonempty with he | hn
  · have neg (i : I) : s i ≤ 0 := by
      obtain ⟨j,_,hj⟩ := exists_max_image univ s ⟨i,mem_univ _⟩
      by_contra! hi
      have hj' : j ∈ winners s :=
        mem_winners.mpr ⟨hi.le.trans (hj i (mem_univ _)), fun k => hj k (mem_univ _)⟩
      simp [he] at hj'
    have hzero (i : I) : share s i = 0 := by simp only [share, he, notMem_empty, ↓reduceIte]
    simp only [hzero, mul_zero, sum_const_zero]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (neg i) (hy i)
  obtain ⟨k,hk⟩ := hn
  obtain ⟨hk0,hmax⟩ := mem_winners.mp hk
  calc
    _ ≤ ∑ i, s k * y i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (hy i)
    _ ≤ s k := by rw [← mul_sum]; exact mul_le_of_le_one_right hk0 hs
    _ = s k * ∑ i, share s i := by rw [share_sum s ⟨k,hk⟩, mul_one]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ winners s
      · rw [le_antisymm (hmax i) ((mem_winners.mp hi).2 k)]
      simp only [share, ite_eq_right hi, mul_zero]

theorem share_monotone {s u : I → ℝ} (i : I) (hi : s i ≤ u i)
    (ho : ∀ j, j ≠ i → u j = s j) : share s i ≤ share u i := by
  by_cases hs : i ∈ winners s
  · obtain ⟨hn,hm⟩ := mem_winners.mp hs
    have hu : i ∈ winners u := by
      refine mem_winners.mpr ⟨hn.trans hi, fun j => ?_⟩
      by_cases he : j = i
      · rw [he]
      rw [ho j he]
      exact (hm j).trans hi
    have sub : winners u ⊆ winners s := by
      intro j hj
      by_cases he : j = i
      · rwa [he]
      obtain ⟨hn',hm'⟩ := mem_winners.mp hj
      have hji := hm' i
      rw [ho j he] at hji hn'
      exact mem_winners.mpr ⟨hn', fun k => (hm k).trans (hi.trans hji)⟩
    rw [share, share, ite_eq_left hs, ite_eq_left hu]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hu⟩))
      (Nat.cast_le.mpr (card_le_card sub))
  rw [share, ite_eq_right hs]
  exact share_nn u i

variable [LinearOrder T] {w : I → T → ℝ}

theorem award_monotone (hw : ∀ i, Monotone (w i)) : MonotoneRule (award w) := by
  intro i r s t hst
  apply share_monotone
  · simpa only [update_self] using hw i hst
  intro j hj
  simp [update_of_ne hj]

omit [LinearOrder T] in
theorem award_equal (w : I → T → ℝ) (i : I) (r : I → T) {s t : T} (h : w i s = w i t) :
    offers (award w) i r s = offers (award w) i r t := by
  have he : (fun j => w j (update r i s j)) = fun j => w j (update r i t j) := by
    funext j
    by_cases hj : j = i
    · simpa [hj] using h
    simp [update_of_ne hj]
  unfold offers award
  rw [he]

variable [Fintype T]

omit [LinearOrder T] in
theorem weighted_best (F : Prior I T) (w : I → T → ℝ) {y : Rule I T} (hy : Feasible y) :
    F.weighted w y ≤ F.weighted w (award w) :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (share_best _ _ (hy.1 r) (hy.2 r)) (F.prob_pos r).le

/-- For finitely many bidders maximizing expected private value minus payment with strictly
increasing values, nondecreasing virtual values and independent full-support draws on a common
finite ordered type set, a fair draw for one object among the highest nonnegative virtual values,
with withholding if none qualify and discrete envelope charges, is truthful and voluntary at every
profile and maximizes revenue among Bayesian truthful lotteries with unrestricted payments and
interim participation at zero (§6.2.2). -/
theorem myerson_regular (F : Prior I T) {v : I → T → ℝ} (hv : ∀ i, StrictMono (v i))
    (hreg : ∀ i, Monotone (scores F v i)) :
    OptimalAuction F v (award (scores F v)) (charges v (award (scores F v))) := by
  have hf := award_feasible (scores F v)
  have hd := charges_dominant hv (award_monotone hreg)
  have hr := charges_IR hv hf
  refine ⟨hf,hd,hr,hd.bic F,hr.interim F,?_⟩
  intro y z hy hz hzr
  rw [revenue_identity]
  exact (revenue_bound hz hzr).trans (weighted_best F _ hy)

end
end Vohra.Optimal
