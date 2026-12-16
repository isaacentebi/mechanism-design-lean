module

public import Vohra.LP.Farkas

@[expose] public section

/-! A finite weighted transportation criterion. In each state w a given
list of recipients may draw from one supply c w. The same recipient can
appear in several slots. A cut collects all states reaching a given set. -/

namespace Vohra.LP.Transport
open Finset
noncomputable section

variable {W I K : Type} [Fintype W] [Fintype I] [Fintype K] [DecidableEq K]

def sources (key : W → I → K) (s : Finset K) :=
  univ.filter (fun w => ∃ i, key w i ∈ s)

def Cuts (key : W → I → K) (c : W → ℝ) (d : K → ℝ) :=
  ∀ s, ∑ k ∈ s, d k ≤ ∑ w ∈ sources key s, c w

def Covers (key : W → I → K) (u : K → ℝ) (p : W → ℝ) :=
  0 ≤ u ∧ 0 ≤ p ∧ ∀ w i, u (key w i) ≤ p w

variable {key : W → I → K} {c : W → ℝ} {d : K → ℝ} {u : K → ℝ} {p : W → ℝ}

omit [Fintype K] in
@[simp] theorem sources_iff {s : Finset K} {w : W} :
    w ∈ sources key s ↔ ∃ i, key w i ∈ s := by simp [sources]

private def lower {U : Type} [DecidableEq U] (v : U → ℝ) (s : Finset U) (t : ℝ) (i : U) :=
  v i - if i ∈ s then t else 0

private theorem dot_lower {U : Type} [Fintype U] [DecidableEq U] (v f : U → ℝ)
    (s : Finset U) (t : ℝ) :
    dot f (lower v s t) = dot f v - (∑ i ∈ s, f i) * t := by
  simp [dot, lower, mul_sub, sum_sub_distrib, mul_ite, sum_mul]

/-- In a finite network with nonnegative capacities, if each group’s total target fits within
the capacity reaching it, weighted targets cannot exceed weighted capacity for nonnegative
weights giving each source at least the weight of each recipient it reaches. -/
theorem weighted (cap : 0 ≤ c) (h : Cuts key c d) (hp : Covers key u p) :
    dot d u ≤ dot c p := by
  classical
  let pos (v : K → ℝ) := univ.filter (fun k => 0 < v k)
  suffices ∀ n : ℕ, ∀ u p, Covers key u p → (pos u).card ≤ n → dot d u ≤ dot c p from
    this _ _ _ hp le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u p cov hn
    by_cases ne : (pos u).Nonempty
    · obtain ⟨k, hk, kmin⟩ := exists_min_image (pos u) u ne
      let S := pos u
      let R := sources key S
      have positive : 0 < u k := (mem_filter.mp hk).2
      have funded (w : W) (hw : w ∈ R) : u k ≤ p w := by
        obtain ⟨i, hi⟩ := sources_iff.mp hw
        exact (kmin _ hi).trans (cov.2.2 w i)
      let u' := lower u S (u k)
      let p' := lower p R (u k)
      have nn (w : W) : 0 ≤ p' w := by
        by_cases f : w ∈ R
        · exact sub_nonneg.mpr (by rw [ite_eq_left f]; exact funded w f)
        · simp only [p', lower, ite_eq_right f, sub_zero]
          exact cov.2.1 w
      have dec : Covers key u' p' := by
        refine ⟨?_, nn, fun w i => ?_⟩
        · intro j
          by_cases f : j ∈ S
          · simp only [u', lower, ite_eq_left f]
            exact sub_nonneg.mpr (kmin j f)
          · simp only [u', lower, ite_eq_right f, sub_zero]
            exact cov.1 j
        · by_cases f : key w i ∈ S
          · have g : w ∈ R := sources_iff.mpr ⟨i, f⟩
            simp only [u', p', lower, ite_eq_left f, ite_eq_left g]
            exact sub_le_sub_right (cov.2.2 w i) _
          · have l : u (key w i) ≤ 0 := le_of_not_gt fun a => f (mem_filter.mpr ⟨mem_univ _, a⟩)
            simp only [u', lower, ite_eq_right f, sub_zero]
            exact l.trans (nn w)
      have smaller : pos u' ⊂ S := by
        constructor
        · intro j hj
          by_contra f
          have a : 0 < u' j := (mem_filter.mp hj).2
          simp only [u', lower, ite_eq_right f, sub_zero] at a
          exact f (mem_filter.mpr ⟨mem_univ _, a⟩)
        · intro k'
          have a : 0 < u' k := (mem_filter.mp (k' hk)).2
          have b : k ∈ S := hk
          simp [u', lower, b] at a
      have cmp := ih _ ((card_lt_card smaller).trans_le hn) u' p' dec le_rfl
      unfold u' p' at cmp
      rw [dot_lower, dot_lower] at cmp
      have step : (∑ i ∈ S, d i) * u k ≤ (∑ w ∈ R, c w) * u k :=
        mul_le_mul_of_nonneg_right (h S) positive.le
      linarith
    · have e : u = 0 := by
        funext i
        exact le_antisymm (le_of_not_gt fun k => ne ⟨i, mem_filter.mpr ⟨mem_univ _, k⟩⟩) (cov.1 i)
      rw [e]
      have h' : 0 ≤ dot c p := sum_nonneg fun i _ => mul_nonneg (cap i) (cov.2.1 i)
      simpa [dot] using h'

/-- In a finite network with nonnegative capacities, each group’s total target fits within the
capacity reaching it exactly when weighted targets never exceed weighted capacity for
nonnegative weights giving each source at least the weight of each recipient it reaches. -/
theorem cuts_iff (cap : 0 ≤ c) :
    Cuts key c d ↔ ∀ u p, Covers key u p → dot d u ≤ dot c p := by
  classical
  refine ⟨fun h _ _ k => weighted cap h k, ?_⟩
  intro h s
  let u := fun k => if k ∈ s then (1 : ℝ) else 0
  let p := fun w => if w ∈ sources key s then (1 : ℝ) else 0
  have cov : Covers key u p := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      unfold u
      split <;> simp
    · intro w
      unfold p
      split <;> simp
    · intro w i
      by_cases k : key w i ∈ s
      · have a : w ∈ sources key s := sources_iff.mpr ⟨i, k⟩
        simp only [p, u, ite_eq_left a, ite_eq_left k, le_refl]
      · simp only [u, ite_eq_right k, p]
        split <;> simp
  have a := h u p cov
  simp only [dot, p, u, mul_ite, mul_one, mul_zero] at a
  simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using a

end
end Vohra.LP.Transport
