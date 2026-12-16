module

public import Vohra.Polymatroid.Knots

@[expose] public section

namespace Vohra.Polymatroid.Grid
open Finset
noncomputable section

variable {J : Type} [Fintype J] [LinearOrder J] {d q B ε : ℝ} {u : ℝ → ℝ}

private theorem chord (hc : ConcaveOn ℝ (Set.Icc 0 B) u) {a b t : ℝ}
    (na : 0 ≤ a) (ab : a < b) (bb : b ≤ B) (lo : a ≤ t) (hi : t ≤ b) :
    u a + (u b - u a) / (b - a) * (t - a) ≤ u t := by
  let p := (t - a) / (b - a)
  have diff := sub_pos.mpr ab
  have pos : 0 ≤ p := div_nonneg (sub_nonneg.mpr lo) diff.le
  have le : p ≤ 1 := (div_le_one diff).mpr (sub_le_sub_right hi a)
  have h := hc.2 (show a ∈ Set.Icc 0 B from ⟨na, ab.le.trans bb⟩)
    (show b ∈ Set.Icc 0 B from ⟨na.trans ab.le, bb⟩)
    (sub_nonneg.mpr le) pos (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  have eq : (1 - p) * a + p * b = t := by
    have e : p * (b - a) = t - a := div_mul_cancel₀ _ diff.ne'
    linarith
  rw [eq] at h
  exact le_trans (le_of_eq (by unfold p; ring)) h

/-- On a positive uniform grid of a compact interval the chord slopes of a concave function decrease
in order of use. -/
theorem rate_monotone (hd : 0 < d) (width : ∑ _ : J, d = B)
    (hc : ConcaveOn ℝ (Set.Icc 0 B) u) : Monotone (rate (J := J) d u) := by
  intro i j ij
  rcases ij.eq_or_lt with rfl | lt
  · exact le_rfl
  have e := precedes hd.le lt
  obtain ⟨nz, l, _⟩ := endpoints hd.le j
  obtain ⟨_, r, ub⟩ := endpoints hd.le i
  have m : left d j < right d i := (l.trans e).trans_lt (by rw [step]; linarith)
  have a := chord hc nz m (ub.trans_eq width) l (e.trans r)
  have b := chord hc nz m (ub.trans_eq width) (l.trans e) r
  have eq := div_mul_cancel₀ (u (right d i) - u (left d j)) (sub_pos.mpr m).ne'
  unfold rate
  apply div_le_div_of_nonneg_right _ hd.le
  rw [step d i] at a b eq ⊢
  rw [step d j] at a ⊢
  linarith

/-- If utility varies by at most ε over distances up to the grid width, the interpolated concave
return including its constant lies between utility minus ε and utility. -/
theorem approximation [Nonempty J] (hd : 0 < d) (width : ∑ _ : J, d = B)
    (hc : ConcaveOn ℝ (Set.Icc 0 B) u)
    (small : ∀ a ∈ Set.Icc 0 B, ∀ b ∈ Set.Icc 0 B, |a - b| ≤ d → u a - ε ≤ u b)
    (hq : q ∈ Set.Icc 0 B) :
    let v := curve (fun _ : J => d) (rate d u) q + u 0
    u q - ε ≤ v ∧ v ≤ u q := by
  obtain ⟨j, low, high⟩ := bracket (J := J) hq.1 (hq.2.trans_eq width.symm)
  obtain ⟨nz, le, ub⟩ := endpoints hd.le j
  have r := ub.trans_eq width
  have diff : right d j - left d j = d := by rw [step, add_sub_cancel_right]
  have lt : left d j < right d j := sub_pos.mp (diff.symm ▸ hd)
  dsimp only
  rw [interpolate hd hq.1 u low high, rate]
  refine ⟨?_, by simpa only [diff] using chord hc nz lt r low high⟩
  have a := small q hq (left d j) ⟨nz, le.trans r⟩ (by rw [abs_le]; constructor <;> linarith)
  have b := small q hq (right d j) ⟨nz.trans le, r⟩ (by rw [abs_le]; constructor <;> linarith)
  have val := div_mul_cancel₀ (u (right d j) - u (left d j)) hd.ne'
  rcases le_total (u (left d j)) (u (right d j)) with e | e
  · exact a.trans (le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (sub_nonneg.mpr e) hd.le) (sub_nonneg.mpr low)))
  · have cmp := mul_le_mul_of_nonpos_left (show q - left d j ≤ d by linarith)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) hd.le)
    linarith

end
end Vohra.Polymatroid.Grid
