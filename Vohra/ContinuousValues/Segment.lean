module

public import Vohra.IC.LinePrices
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-! Section 4.2.3. On the open part of a chord, a supporting slope for
each assigned outcome works for every truthful rent. Only the endpoint's
own assigned value needs a lower limit bound there. -/

namespace Vohra.IC.Geometry
open Set Filter Topology
noncomputable section

/-- A real convex function on the unit interval admits a finite supporting slope at every interior point, even when it jumps at the ends. -/
theorem interior_support {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc 0 1) f)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, ∀ y ∈ Icc (0 : ℝ) 1, (y - x) * d ≤ f y - f x := by
  let L := {m : ℝ | ∃ z ∈ Icc (0 : ℝ) 1, z < x ∧ (f x - f z) / (x - z) = m}
  have ne : L.Nonempty := ⟨_, 0, left_mem_Icc.mpr zero_le_one, hx.1, rfl⟩
  have bound (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (lt : x < y) :
      ∀ m ∈ L, m ≤ (f y - f x) / (y - x) := by
    rintro _ ⟨z, hz, lz, rfl⟩
    exact hf.slope_mono_adjacent hz hy lz lt
  have hb : BddAbove L := ⟨_, bound 1 (right_mem_Icc.mpr zero_le_one) hx.2⟩
  refine ⟨sSup L, fun y hy => ?_⟩
  rcases lt_trichotomy y x with h | rfl | h
  · have a := (div_le_iff₀ (sub_pos.mpr h)).mp
      (le_csSup hb (show (f x - f y) / (x - y) ∈ L from ⟨y, hy, h, rfl⟩))
    linarith
  · simp
  · rw [mul_comm]
    exact (le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le ne (bound y hy h))

variable {E A : Type} [AddCommGroup E] [Module ℝ E]
    {S D : Set E} {v : E → A → ℝ} {g : E → A} {u w : E → ℝ} {s t : E}

/-- Each offered value is convex on the type domain and lower semicontinuous at every report receiving it along segments from that report. -/
structure ConvexValues (S : Set E) (v : E → A → ℝ) (g : E → A) : Prop where
  convex : ∀ s ∈ S, ConvexOn ℝ S (fun t => v t (g s))
  lower : ∀ s ∈ S, ∀ t ∈ S,
    LowerSemicontinuousWithinAt (fun r => v (line s t r) (g s)) (Icc 0 1) 0

/-- If each assigned outcome’s value is convex on a real vector type domain and lower
semicontinuous along segments starting at each report receiving it, both properties persist
on every convex subset. -/
theorem ConvexValues.mono (hv : ConvexValues S v g) (sub : D ⊆ S) (hD : Convex ℝ D) :
    ConvexValues D v g :=
  ⟨fun s hs => (hv.convex s (sub hs)).subset sub hD,
   fun s hs t ht => hv.lower s (sub hs) t (sub ht)⟩

/-- Convex private values continuous on every closed segment satisfy the endpoint condition for every allocation. -/
theorem ConvexValues.of_continuous (hc : ∀ z, ConvexOn ℝ S (fun x => v x z))
    (h : ∀ s ∈ S, ∀ t ∈ S, ∀ z, ContinuousOn (fun r => v (line s t r) z) (Icc 0 1)) :
    ConvexValues S v g :=
  ⟨fun s _ => hc (g s), fun s hs t ht =>
    (h s hs t ht (g s) 0 (left_mem_Icc.mpr zero_le_one)).lowerSemicontinuousWithinAt⟩

/-- A convex real function on a convex subset of a real vector space stays convex in the
parameter on [0,1] along the straight segment between any two points in that subset. -/
theorem convex_along_line {f : E → ℝ} (hf : ConvexOn ℝ S f) (hs : s ∈ S) (ht : t ∈ S) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun r => f (line s t r)) := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap s t
  have he : ⇑l = line s t := funext (AffineMap.lineMap_apply_module s t)
  have hc := hf.comp_affineMap l
  rw [he] at hc
  exact hc.subset (fun _ hr => line_mem hf.1 hs ht hr) (convex_Icc _ _)

/-- On a convex type set, truthful rent is convex whenever every assigned private value is convex in type. -/
theorem Supports.convex_of_convex (hu : Supports S v g u) (hS : Convex ℝ S)
    (hc : ∀ s ∈ S, ConvexOn ℝ S (fun t => v t (g s))) : ConvexOn ℝ S u := by
  refine ⟨hS, ?_⟩
  intro s hs t ht a b ha hb e
  let z := a • s + b • t
  have hz : z ∈ S := hS hs ht ha hb e
  have left := mul_le_mul_of_nonneg_left (hu z hz s hs) ha
  have right := mul_le_mul_of_nonneg_left (hu z hz t ht) hb
  have val : v z (g z) ≤ a * v s (g z) + b * v t (g z) :=
    (hc z hz).2 hs ht ha hb e
  change u z ≤ a * u s + b * u t
  linarith [congrArg (fun c => c * u z) e, congrArg (fun c => c * v z (g z)) e]

/-- With convex offered values on a convex domain, any two truthful rents have constant difference on the open part of every chord, without endpoint assumptions. -/
theorem Supports.interior_unique (hu : Supports S v g u) (hw : Supports S v g w)
    (hS : Convex ℝ S) (hc : ∀ s ∈ S, ConvexOn ℝ S (fun t => v t (g s)))
    (hs : s ∈ S) (ht : t ∈ S) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    u (line s t b) - w (line s t b) = u (line s t a) - w (line s t a) := by
  let x := line s t
  have mem (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : x r ∈ S :=
    line_mem hS hs ht (Ioo_subset_Icc_self hr)
  have slope (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ∃ d : ℝ, ∀ y ∈ Icc (0 : ℝ) 1,
        (y - r) * d ≤ v (x y) (g (x r)) - v (x r) (g (x r)) :=
    interior_support (convex_along_line (hc _ (mem r hr)) hs ht) hr
  choose! d hd using slope
  have linearize (z : E → ℝ) (hz : Supports S v g z) :
      HonestOn (Ioo 0 1) d (fun r => r * d r - z (x r)) := by
    intro y hy r hr
    linarith [hz _ (mem r hr) _ (mem y hy), hd r hr y (Ioo_subset_Icc_self hy)]
  change u (x b) - w (x b) = u (x a) - w (x a)
  linarith [interval_unique ordConnected_Ioo (linearize u hu) (linearize w hw) ha hb]

/-- On a convex type set with convex offered values, truthful rent is continuous along a chord at its initial report if the value assigned there is lower semicontinuous there. -/
theorem Supports.continuous_at_report (hu : Supports S v g u) (hS : Convex ℝ S)
    (hc : ∀ s ∈ S, ConvexOn ℝ S (fun t => v t (g s))) (hs : s ∈ S) (ht : t ∈ S)
    (hl : LowerSemicontinuousWithinAt (fun r => v (line s t r) (g s)) (Icc 0 1) 0) :
    ContinuousWithinAt (fun r => u (line s t r)) (Icc 0 1) 0 := by
  apply continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr
  constructor
  · intro l lt
    simp only [line_zero] at lt
    have low := hl (l - u s + v s (g s)) (by simp only [line_zero]; linarith)
    filter_upwards [low, self_mem_nhdsWithin] with r lr hr
    linarith [hu s hs _ (line_mem hS hs ht hr)]
  · intro l lt
    have c : ContinuousWithinAt (fun r : ℝ => (1-r) * u s + r * u t) (Icc 0 1) 0 := by
      fun_prop
    have high := c.upperSemicontinuousWithinAt l (by simpa using lt)
    filter_upwards [high, self_mem_nhdsWithin] with r lr hr
    exact lt_of_le_of_lt ((hu.convex_of_convex hS hc).2 hs ht
      (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)) lr

/-- Two truthful rents for convex offered values on a convex type set have the same increment across a segment if the values assigned at its two ends are lower semicontinuous there along the segment. -/
theorem Supports.segment_unique (hu : Supports S v g u) (hw : Supports S v g w)
    (hS : Convex ℝ S) (hc : ∀ s ∈ S, ConvexOn ℝ S (fun t => v t (g s)))
    (hs : s ∈ S) (ht : t ∈ S)
    (ls : LowerSemicontinuousWithinAt (fun r => v (line s t r) (g s)) (Icc 0 1) 0)
    (lt : LowerSemicontinuousWithinAt (fun r => v (line t s r) (g t)) (Icc 0 1) 0) :
    u t - w t = u s - w s := by
  have mid {a b : E} (ha : a ∈ S) (hb : b ∈ S)
      (hl : LowerSemicontinuousWithinAt (fun r => v (line a b r) (g a)) (Icc 0 1) 0) :
      u a - w a = u (line a b (1/2)) - w (line a b (1/2)) := by
    have cont := (hu.continuous_at_report hS hc ha hb hl).sub
      (hw.continuous_at_report hS hc ha hb hl)
    have lim := (cont.mono Ioo_subset_Icc_self).tendsto
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at lim
    simp only [Pi.sub_apply, line_zero] at lim
    refine tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
    exact hu.interior_unique hw hS hc ha hb (by constructor <;> norm_num) hr
  have rev : line t s (1/2) = line s t (1/2) := by
    simp only [line, show (1 : ℝ) - 1/2 = 1/2 by norm_num, add_comm]
  rw [mid ht hs lt, mid hs ht ls, rev]

end
end Vohra.IC.Geometry
