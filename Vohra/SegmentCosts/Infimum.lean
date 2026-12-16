module

public import Vohra.SegmentCosts.Ordered

@[expose] public section

/-! Page 53. On the full interval the shortest-path value in the
type graph is an infimum. For each fixed positive number of moves,
equal subdivisions attain a larger minimum between distinct types. -/

namespace Vohra.SegmentCosts
open Set IC Network Quiver
attribute [local instance] Network.complete
noncomputable section

abbrev TypeI := Icc (0:ℝ) 1
def U : Table TypeI ℝ := fun t r => t.val * r.val
def price (t : TypeI) := t.val ^ 2 / 2

/-- For a risk-neutral buyer with private value in the unit interval
who wins with the reported probability, charging half the report
squared makes honesty optimal. -/
theorem truthful : Honest U price := by
  intro t s
  unfold U price
  nlinarith [sq_nonneg (t.val - s.val)]

/-- For this private-value probability rule on the full unit interval,
the distance between any two types is their directed difference in
truthful charges, or half the difference of the squared types. -/
theorem distance (s t : TypeI) : Network.dist (arc U) s t = price t - price s := by
  have ha : Geometry.AffineValues TypeI value := by
    intro x _ y _ a b _ _ _ z
    simp only [value,smul_eq_mul]
    ring
  have hu : RevenueEquivalent U := Geometry.chord_revenue (g := id) (convex_Icc 0 1) ha
  have hp := honest_iff.mp truthful
  obtain ⟨hl,hh⟩ := (potential_bounds (connected_complete _) hp.noNegative s).2.2 _ hp t
  linarith [(revenue_types ⟨_,truthful⟩).mp hu s t]

variable {s t : TypeI}

def residual (r : Route s t) := 2 * (cost (arc U) r - (price t - price s))

private theorem step {m : TypeI} (r : Route s m) (e : m ⟶ t) :
    residual (r.cons e) = residual r + (t.val - m.val)^2 := by
  rw [residual,residual,cost_cons]
  unfold arc U price
  ring

/-- In the unit-interval probability rule, the excess cost of a path
of k steps multiplied by twice k is at least the square of the
difference between the endpoint types. -/
theorem lower (r : Route s t) :
    (t.val - s.val)^2 ≤ r.length * residual r := by
  induction r with
  | nil => simp
  | @cons m t r e ih =>
    rw [step,Quiver.Path.length_cons,Nat.cast_add,Nat.cast_one]
    cases r with
    | nil =>
      simp [residual,cost_nil]
    | @cons j m p a =>
      let n : ℝ := (p.cons a).length
      have hn : 0 < n := by simp [n]; positivity
      apply (mul_le_mul_iff_right₀ hn).mp
      change ((m.val - s.val)^2 ≤ n * _) at ih
      change _ ≤ n * ((n + 1) * _)
      linarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ n+1 by linarith),
        sq_nonneg (n*(t.val-m.val)-(m.val-s.val))]

/-- For the unit-interval probability rule, every positive step count
allows a path whose excess cost equals the squared endpoint difference
divided by twice that count. -/
theorem equal_steps (s t : TypeI) (n : ℕ) :
    ∃ r : Route s t, r.length = n + 1 ∧
      residual r = (t.val - s.val)^2 / (n+1 : ℝ) := by
  induction n generalizing t with
  | zero =>
    refine ⟨.cons .nil (),rfl,?_⟩
    rw [step]
    simp [residual]
  | succ n ih =>
    let k : ℝ := n + 1
    have hk : 0 < k := by unfold k; positivity
    have hk' : 0 < k+1 := by linarith
    let m : TypeI := ⟨(k*t.val+s.val)/(k+1),by
      constructor
      · exact div_nonneg (add_nonneg (mul_nonneg hk.le t.property.1) s.property.1) hk'.le
      · rw [div_le_iff₀ hk']
        linarith [s.property.2,mul_le_mul_of_nonneg_left t.property.2 hk.le]⟩
    obtain ⟨r,hr,he⟩ := ih m
    refine ⟨.cons r (),by simp [hr],?_⟩
    rw [step,he,Nat.cast_succ]
    change ((k*t.val+s.val)/(k+1) - s.val)^2 / k +
      (t.val - (k*t.val+s.val)/(k+1))^2 = (t.val - s.val)^2 / (k+1)
    field_simp
    ring

/-- Between any distinct types under this private-value probability
rule, every finite path costs strictly more than the distance, so
there is no shortest finite path. -/
theorem unattained (h : s ≠ t) (r : Route s t) :
    Network.dist (arc U) s t < cost (arc U) r := by
  have hh : t.val ≠ s.val := fun e => h (Subtype.ext e.symm)
  have he := (sq_pos_of_ne_zero (sub_ne_zero.mpr hh)).trans_le (lower r)
  have := pos_of_mul_pos_right he (by positivity)
  rw [distance]
  unfold residual at this
  linarith

end
end Vohra.SegmentCosts
