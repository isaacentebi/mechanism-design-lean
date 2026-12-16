module

public import Vohra.Rationality.Counterexamples
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Constructed tests of the arguments on pages 161–163. -/

namespace Vohra.Rationality.Diagnostics
open Network Filter Topology
noncomputable section

/-- For (1,0) at prices (1/2, 5/4) and (0,1) at prices (1/8, 1) with budget 1, values 0 and
7/8 satisfy every affordable comparison in Equation 7.1, yet the minimum of the assigned
values plus the cost changes at the respective starting prices gives the second purchase less
than 7/8. -/
theorem interpolation_failure :
    (∀ i j, spend (prices i) (goods j) ≤ 1 → levels j - levels i ≤ costGap prices goods i j) ∧
      utility prices goods levels (fun _ => 1) (goods true) < levels true := by
  constructor
  · intro i j
    cases i <;> cases j <;> norm_num [levels, costGap, prices, goods, spend, Fintype.sum_bool]
  · apply lt_of_le_of_lt (utility_le _ _ _ _ false _)
    norm_num [plane, levels, prices, goods, spend, Fintype.sum_bool]

namespace ZeroBudget

def u (x : Bundle Unit) := Real.sqrt (x ())

private theorem concave : ConcaveOn ℝ (Set.Ici (0 : Bundle Unit)) u := by
  refine ⟨fun _ hu _ hv _ _ ha hb _ => nonneg_mix hu hv ha hb, ?_⟩
  intro x hx y hy a b ha hb e
  simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (a + b) * (a * Real.sqrt (x ()) ^ 2 + b * Real.sqrt (y ()) ^ 2) := by
      linarith [mul_nonneg (mul_nonneg ha hb)
        (sq_nonneg (Real.sqrt (x ()) - Real.sqrt (y ())))]
    _ = _ := by rw [Real.sq_sqrt (hx ()), Real.sq_sqrt (hy ()), e, one_mul]

private theorem nonsatiated : Nonsatiated u := by
  intro w hw N hN
  let f (t : ℝ) : Bundle Unit := fun k => w k + t
  have hc : Continuous f := continuous_pi fun _ => continuous_const.add continuous_id
  have ht := (hc.tendsto' 0 w (by ext; simp [f])).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, hmem, hpos⟩ := ((ht.eventually (show ∀ᶠ z in 𝓝 w, z ∈ N from hN)).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  exact ⟨f t, hmem, fun k => add_nonneg (hw k) hpos.le,
    Real.sqrt_lt_sqrt (hw ()) (lt_add_of_pos_right _ hpos)⟩

/-- For one nonnegative divisible good at price 1 and budget 0, square-root utility is concave
and locally nonsatiated and makes zero optimal within budget, yet no real multiple of cost
subtracted from utility makes zero optimal over all nonnegative quantities. -/
theorem no_multiplier :
    ConcaveOn ℝ (Set.Ici (0 : Bundle Unit)) u ∧ Nonsatiated u ∧
    Demand (fun _ : Unit => fun _ : Unit => (1 : ℝ)) (fun _ => 0) (fun _ => 0) u ∧
    ¬ ∃ s : ℝ, ∀ z : Bundle Unit, 0 ≤ z →
      u z + s * (0 - spend (fun _ => 1) z) ≤ u 0 + s * (0 - spend (fun _ : Unit => 1) 0) := by
  refine ⟨concave, nonsatiated, ⟨fun _ => by simp [spend], ?_⟩, ?_⟩
  · intro _ z hz affordable
    simp [spend] at affordable
    have eq := le_antisymm affordable (hz ())
    simp [u, eq]
  · rintro ⟨s, h⟩
    have one := h (fun _ => 1) (fun _ => zero_le_one)
    norm_num [u, spend] at one
    have hs : 0 < s := by linarith
    let a := 1 / (2 * s)
    have ha : 0 < a := one_div_pos.mpr (mul_pos (by norm_num) hs)
    have hsa : s * a = 1/2 := by
      unfold a
      rw [← mul_div_assoc, mul_one]
      exact (div_eq_div_iff (mul_pos (by norm_num) hs).ne' (by norm_num)).mpr (by ring)
    have bad := h (fun _ => a ^ 2) (fun _ => sq_nonneg _)
    simp [u, spend, Real.sqrt_sq ha.le] at bad
    linarith [congrArg (fun t => t * a) hsa]

end ZeroBudget

/-- For one nonnegative divisible good at price 1/2 and budget 2 without borrowing, one unit
maximizes square-root utility plus change and leaves money over even though four units spend
the full budget and give higher gross utility. -/
theorem higher_gross_utility :
    QuasiDemand (fun _ : Unit => fun _ : Unit => (1 / 2 : ℝ)) (fun _ => fun _ => 1)
      (fun _ => 2) ZeroBudget.u ∧
    spend (fun _ : Unit => 1 / 2) (fun _ => 1) < 2 ∧
    spend (fun _ : Unit => 1 / 2) (fun _ => 4) = 2 ∧
    ZeroBudget.u (fun _ => 1) < ZeroBudget.u (fun _ => 4) := by
  refine ⟨⟨ZeroBudget.concave, fun _ => ⟨fun _ => zero_le_one, by norm_num [spend]⟩, ?_⟩,
    by norm_num [spend], by norm_num [spend], ?_⟩
  · intro _ z hz _
    norm_num [ZeroBudget.u, spend]
    linarith [Real.sq_sqrt (hz ()), sq_nonneg (Real.sqrt (z ()) - 1)]
  · exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

namespace ZeroScale

def price (i k : Bool) : ℝ := if i = k ∨ i = false then 2 else 1

/-- Buying (1,0) at prices (2,2) and (0,1) at prices (1,2) costs 2 each time and permits a
cycle of weakly cheaper switches with a strict saving at the starting prices, yet scaling the
two rows of cost changes by 1 and 0 removes all negative cycles. -/
theorem zero_scale :
    (∀ i k, 0 < price i k) ∧ (∀ i, 0 ≤ goods i ∧ spend (price i) (goods i) = 2) ∧
    (∃ s : Bool → ℝ, (∀ i, 0 ≤ s i) ∧ (∃ i, 0 < s i) ∧ (∃ i, s i = 0) ∧
      @NoNegative Bool (complete Bool) (fun i j => s i * costGap price goods i j)) ∧
    ¬ GARP (costGap price goods) := by
  refine ⟨?_, ?_, ⟨fun i => if i then 0 else 1, ?_, ⟨false, zero_lt_one⟩, ⟨true, rfl⟩, ?_⟩, ?_⟩
  · intro i k
    unfold price
    split <;> norm_num
  · intro i
    constructor
    · intro k
      simp only [goods, Pi.zero_apply]
      split <;> norm_num
    cases i <;> norm_num [spend, price, goods, Fintype.sum_bool]
  · intro i
    cases i <;> norm_num
  · let : Quiver Bool := complete Bool
    apply Potential.noNegative (u := fun _ => 0)
    intro i j _
    cases i <;> cases j <;> norm_num [costGap, spend, price, goods, Fintype.sum_bool]
  · intro h
    obtain ⟨_, weak, strict⟩ := h.respects
    have a := strict true false (by norm_num [costGap, spend, price, goods, Fintype.sum_bool])
    have b := weak false true (by norm_num [costGap, spend, price, goods, Fintype.sum_bool])
    exact a.not_ge b

end ZeroScale
end
end Vohra.Rationality.Diagnostics
