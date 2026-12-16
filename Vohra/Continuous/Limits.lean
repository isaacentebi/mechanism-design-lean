module

public import Vohra.Continuous.Examples

@[expose] public section

/-! Section 6.2.7, p. 134.  A compactness argument for convergence of
mechanisms needs a specified topology and a genuinely unique optimizer. -/

namespace Vohra.Continuous
open MeasureTheory Set IC Filter
open scoped Topology
noncomputable section

/-- On a compact feasible set with a continuous objective and a unique maximizer, every feasible sequence whose objective values approach the optimum converges to that maximizer. -/
theorem tendsto_of_unique_optimum {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {R : X → ℝ} (hc : ContinuousOn R K) {z : X} (_hz : z ∈ K)
    (hu : ∀ y ∈ K, y ≠ z → R y < R z) {x : ℕ → X} (hx : ∀ n, x n ∈ K)
    (hval : Tendsto (fun n => R (x n)) atTop (𝓝 (R z))) :
    Tendsto x atTop (𝓝 z) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨O,hO,ho,hzO⟩ := mem_nhds_iff.mp hs
  have hc' := hk.diff ho
  by_cases hn : (K \ O).Nonempty
  · obtain ⟨y,hy,hymax⟩ := hc'.exists_isMaxOn hn (hc.mono sdiff_subset)
    have hlt := hu y hy.1 (fun e => hy.2 (e.symm ▸ hzO))
    filter_upwards [hval.eventually (lt_mem_nhds hlt)] with n h
    apply hO
    by_contra he
    exact h.not_ge (hymax (show x n ∈ K \ O from ⟨hx n, he⟩))
  exact Eventually.of_forall fun n => hO (by
    by_contra he
    exact hn ⟨x n, hx n, he⟩)

/-- If each approximating set lies in one compact feasible set and contains an approximation to its unique maximizer, then optimizers of the same continuous objective on those sets converge in value and in the chosen topology. -/
theorem optimizer_convergence {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {R : X → ℝ} (hc : ContinuousOn R K) {z : X} (hz : z ∈ K)
    (hu : ∀ y ∈ K, y ≠ z → R y < R z) {D : ℕ → Set X} (hsub : ∀ n, D n ⊆ K)
    {x y : ℕ → X} (hx : ∀ n, x n ∈ D n) (hmax : ∀ n, IsMaxOn R (D n) (x n))
    (hy : ∀ n, y n ∈ D n) (hlim : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => R (x n)) atTop (𝓝 (R z)) ∧ Tendsto x atTop (𝓝 z) := by
  have hx' (n : ℕ) := hsub n (hx n)
  have hyw : Tendsto y atTop (𝓝[K] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hsub n (hy n)⟩
  have hy' := (hc z hz).tendsto.comp hyw
  have hb (n : ℕ) : R (x n) ≤ R z := by
    rcases eq_or_ne (x n) z with he | he
    · exact le_of_eq (congrArg R he)
    exact (hu _ (hx' n) he).le
  have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le
    hy' tendsto_const_nhds (fun n => hmax n (hy n)) hb
  exact ⟨hv, tendsto_of_unique_optimum hk hc hz hu hx' hv⟩

def buyAtTie (t : ℝ) : ℝ := if 1 / 2 ≤ t then 1 else 0

/-- For one buyer earning private value times winning chance minus payment with value uniform on
[0,1], selling one item at ½ with either tie decision maximizes revenue among truthful lotteries
giving type zero nonnegative payoff, yet repeating the rule that sells at equality never
converges at ½ to the rule that withholds there. -/
theorem optimum_not_unique :
    HonestOn (Icc 0 1) buyAtTie (fun t => (1 / 2) * buyAtTie t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * buyAtTie t - (1 / 2) * buyAtTie t) ∧
    (∫ t, (1 / 2) * buyAtTie t ∂uniform.μ) = (∫ t, posted t ∂uniform.μ) ∧
    (∀ q p, HonestOn (Icc 0 1) q p → (∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc 0 1) →
      0 ≤ 0 * q 0 - p 0 → (∫ t, p t ∂uniform.μ) ≤ (∫ t, posted t ∂uniform.μ)) ∧
    ¬ Tendsto (fun _ : ℕ => buyAtTie (1 / 2)) atTop (𝓝 (buy (1 / 2))) := by
  refine ⟨?_, ?_, ?_, fun _ _ h hq hr => (uniform_optimum h hq hr).1, ?_⟩
  · intro t _ s _
    dsimp only [buyAtTie]
    split_ifs <;> linarith
  · intro t _
    unfold buyAtTie
    split <;> linarith
  · rw [uniform.integral_eq, uniform.integral_eq]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with t ht _
    simp only [posted, buyAtTie, buy, le_iff_lt_or_eq, Ne.symm ht, or_false]
  · intro h
    have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num [buyAtTie, buy] at this

end
end Vohra.Continuous
