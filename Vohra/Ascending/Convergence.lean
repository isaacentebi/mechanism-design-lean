module

public import Vohra.Ascending.Descent

@[expose] public section

/-! Compactness upgrades the arbitrarily late approximations on page 100
to convergence. Square summability gives convergence of the multipliers
themselves, in addition to convergence of the dual values. -/

namespace Vohra.Ascending.Lagrange
open Finset Filter Topology
noncomputable section

variable {I : Type} [Fintype I] {S K : Set (I → ℝ)} {F : (I → ℝ) → ℝ}
  {p g : ℕ → I → ℝ} {δ : ℕ → ℝ} {M : ℝ} {z : I → ℝ}

theorem distSq_continuous (z : I → ℝ) : Continuous (fun x => distSq x z) :=
  continuous_finsetSum _ (fun i _ => ((continuous_apply i).sub continuous_const).pow 2)

private theorem neighborhood (compact : IsCompact K) (sub : K ⊆ S) (cont : Continuous F)
    (best : ∀ x ∈ S, F z ≤ F x) {ρ : ℝ} (pos : 0 < ρ) :
    ∃ η > 0, ∀ x ∈ K, F x - F z < η → ∃ q ∈ S, F q = F z ∧ distSq x q < ρ := by
  let opt := {q ∈ S | F q = F z}
  let U := ⋃ q ∈ opt, {x | distSq x q < ρ}
  have openU : IsOpen U := isOpen_biUnion (fun q _ => isOpen_lt (distSq_continuous q) continuous_const)
  have extend {x : I → ℝ} (mem : x ∈ U) : ∃ q ∈ S, F q = F z ∧ distSq x q < ρ := by
    obtain ⟨q, hq, lt⟩ := Set.mem_iUnion₂.mp mem
    exact ⟨q, hq.1, hq.2, lt⟩
  by_cases ne : (K ∩ Uᶜ).Nonempty
  · obtain ⟨x, hx, least⟩ := (compact.inter_right openU.isClosed_compl).exists_isMinOn ne
      cont.continuousOn
    have lt : F z < F x := by
      refine (best _ (sub hx.1)).lt_of_ne fun eq => hx.2 ?_
      exact Set.mem_iUnion₂.mpr ⟨x, ⟨sub hx.1, eq.symm⟩, by simpa [distSq] using pos⟩
    refine ⟨F x - F z, sub_pos.mpr lt, fun y hy gap => extend (by_contra ?_)⟩
    intro miss
    have le : F x ≤ F y := least ⟨hy, miss⟩
    linarith
  · exact ⟨1, zero_lt_one, fun y hy _ => extend (by_contra fun miss => ne ⟨y, hy, miss⟩)⟩

/-- For bounded subgradients, vanishing nonsummable positive steps and
a compact feasible set containing the iterates, the distance to the set
of minimizers eventually falls below any positive threshold. -/
theorem Descent.approach (h : Descent S F p g δ M) (hz : z ∈ S)
    (best : ∀ x ∈ S, F z ≤ F x) (cont : Continuous F)
    (compact : IsCompact K) (sub : K ⊆ S) (inside : ∀ n, p n ∈ K) {ρ : ℝ} (pos : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ q ∈ S, F q = F z ∧ distSq (p n) q < ρ := by
  obtain ⟨η, good, near⟩ := neighborhood compact sub cont best (half_pos pos)
  have small : Tendsto (fun n => δ n * M) atTop (𝓝 0) := by
    simpa using h.steps.vanishes.mul_const M
  have sq : Tendsto (fun n => (δ n)^2 * M) atTop (𝓝 0) := by
    simpa using (h.steps.vanishes.pow 2).mul_const M
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((small.eventually_lt_const good).and (sq.eventually_lt_const (half_pos pos)))
  obtain ⟨t, start, close⟩ := h.near hz good N
  refine eventually_atTop.mpr ⟨t, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨q, hq, eq, d⟩ := near _ (inside t) close
    exact ⟨q, hq, eq, d.trans (half_lt_self pos)⟩
  | succ n le ih =>
    obtain ⟨tiny, sqtiny⟩ := hN n (start.trans le)
    have step := h.steps.positive n
    by_cases smallGap : F (p n) - F z < η
    · obtain ⟨q, hq, eq, d⟩ := near _ (inside n) smallGap
      refine ⟨q, hq, eq, ?_⟩
      have nonneg := mul_nonneg step.le (sub_nonneg.mpr (best _ (h.feasible n)))
      have dist := h.step hq n
      rw [eq] at dist
      linarith
    · obtain ⟨q, hq, eq, d⟩ := ih
      refine ⟨q, hq, eq, ?_⟩
      have dist := h.step hq n
      rw [eq] at dist
      nlinarith [mul_lt_mul_of_pos_left tiny step, mul_le_mul_of_nonneg_left (not_lt.mp smallGap) step.le]

/-- In finitely many real coordinates, if a continuous objective attains its minimum, iterates
stay in a compact feasible subset, subgradients are uniformly bounded, projection never
increases distance to any feasible point and positive steps tend to zero with infinite sum, the
projected subgradient method’s objective values converge to the minimum. -/
theorem Descent.values (h : Descent S F p g δ M) (hz : z ∈ S)
    (best : ∀ x ∈ S, F z ≤ F x) (cont : Continuous F)
    (compact : IsCompact K) (sub : K ⊆ S) (inside : ∀ n, p n ∈ K) :
    Tendsto (fun n => F (p n)) atTop (𝓝 (F z)) := by
  apply tendsto_order.mpr
  refine ⟨fun _ lt => Eventually.of_forall fun n => lt.trans_le (best _ (h.feasible n)), ?_⟩
  intro u lt
  have gap := sub_pos.mpr lt
  have small : Tendsto (fun n => δ n * M) atTop (𝓝 0) := by
    simpa using h.steps.vanishes.mul_const M
  obtain ⟨k, hk⟩ := (small.eventually_lt_const gap).exists
  have pos := h.steps.positive k
  filter_upwards [h.approach hz best cont compact sub inside (mul_pos pos gap)] with n near
  obtain ⟨q, hq, eq, d⟩ := near
  have est := h.estimate hq n pos
  rw [eq] at est
  have nn := dist_nonneg (shift (p n) (g n) (δ k)) q
  apply lt_of_mul_lt_mul_left _ pos.le
  nlinarith [mul_lt_mul_of_pos_left hk pos]

/-- In finitely many real coordinates, if a continuous objective attains its minimum, iterates
stay in a compact feasible subset, subgradients are uniformly bounded, projection never
increases distance to any feasible point and positive steps tend to zero with infinite sum but
finite sum of squares, the projected subgradient iterates converge to one minimizer. -/
theorem Descent.multipliers (h : Descent S F p g δ M) (hz : z ∈ S)
    (best : ∀ x ∈ S, F z ≤ F x) (cont : Continuous F)
    (compact : IsCompact K) (sub : K ⊆ S) (inside : ∀ n, p n ∈ K)
    {s : ℝ} (sq : Tendsto (fun n => ∑ j ∈ range n, (δ j)^2) atTop (𝓝 s)) :
    ∃ q ∈ S, F q = F z ∧ Tendsto p atTop (𝓝 q) := by
  obtain ⟨q, mem, φ, mono, limit⟩ := compact.tendsto_subseq inside
  have hq := sub mem
  have eq : F q = F z :=
    tendsto_nhds_unique ((cont.tendsto _).comp limit)
      ((h.values hz best cont compact sub inside).comp mono.tendsto_atTop)
  refine ⟨q, hq, eq, tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr ?_⟩
  intro ε pos
  have good : 0 < ε^2 / 3 := by positivity
  let U (n : ℕ) := (∑ j ∈ range n, (δ j)^2) * M
  have tail : Tendsto U atTop (𝓝 (s*M)) := sq.mul_const _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tail.eventually_const_lt
    (show s*M - ε^2/3 < s*M by linarith)).and (tail.eventually_lt_const
    (show s*M < s*M + ε^2/3 by linarith)))
  have near : Tendsto (fun n => distSq (p (φ n)) q) atTop (𝓝 0) := by
    have zero : distSq q q = 0 := by simp [distSq]
    rw [← zero]
    exact ((distSq_continuous q).tendsto q).comp limit
  obtain ⟨k, start, close⟩ := ((mono.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (near.eventually_lt_const good)).exists
  filter_upwards [eventually_ge_atTop (φ k)] with n hn
  have le : distSq (p n) q - U n ≤ distSq (p (φ k)) q - U (φ k) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      have dist := h.step hq n
      rw [eq] at dist
      have nn := mul_nonneg (h.steps.positive n).le (sub_nonneg.mpr (best _ (h.feasible n)))
      have cost : U (n+1) = U n + (δ n)^2*M := by simp [U, sum_range_succ, add_mul]
      rw [cost]
      linarith
  have coord : (p n i - q i)^2 ≤ distSq (p n) q :=
    single_le_sum (f := fun j => (p n j - q j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [Real.dist_eq]
  nlinarith [(hN n (start.trans hn)).2, (hN (φ k) start).1, sq_abs (p n i - q i)]

end
end Vohra.Ascending.Lagrange
