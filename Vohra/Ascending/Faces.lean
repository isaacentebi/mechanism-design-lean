module

public import Vohra.Ascending.Convergence

@[expose] public section

/-! A finite-face argument for convergence of the actual CAP3 prices.
Choose an accumulation point with as few tight constraints as possible.
Near it every other accumulation point has the same tight constraints.
Moving within that neighborhood cannot change the component parallel
to the segment joining two such points. -/

namespace Vohra.Ascending.Lagrange
open Finset Filter Topology
noncomputable section

variable {I J : Type} [Fintype I] {K : Set (I → ℝ)}
  {p : ℕ → I → ℝ} {y z : I → ℝ}

def Accumulates (p : ℕ → I → ℝ) (y : I → ℝ) :=
  ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (p ∘ φ) atTop (𝓝 y)

omit [Fintype I] in
theorem Accumulates.value (h : Accumulates p y) {f : (I → ℝ) → ℝ} {c : ℝ}
    (cont : Continuous f) (lim : Tendsto (fun n => f (p n)) atTop (𝓝 c)) : f y = c := by
  obtain ⟨φ, top, good⟩ := h
  exact tendsto_nhds_unique ((cont.tendsto y).comp good) (lim.comp top)

private theorem distSq_pos (ne : y ≠ z) : 0 < distSq y z := by
  refine (dist_nonneg _ _).lt_of_ne fun eq => ne (funext fun i => ?_)
  have h := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun j => (y j - z j)^2) (fun _ _ => sq_nonneg _)).mp eq.symm i (mem_univ i)
  nlinarith

private theorem triangle (x y z : I → ℝ) :
    distSq x z ≤ 2*distSq x y + 2*distSq y z := by
  simp only [distSq, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 2*y i + z i)]

private theorem coordinates (h : ∀ ε > 0, ∀ᶠ n in atTop, distSq (p n) y < ε) :
    Tendsto p atTop (𝓝 y) := by
  refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [h (ε^2) (by positivity)] with n small
  have le : (p n i - y i)^2 ≤ distSq (p n) y :=
    single_le_sum (f := fun j => (p n j - y j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [Real.dist_eq]
  nlinarith [sq_abs (p n i - y i)]

private theorem dot_continuous (d : I → ℝ) : Continuous (fun x => LP.dot x d) :=
  continuous_finsetSum _ (fun _ _ => (continuous_apply _).mul continuous_const)

private theorem dot_separates (h : LP.dot y (z - y) = LP.dot z (z - y)) : y = z := by
  by_contra ne
  have gap : distSq y z = LP.dot z (z - y) - LP.dot y (z - y) := by
    rw [LP.dot, LP.dot, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  exact (distSq_pos ne).ne (by rw [gap, h, sub_self])

variable [Fintype J] {tight : (I → ℝ) → Finset J}

private theorem stable_near (closed : ∀ j, IsClosed {x | j ∈ tight x})
    (compact : IsCompact K) (y : I → ℝ) :
    ∃ r > 0, ∀ x ∈ K, distSq x y < r → tight x ⊆ tight y := by
  classical
  let bad := ⋃ j ∈ univ \ tight y, {x | j ∈ tight x}
  have cl : IsClosed bad := isClosed_biUnion_finset (fun j _ => closed j)
  have improve (x : I → ℝ) (no : x ∉ bad) : tight x ⊆ tight y := by
    intro j hj
    exact by_contra fun miss =>
      no (Set.mem_iUnion₂.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ _, miss⟩, hj⟩)
  by_cases ne : (K ∩ bad).Nonempty
  · obtain ⟨x, hx, least⟩ := (compact.inter_right cl).exists_isMinOn ne
      (distSq_continuous y).continuousOn
    have neq : x ≠ y := by
      obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp hx.2
      exact fun eq => (mem_sdiff.mp hj).2 (eq ▸ (show j ∈ tight x from hj'))
    exact ⟨_, distSq_pos neq, fun w hw small => improve w
      (fun miss => small.not_ge (least ⟨hw, miss⟩))⟩
  · exact ⟨1, zero_lt_one, fun x hx _ => improve x (fun miss => ne ⟨x, hx, miss⟩)⟩

omit [Fintype J] in
private theorem minimal_limit (tight : (I → ℝ) → Finset J)
    (compact : IsCompact K) (inside : ∀ n, p n ∈ K) :
    ∃ y, Accumulates p y ∧
      ∀ z, Accumulates p z → tight z ⊆ tight y → tight z = tight y := by
  classical
  let R (k : ℕ) := ∃ y, Accumulates p y ∧ (tight y).card = k
  have ne : ∃ k, R k := by
    obtain ⟨q, _, φ, mono, h⟩ := compact.tendsto_subseq inside
    exact ⟨_, q, ⟨φ, mono.tendsto_atTop, h⟩, rfl⟩
  obtain ⟨q, hq, eq⟩ := Nat.find_spec ne
  refine ⟨q, hq, fun w hw sub => eq_of_subset_of_card_le sub ?_⟩
  rw [eq]
  exact Nat.find_min' ne ⟨w, hw, rfl⟩

/-- A compact trajectory with vanishing moves and finitely many closed
tightness conditions converges if moves within the common face of any
two accumulation points are perpendicular to their difference. -/
theorem finite_faces (compact : IsCompact K) (inside : ∀ n, p n ∈ K)
    (tiny : ∀ ε > 0, ∀ᶠ n in atTop, distSq (p (n+1)) (p n) < ε)
    (closed : ∀ j, IsClosed {x | j ∈ tight x})
    (orthogonal : ∀ y z, Accumulates p y → Accumulates p z → tight z = tight y →
      ∀ n, tight (p n) ⊆ tight y → tight (p (n+1)) ⊆ tight y →
        LP.dot (p n) (z - y) = LP.dot (p (n+1)) (z - y)) :
    ∃ y, Accumulates p y ∧ Tendsto p atTop (𝓝 y) := by
  classical
  obtain ⟨y, hy, least⟩ := minimal_limit tight compact inside
  obtain ⟨r, hr, localFace⟩ := stable_near closed compact y
  refine ⟨y, hy, coordinates ?_⟩
  intro ε pos
  let d := min ε (r/4)
  have hd : 0 < d := lt_min pos (by positivity)
  have small : 3*d < r := by
    have : d ≤ r/4 := min_le_right _ _
    linarith
  by_contra no
  obtain ⟨φ, top, lim⟩ := hy
  have leave (k : ℕ) : ∃ t, φ k ≤ t ∧ d ≤ distSq (p t) y := by
    by_contra! h
    exact no (eventually_atTop.mpr ⟨φ k, fun t ht => (h t ht).trans_le (min_le_left _ _)⟩)
  let τ (k : ℕ) := Nat.find (leave k)
  have exit (k : ℕ) : φ k ≤ τ k ∧ d ≤ distSq (p (τ k)) y := Nat.find_spec (leave k)
  have before (k n : ℕ) (lo : φ k ≤ n) (hi : n < τ k) : distSq (p n) y < d :=
    lt_of_not_ge (fun ge => Nat.find_min (leave k) hi ⟨lo, ge⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tiny (d/2) (half_pos hd))
  have start : Tendsto (fun k => distSq (p (φ k)) y) atTop (𝓝 0) := by
    rw [← show distSq y y = 0 by simp [distSq]]
    exact ((distSq_continuous y).tendsto y).comp lim
  have stays : ∀ᶠ k in atTop, distSq (p (τ k)) y ≤ 3*d := by
    filter_upwards [top.eventually (eventually_ge_atTop N), start.eventually_lt_const hd] with k lo near
    have lt : φ k < τ k := (exit k).1.lt_of_ne (fun eq => near.not_ge (eq.symm ▸ (exit k).2))
    have step := hN (τ k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ τ k)] at step
    linarith [before k (τ k - 1) (by omega) (by omega), triangle (p (τ k)) (p (τ k - 1)) y]
  obtain ⟨z, hz, ψ, mono, sublimit⟩ := compact.tendsto_subseq (x := p ∘ τ) (fun _ => inside _)
  have hz' : Accumulates p z :=
    ⟨τ ∘ ψ, (tendsto_atTop_mono (fun k => (exit k).1) top).comp mono.tendsto_atTop, sublimit⟩
  have dz := ((distSq_continuous y).tendsto z).comp sublimit
  have lower : d ≤ distSq z y := ge_of_tendsto' dz fun k => (exit (ψ k)).2
  have upper : distSq z y ≤ 3*d := le_of_tendsto dz (mono.tendsto_atTop.eventually stays)
  have same := least z hz' (localFace z hz (upper.trans_lt small))
  have hy' : Accumulates p y := ⟨φ, top, lim⟩
  have along : ∀ᶠ k in atTop, LP.dot (p (φ k)) (z-y) = LP.dot (p (τ k)) (z-y) := by
    filter_upwards [stays] with k close
    have face (n : ℕ) (l : φ k ≤ n) (u : n ≤ τ k) : tight (p n) ⊆ tight y := by
      apply localFace _ (inside _)
      rcases u.eq_or_lt with eq | lt
      · rw [eq]
        exact close.trans_lt small
      linarith [before k n l lt]
    have eq (n : ℕ) (l : φ k ≤ n) (u : n ≤ τ k) :
        LP.dot (p (φ k)) (z-y) = LP.dot (p n) (z-y) := by
      induction n, l using Nat.le_induction with
      | base => rfl
      | succ n ln ih =>
        exact (ih (by omega)).trans (orthogonal y z hy' hz' same n
          (face n ln (by omega)) (face (n+1) (by omega) u))
    exact eq _ (exit k).1 le_rfl
  have first := ((dot_continuous (z-y)).tendsto y).comp (lim.comp mono.tendsto_atTop)
  have last := ((dot_continuous (z-y)).tendsto z).comp sublimit
  have equal : y = z := dot_separates (tendsto_nhds_unique
    (first.congr' (mono.tendsto_atTop.eventually along)) last)
  rw [← equal, show distSq y y = 0 by simp [distSq]] at lower
  exact hd.not_ge lower

end
end Vohra.Ascending.Lagrange
