module

public import Vohra.IC.Chords

@[expose] public section

namespace Vohra.IC.Geometry
open Set Filter Topology Finset
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
  {g : (K → ℝ) → (K → ℝ)} {u p : (K → ℝ) → ℝ}

abbrev dot (t z : K → ℝ) := t ⬝ᵥ z

def Subgradients (S : Set (K → ℝ)) (g : (K → ℝ) → (K → ℝ)) (u : (K → ℝ) → ℝ) :=
  ∀ s ∈ S, ∀ t ∈ S, u s + (t - s) ⬝ᵥ (g s) ≤ u t

theorem subgradients_iff : Subgradients S g u ↔ Supports S dot g u := by
  simp only [Subgradients, Supports, dot, sub_dotProduct]

/-- For fixed charges on a convex set of finite-dimensional private types, honesty maximizes the
dot product of type and allocation minus the charge exactly when truthful payoff is convex and
each assigned vector supports it from below at its type, including boundary types (corrected
4.4.1). -/
theorem subgradient_iff (hS : Convex ℝ S) :
    Obeys S dot g p ↔ ConvexOn ℝ S (rent dot g p) ∧ Subgradients S g (rent dot g p) := by
  rw [supports_iff, subgradients_iff]
  exact ⟨fun h => ⟨h.convex hS (dot_affine S), h⟩, And.right⟩

theorem Subgradients.bound (h : Subgradients S g u) {M : ℝ} (hb : ∀ s ∈ S, ∀ k, |g s k| ≤ M)
    {s t : K → ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    u s - u t ≤ ∑ k, |s k - t k| * M := by
  have b : (s - t) ⬝ᵥ g s ≤ ∑ k, |s k - t k| * M := by
    apply sum_le_sum
    intro k _
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb s hs k) (abs_nonneg _)
  have a := h s hs t ht
  rw [sub_dotProduct] at a b
  linarith

theorem Subgradients.continuous (h : Subgradients S g u) {M : ℝ}
    (hb : ∀ s ∈ S, ∀ k, |g s k| ≤ M) : ContinuousOn u S := by
  intro t ht
  let d (s : K → ℝ) := ∑ k, |s k - t k| * M
  have hc : Continuous d := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).abs.mul continuous_const
  have hz : d t = 0 := by simp [d]
  have lo : Tendsto (fun s => u t - d s) (𝓝[S] t) (𝓝 (u t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.sub hc).tendsto' t _ (by simp [hz]))
  have hi : Tendsto (fun s => u t + d s) (𝓝[S] t) (𝓝 (u t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add hc).tendsto' t _ (by simp [hz]))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have e : u t - u s ≤ d s := by simpa only [d, abs_sub_comm] using h.bound hb ht hs
    linarith
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have e : u s - u t ≤ d s := h.bound hb hs ht
    linarith

/-- For fixed charges and uniformly bounded allocations on a convex set of finite-dimensional
private types, honesty maximizes the dot product of type and allocation minus the charge exactly
when truthful payoff is continuous and convex with each assigned vector supporting it from below
at its type. -/
theorem bounded_iff (hS : Convex ℝ S) {M : ℝ} (hb : ∀ s ∈ S, ∀ k, |g s k| ≤ M) :
    Obeys S dot g p ↔ ConvexOn ℝ S (rent dot g p) ∧ ContinuousOn (rent dot g p) S ∧
      Subgradients S g (rent dot g p) := by
  rw [subgradient_iff hS]
  exact ⟨fun h => ⟨h.1, h.2.continuous hb, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

namespace Boundary

def allocation (t : ℝ) : ℝ := if t = 0 then 1 else 0
def truthfulUtility (t : ℝ) := t * allocation t

theorem zero_utility : truthfulUtility = fun _ => 0 := by
  funext t
  by_cases k : t = 0 <;> simp [truthfulUtility, allocation, k]

/-- For a buyer valuing one good at a private amount in [0,1], giving it free only at report zero
gives constant zero truthful payoff and passes every interior slope test, yet type 1 gains 1 by
claiming zero and no charges can make honesty maximize value minus charge (page 69). -/
theorem interior_insufficient :
    ContinuousOn truthfulUtility (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) truthfulUtility ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      truthfulUtility s + (t - s) * allocation s ≤ truthfulUtility t) ∧
    1 * allocation 0 - truthfulUtility 1 = 1 ∧
    ¬∃ p, HonestOn (Icc 0 1) allocation p := by
  rw [zero_utility]
  refine ⟨continuousOn_const, convexOn_const _ (convex_Icc _ _), ?_, by norm_num [allocation], ?_⟩
  · intro s hs t _
    simp [allocation, hs.1.ne']
  · rintro ⟨p, hp⟩
    have k := hp.monotone (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one
    norm_num [allocation] at k

end Boundary
end
end Vohra.IC.Geometry
