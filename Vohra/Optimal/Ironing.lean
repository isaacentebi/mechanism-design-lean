module

public import Vohra.Optimal.Winner
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

/-! Section 6.2.4. Finite ironing by weighted least squares on the monotone cone.
The proof gives the virtual-surplus bound and its equality case, without
appealing to an unproved duality theorem. -/

namespace Vohra.Optimal
open Finset Filter Topology
noncomputable section
variable {T : Type} [LinearOrder T] [Fintype T]

/-- Allocation q does not separate types given the same ironed score. -/
def Pooled (w q : T → ℝ) : Prop := ∀ i j, w i = w j → q i = q j

structure Ironed (f v w : T → ℝ) : Prop where
  mono : Monotone w
  bound : ∀ q : T → ℝ, Monotone q → ∑ i, f i * v i * q i ≤ ∑ i, f i * w i * q i
  exact_on_pools : ∀ q : T → ℝ, Pooled w q → ∑ i, f i * w i * q i = ∑ i, f i * v i * q i

private def loss (f v w : T → ℝ) : ℝ := ∑ i, f i * (w i - v i)^2

private theorem clamp_sq {l u a : ℝ} (hl : l ≤ a) (hu : a ≤ u) (x : ℝ) :
    (min u (max l x) - a)^2 ≤ (x - a)^2 := by
  rcases le_total x l with h | h
  · rw [max_eq_left h, min_eq_right (hl.trans hu)]
    nlinarith
  rw [max_eq_right h]
  rcases le_total x u with h' | h'
  · rw [min_eq_right h']
  rw [min_eq_left h']
  nlinarith

private theorem best_fit {f : T → ℝ} (hf : ∀ t, 0 < f t) (v : T → ℝ) :
    ∃ w : T → ℝ, Monotone w ∧ ∀ z, Monotone z → loss f v w ≤ loss f v z := by
  rcases isEmpty_or_nonempty T with he | hn
  · exact ⟨v, fun i => isEmptyElim i, fun z _ => by simp [loss]⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ v univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ v univ_nonempty
  let S := Set.Icc (fun _ : T => v a) (fun _ : T => v b) ∩ {z | Monotone z}
  have hc : IsCompact S := isCompact_Icc.inter_right isClosed_monotone
  have hne : S.Nonempty :=
    ⟨fun _ => v a, ⟨le_rfl,fun _ => ha b (mem_univ _)⟩, monotone_const⟩
  have hcont : Continuous (loss f v) := by
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_apply i).sub continuous_const).pow 2)
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  refine ⟨w,hw.2,fun z hz => ?_⟩
  let z' := fun t => min (v b) (max (v a) (z t))
  have hz' : z' ∈ S := by
    refine ⟨⟨fun t => le_min (ha b (mem_univ _)) (le_max_left _ _),
      fun t => min_le_left _ _⟩, ?_⟩
    exact monotone_const.min (monotone_const.max hz)
  apply le_trans (hmin hz')
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (clamp_sq (ha t (mem_univ _)) (hb t (mem_univ _)) (z t)) (hf t).le

private theorem perturb {w q : T → ℝ} (hw : Monotone w)
    (h : ∀ i j, i ≤ j → w i = w j → q i ≤ q j) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, Monotone (fun i => w i + e * q i) := by
  simp only [Monotone, eventually_all]
  intro i j hij
  rcases (hw hij).eq_or_lt with he | hlt
  · have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
    exact hp.mono fun e he' => add_le_add he.le (mul_le_mul_of_nonneg_left
      (h i j hij he) he'.le)
  have cont (i : T) : ContinuousAt (fun e : ℝ => w i + e * q i) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have near := (cont i).eventually_lt (cont j) (by simpa using hlt)
  exact (near.filter_mono nhdsWithin_le_nhds).mono fun _ he => he.le

private theorem variation {f v w q : T → ℝ} (hw : Monotone w)
    (hmin : ∀ z, Monotone z → loss f v w ≤ loss f v z)
    (h : ∀ i j, i ≤ j → w i = w j → q i ≤ q j) :
    ∑ i, f i * v i * q i ≤ ∑ i, f i * w i * q i := by
  let d := (∑ i, f i * w i * q i) - ∑ i, f i * v i * q i
  let b := ∑ i, f i * (q i)^2
  by_contra! hbad
  have hd : d < 0 := sub_neg.mpr hbad
  have hc : ContinuousAt (fun e : ℝ => 2 * d + e * b) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hn : ∀ᶠ e : ℝ in 𝓝[>] 0, 2 * d + e * b < 0 :=
    (hc.eventually_lt continuousAt_const (by linarith)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hneg,hm⟩ := (hp.and (hn.and (perturb hw h))).exists
  have heq : loss f v (fun i => w i + e * q i) - loss f v w = e * (2 * d + e * b) := by
    simp only [loss, d, b, mul_sub, mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  exact (not_lt.mpr (sub_nonneg.mpr (hmin _ hm))) (heq ▸ mul_neg_of_pos_of_neg he hneg)

/-- On a finite ordered type set with positive weights, any real scores can be adjusted to be
nondecreasing without lowering the weighted sum of scores times allocations for any nondecreasing
allocation, with equality whenever types with equal adjusted scores receive equal allocations
(§6.2.4). -/
theorem ironing_exists {f : T → ℝ} (hf : ∀ t, 0 < f t) (v : T → ℝ) :
    ∃ w, Ironed f v w := by
  obtain ⟨w,hw,hmin⟩ := best_fit hf v
  refine ⟨w,hw,fun q hq => variation hw hmin (fun _ _ hij _ => hq hij), ?_⟩
  intro q hq
  have h1 := variation hw hmin (q := q) (fun i j _ he => (hq i j he).le)
  have h2 := variation hw hmin (q := fun i => -q i) (fun i j _ he => by rw [hq i j he])
  simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff] at h2
  exact le_antisymm h2 h1

end
end Vohra.Optimal
