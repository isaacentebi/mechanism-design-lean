module

public import Vohra.Network.Flow
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

/-! A measurable potential for a Borel network.

An infimum over all finite paths can involve uncountably many intermediate
vertices. We use the ordinary potential only to see that certain implications
are consistent. Lusin separation then produces a Borel set of lower bounds
closed under all these implications. -/

namespace Vohra.BayesMeasure
open MeasureTheory Network Set Function
attribute [local instance] Network.complete
noncomputable section

section Separation
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  {R : X → X → Prop}

private def step (R : X → X → Prop) (s : Set X) : Set X :=
  {y | ∃ x ∈ s, R x y}

private theorem analytic_step (hr : MeasurableSet {z : X × X | R z.1 z.2})
    {s : Set X} (hs : AnalyticSet s) : AnalyticSet (step R s) := by
  obtain ⟨Z, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
  let _ := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have hm : MeasurableSet {z : Z × X | R (g z.1) z.2} :=
    hr.preimage ((hg.measurable.comp measurable_fst).prodMk measurable_snd)
  have he : step R (range g) = Prod.snd '' {z : Z × X | R (g z.1) z.2} := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, h⟩
      exact ⟨(z,y), h, rfl⟩
    · rintro ⟨⟨z,_⟩, h, rfl⟩
      exact ⟨_, ⟨z,rfl⟩, h⟩
  rw [he]
  exact hm.analyticSet.image_of_continuous continuous_snd

-- The forbidden set consists of everything that can lead to B in finitely
-- many steps. Starting from A, separate each new image from that set.
private theorem invariant_separator (hr : MeasurableSet {z : X × X | R z.1 z.2})
    {A B U : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hau : A ⊆ U) (hub : Disjoint U B) (hu : step R U ⊆ U) :
    ∃ H, MeasurableSet H ∧ A ⊆ H ∧ Disjoint H B ∧ step R H ⊆ H := by
  let back := step (flip R)
  let bad := ⋃ n : ℕ, back^[n] B
  have hab : AnalyticSet bad := by
    apply AnalyticSet.iUnion
    intro n
    induction n with
    | zero => exact hb.analyticSet
    | succ n ih =>
      rw [iterate_succ_apply']
      exact analytic_step (R := flip R) (hr.preimage measurable_swap) ih
  have hdis : ∀ n : ℕ, Disjoint U (back^[n] B) := by
    intro n
    induction n with
    | zero => exact hub
    | succ n ih =>
      rw [iterate_succ_apply']
      apply Set.disjoint_left.mpr
      rintro x hx ⟨y,hy,hyx⟩
      exact Set.disjoint_left.mp ih (hu ⟨x,hx,hyx⟩) hy
  let Safe := {s : Set X // MeasurableSet s ∧ Disjoint s bad}
  have grow (s : Safe) : ∃ t : Safe, step R s.1 ⊆ t.1 := by
    have hd : Disjoint (step R s.1) bad := by
      apply Set.disjoint_left.mpr
      rintro y ⟨x,hx,hxy⟩ hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      apply Set.disjoint_left.mp s.2.2 hx
      apply mem_iUnion.mpr
      exact ⟨n+1, by rw [iterate_succ_apply']; exact ⟨y,hn,hxy⟩⟩
    obtain ⟨t,hst,hdt,ht⟩ :=
      (analytic_step hr s.2.1.analyticSet).measurablySeparable hab hd
    exact ⟨⟨t,ht,hdt.symm⟩,hst⟩
  choose f hf using grow
  have had : Disjoint A bad := (Set.disjoint_iUnion_right.mpr hdis).mono_left hau
  let a : Safe := ⟨A,ha,had⟩
  let H := ⋃ n : ℕ, (f^[n] a).1
  refine ⟨H, MeasurableSet.iUnion (fun n => (f^[n] a).2.1),
    subset_iUnion (fun n => (f^[n] a).1) 0, ?_, ?_⟩
  · have hb' : B ⊆ bad := subset_iUnion (fun n => back^[n] B) 0
    exact Set.disjoint_iUnion_left.mpr fun n => (f^[n] a).2.2.mono_right hb'
  · rintro y ⟨x,hx,hxy⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    exact ⟨n+1, by rw [iterate_succ_apply']; exact hf _ ⟨x,hn,hxy⟩⟩

end Separation

variable {T : Type} [MeasurableSpace T] [StandardBorelSpace T] {w : T → T → ℝ}

/-- On a complete standard Borel graph with jointly measurable real costs, zero loops and no negative finite cycle, a Borel potential exists with value zero at any chosen base vertex. -/
theorem measurable_potential (hw : Measurable (uncurry w)) (hzero : ∀ t, w t t = 0)
    (hc : NoNegative w) (a : T) :
    ∃ u : T → ℝ, Measurable u ∧ Potential w u ∧ u a = 0 := by
  let _ := upgradeStandardBorel T
  -- (i,x) asserts u i ≥ x. The inequality u i - u j ≤ w j i
  -- propagates this assertion to every lower bound y ≤ x - w j i.
  let R (x y : T × ℝ) := y.2 + w y.1 x.1 ≤ x.2
  have hr : MeasurableSet {z : (T × ℝ) × (T × ℝ) | R z.1 z.2} :=
    measurableSet_le (measurable_snd.snd.add
      (hw.comp (measurable_snd.fst.prodMk measurable_fst.fst))) measurable_fst.snd
  let A : Set (T × ℝ) := {(a,0)}
  let B : Set (T × ℝ) := {a} ×ˢ Ioi 0
  let d := Network.dist w a
  let U := {x : T × ℝ | x.2 ≤ d x.1}
  have hd : Potential w d := hc.dist_potential (connected_complete T) a
  have hda : d a = 0 := dist_self hc a
  have hau : A ⊆ U := singleton_subset_iff.mpr (show (0 : ℝ) ≤ d a from hda.ge)
  have hub : Disjoint U B := by
    apply Set.disjoint_left.mpr
    rintro ⟨t,x⟩ (hx : x ≤ d t) ⟨ht, hx'⟩
    obtain rfl : t = a := ht
    exact (not_lt.mpr (hx.trans hda.le)) hx'
  have hu : step R U ⊆ U := by
    rintro ⟨j,y⟩ ⟨⟨i,x⟩, (hx : x ≤ d i), (hy : y + w j i ≤ x)⟩
    change y ≤ d j
    linarith [hd (show j ⟶ i from ())]
  obtain ⟨H,hm,ha,hb,hclose⟩ := invariant_separator (R := R)
    hr (MeasurableSet.singleton _) ((MeasurableSet.singleton _).prod measurableSet_Ioi)
    hau hub hu
  let L (t : T) := {q : ℝ | (t,q) ∈ H}
  have prop (i j : T) {x y : ℝ} (hx : x ∈ L i) (hy : y + w j i ≤ x) : y ∈ L j :=
    hclose ⟨(i,x),hx,hy⟩
  have h0 : (0 : ℝ) ∈ L a := ha (mem_singleton _)
  have hn (t : T) : (L t).Nonempty :=
    ⟨-w t a, prop a t h0 (by simp)⟩
  have hbdd (t : T) : ∀ x ∈ L t, x ≤ w a t := by
    intro x hx
    by_contra! h
    have hm' := prop t a (y := x - w a t) hx (by simp)
    exact Set.disjoint_left.mp hb hm' ⟨rfl, sub_pos.mpr h⟩
  have hba (t : T) : BddAbove (L t) := ⟨_,hbdd t⟩
  let u := fun t => sSup (L t)
  refine ⟨u, ?_, ?_, le_antisymm ?_ (le_csSup (hba a) h0)⟩
  · apply measurable_of_Ioi
    intro c
    have he : u ⁻¹' Ioi c = ⋃ q : ℚ, {t : T | c < (q : ℝ) ∧ (t,(q : ℝ)) ∈ H} := by
      ext t
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro ht
        obtain ⟨x,hx,hcx⟩ := exists_lt_of_lt_csSup (hn t) ht
        obtain ⟨q,hcq,hqx⟩ := exists_rat_btwn hcx
        exact ⟨q,hcq,prop t t hx (by simpa only [hzero, add_zero] using hqx.le)⟩
      · rintro ⟨q,hcq,hq⟩
        exact hcq.trans_le (le_csSup (hba t) hq)
    rw [he]
    exact MeasurableSet.iUnion fun q =>
      (MeasurableSet.const _).inter (hm.preimage (measurable_id.prodMk measurable_const))
  · intro i j _
    apply sub_le_iff_le_add.mpr
    apply csSup_le (hn j)
    intro x hx
    apply sub_le_iff_le_add'.mp
    exact le_csSup (hba i) (prop j i hx (by simp))
  · exact (csSup_le (hn a) (hbdd a)).trans (hzero a).le

end
end Vohra.BayesMeasure
