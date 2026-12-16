module

public import Vohra.BayesMeasure.Measurable
public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/-! Two boundaries of the measurable transfer result. Separate measurability
can fail to give measurable transfers on an ordinary standard Borel space.
For the second example a real report has a second copy, labelled by which side of a
non-Borel partition it belongs to. The labelled reports have the subspace
σ-algebras. Comparing an ordinary report to its copy forces equal prices.
Comparing labelled reports then forces a nonmeasurable price difference. -/

namespace Vohra.BayesMeasure
open MeasureTheory Network Set Function
attribute [local instance] Network.complete
noncomputable section

open Cardinal in
private theorem non_borel : ∃ A : Set ℝ, ¬ MeasurableSet A := by
  by_contra! h
  have hc : #{s : Set ℝ | MeasurableSet s} ≤ 𝔠 := by
    rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := ℝ)]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      ((le_aleph0_iff_set_countable.mpr MeasurableSpace.countable_countableGeneratingSet).trans
        aleph0_lt_continuum.le)
  have he : {s : Set ℝ | MeasurableSet s} = Set.univ := eq_univ_of_forall h
  rw [he, mk_univ, mk_set, mk_real] at hc
  exact (cantor _).not_ge hc

private def bit (A : Set ℝ) : ℝ → ℝ := A.indicator (fun _ => 1)

/-- For one risk-neutral quasilinear agent with one opponent state and types on two copies of the
real line, private values measurable separately in true type and report can fail joint
measurability, pass every finite cycle test and admit truthful charges while ruling out every
jointly measurable truthful charge rule. -/
theorem separate_counterexample :
    ∃ V : (ℝ × Bool) → (ℝ × Bool) → Unit → ℝ,
      (∀ t, Measurable (fun r => V t r ())) ∧ (∀ r, Measurable (fun t => V t r ())) ∧
      ¬ JointValues V ∧ Values (Measure.dirac ()) V ∧ NoNegative (length (Measure.dirac ()) V) ∧
      ¬ ∃ P, Measurable (uncurry P) ∧ Bayesian (Measure.dirac ()) V P := by
  obtain ⟨A,ha⟩ := non_borel
  let b (i : Bool) : ℝ := if i then 1 else 0
  let p (r : ℝ × Bool) := b r.2 * bit A r.1
  let V (t r : ℝ × Bool) (_ : Unit) : ℝ := if t.1 = r.1 then p r - p t else -1
  have mb : Measurable b := measurable_of_countable _
  have hv : Values (Measure.dirac ()) V :=
    fun _ _ => ⟨measurable_const, Integrable.of_finite⟩
  have he : interim (Measure.dirac ()) V = fun t r => V t r () := by
    funext t r
    simp [interim]
  have bounds (r) : 0 ≤ p r ∧ p r ≤ 1 := by
    rcases r with ⟨x, i⟩
    cases i <;> by_cases h : x ∈ A <;> simp [p, b, bit, h]
  have rows (t) : Measurable (fun r => V t r ()) := by
    have eq : (fun r => V t r ()) = fun r : ℝ × Bool =>
        if t.1 = r.1 then b r.2 * bit A t.1 - p t else -1 := by
      funext r
      by_cases h : t.1 = r.1 <;> simp [V, p, h]
    rw [eq]
    exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_fst)
      (((mb.comp measurable_snd).mul measurable_const).sub measurable_const) measurable_const
  have cols (r) : Measurable (fun t => V t r ()) := by
    have eq : (fun t => V t r ()) = fun t : ℝ × Bool =>
        if t.1 = r.1 then p r - b t.2 * bit A r.1 else -1 := by
      funext t
      by_cases h : t.1 = r.1 <;> simp [V, p, h]
    rw [eq]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_const.sub ((mb.comp measurable_snd).mul measurable_const)) measurable_const
  have hc : NoNegative (length (Measure.dirac ()) V) := by
    rw [← interim_iff_cycles hv, he]
    refine ⟨p, fun t r => ?_⟩
    simp only [V, ite_true, sub_self]
    split <;> linarith [(bounds t).2,(bounds r).1]
  have no : ¬ ∃ P, Measurable (uncurry P) ∧ Bayesian (Measure.dirac ()) V P := by
    rw [measurable_iff_interim hv, he]
    rintro ⟨q,hq,ho⟩
    have diff : bit A = fun x => q (x,true) - q (x,false) := by
      funext x
      have h := ho (x,true) (x,false)
      have k := ho (x,false) (x,true)
      simp [V,p,b] at h k
      linarith
    have hm : Measurable (bit A) := by
      rw [diff]
      exact (hq.comp (measurable_id.prodMk measurable_const)).sub
        (hq.comp (measurable_id.prodMk measurable_const))
    have eq : A = bit A ⁻¹' {1} := by
      ext x
      by_cases h : x ∈ A <;> simp [bit,h]
    exact ha (eq ▸ hm (MeasurableSet.singleton 1))
  exact ⟨V,rows,cols,fun hj => no ((measurable_bayesian_iff hj (fun t r => (hv t r).2)).mpr hc),
    hv,hc,no⟩

namespace Nonstandard

abbrev Report (A : Set ℝ) := ℝ ⊕ (↥A ⊕ ↥(Aᶜ))

variable {A : Set ℝ}

def key : Report A → ℝ :=
  Sum.elim id (Sum.elim Subtype.val Subtype.val)

def tag : Report A → ℝ :=
  Sum.elim (fun _ => -1) (Sum.elim (fun _ => 1) (fun _ => 0))

def value (A : Set ℝ) (t r : Report A) (_ : Unit) : ℝ :=
  if 0 ≤ tag t ∧ 0 ≤ tag r then tag r - tag t
  else if key t = key r then 0 else -1

private theorem joint (A : Set ℝ) : JointValues (value A) := by
  have mk : Measurable (key (A := A)) :=
    measurable_id.sumElim (measurable_subtypeVal.sumElim measurable_subtypeVal)
  have mt : Measurable (tag (A := A)) :=
    measurable_const.sumElim (measurable_const.sumElim measurable_const)
  exact Measurable.ite
    ((measurableSet_le measurable_const (mt.comp measurable_fst.fst)).inter
      (measurableSet_le measurable_const (mt.comp measurable_fst.snd)))
    ((mt.comp measurable_fst.snd).sub (mt.comp measurable_fst.fst))
    (Measurable.ite (measurableSet_eq_fun (mk.comp measurable_fst.fst)
      (mk.comp measurable_fst.snd)) measurable_const measurable_const)

private theorem tag_eq (t : Report A) (ht : 0 ≤ tag t) : tag t = bit A (key t) := by
  rcases t with x | x | x
  · norm_num [tag] at ht
  · exact (indicator_of_mem x.property (fun _ => (1 : ℝ))).symm
  · exact (indicator_of_notMem (show x.val ∉ A from x.property) (fun _ => (1 : ℝ))).symm

private theorem copy_exists (x : ℝ) : ∃ t : Report A, key t = x ∧ 0 ≤ tag t := by
  by_cases h : x ∈ A
  · exact ⟨.inr (.inl ⟨x,h⟩),rfl,zero_le_one⟩
  · exact ⟨.inr (.inr ⟨x,h⟩),rfl,le_rfl⟩

private theorem diagonal (t : Report A) : value A t t () = 0 := by
  simp [value]

private theorem honest (A : Set ℝ) :
    IC.Honest (fun t r => value A t r ()) (fun r => bit A (key r)) := by
  intro t r
  simp only [diagonal]
  unfold value
  split
  · next h => rw [tag_eq _ h.1, tag_eq _ h.2]; linarith
  split
  · next h => rw [h]
  · have hlo : 0 ≤ bit A (key r) := by
      unfold bit
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    have hhi : bit A (key t) ≤ 1 := by
      by_cases ht : key t ∈ A <;> simp [bit, ht]
    linarith

private theorem forced {p : Report A → ℝ} (hp : IC.Honest (fun t r => value A t r ()) p)
    (x y : ℝ) : p (.inl x) - p (.inl y) = bit A x - bit A y := by
  have eq_copy (z : ℝ) (t : Report A) (he : key t = z) : p (.inl z) = p t := by
    have hl := hp (.inl z) t
    have hr := hp t (.inl z)
    have h₁ : value A (.inl z) t () = 0 := by
      simp [value, show tag (A := A) (.inl z) = -1 from rfl, he,
        show key (A := A) (.inl z) = z from rfl]
    have h₂ : value A t (.inl z) () = 0 := by
      simp [value, show tag (A := A) (.inl z) = -1 from rfl, he,
        show key (A := A) (.inl z) = z from rfl]
    simp only [diagonal, h₁] at hl
    simp only [diagonal, h₂] at hr
    linarith
  obtain ⟨s,hs,ns⟩ := copy_exists (A := A) x
  obtain ⟨t,ht,nt⟩ := copy_exists (A := A) y
  have hl := hp s t
  have hr := hp t s
  simp only [value, ns, nt, and_self, ite_true, sub_self] at hl hr
  rw [eq_copy _ _ hs, eq_copy _ _ ht, ← hs, ← ht, ← tag_eq s ns, ← tag_eq t nt]
  linarith

private theorem no_measurable (ha : ¬ MeasurableSet A) :
    ¬ ∃ p : Report A → ℝ, Measurable p ∧ IC.Honest (fun t r => value A t r ()) p := by
  rintro ⟨p,hm,hp⟩
  have hb : Measurable (bit A) := by
    have he : bit A = fun x => p (.inl x) - p (.inl 0) + bit A 0 := by
      funext x
      rw [forced hp, sub_add_cancel]
    rw [he]
    exact ((hm.comp measurable_inl).sub measurable_const).add measurable_const
  have he : A = bit A ⁻¹' {1} := by
    ext x
    by_cases h : x ∈ A <;> simp [bit,h]
  exact ha (he ▸ hb (MeasurableSet.singleton 1))

/-- For one risk-neutral quasilinear agent with one opponent state and a report space formed by
adding copies of the reals labelled by membership in a non-Borel set, jointly measurable private
values in [−1,1] can pass every finite cycle test and admit truthful charges while ruling out every
jointly measurable truthful charge rule. -/
theorem counterexample :
    ∃ A : Set ℝ, ¬ MeasurableSet A ∧ ¬ StandardBorelSpace (Report A) ∧ JointValues (value A) ∧
      (∀ t r s, |value A t r s| ≤ 1) ∧ Values (Measure.dirac ()) (value A) ∧
      NoNegative (length (Measure.dirac ()) (value A)) ∧
      ¬ ∃ P, Measurable (uncurry P) ∧ Bayesian (Measure.dirac ()) (value A) P := by
  obtain ⟨A,ha⟩ := non_borel
  have hv := (joint A).values (μ := Measure.dirac ()) (fun _ _ => Integrable.of_finite)
  have he : interim (Measure.dirac ()) (value A) = fun t r => value A t r () := by
    funext t r
    simp [interim]
  have hc : NoNegative (length (Measure.dirac ()) (value A)) := by
    rw [← interim_iff_cycles hv, he]
    exact ⟨_,honest A⟩
  have no : ¬ ∃ P, Measurable (uncurry P) ∧ Bayesian (Measure.dirac ()) (value A) P := by
    rw [measurable_iff_interim hv, he]
    exact no_measurable ha
  refine ⟨A,ha,?_,joint A,?_,hv,hc,no⟩
  · intro h
    exact no ((measurable_bayesian_iff (joint A) (fun t r => (hv t r).2)).mpr hc)
  · intro t r s
    rcases t with x | x | x <;> rcases r with y | y | y <;>
      norm_num [value, tag] <;> split <;> norm_num

end Nonstandard
end
end Vohra.BayesMeasure
