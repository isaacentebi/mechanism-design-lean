module

public import Vohra.Ascending.Payments
public import Vohra.Items.Substitutes

@[expose] public section

/-! Theorems 5.4.5–6. Distinguish the existence of successful choices
under (5.4) from guarantees for arbitrary choices. Incentives concern
deviations consistent with one fixed alternative valuation. -/

namespace Vohra.Ascending
open Finset Efficiency.Packages
noncomputable section

variable {I A B : Type} [Fintype I] [DecidableEq I]

section Packages
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  {m : A → I → B} {e : B} {v w p q : I → B → ℝ} {a b : A} {i : I} {rule other : Policy I B}

/-- This selection is for the existence proof under (5.4). It uses
marginal products, which need not be visible in the demand reports. -/
def aboveMarginal (m : A → I → B) (v : I → B → ℝ) : Policy I B :=
  fun p K => ∀ i ∈ K, marginal m v i < surplus v p i

/-- At any integral auction state satisfying the price invariant,
condition (5.4) allows an adjustment confined to buyers whose surplus
exceeds their full-market contribution whenever there is overdemand. -/
theorem asc_choice (env : Market m e v) (asc : ASC m v) : CanChoose m e v (aboveMarginal m v) := by
  intro p hp od
  let Q := univ.filter (fun i => marginal m v i < surplus v p i)
  have sub : Q ⊆ active v p := by
    intro i hi
    exact mem_active.mpr ((marginal_nonneg m env.values.nonneg i).trans_lt (mem_filter.mp hi).2)
  have no : ¬CanServe m e v p Q := by
    rintro ⟨a, ha, cover⟩
    let T := served m v p a
    have le : ∑ i ∈ univ \ T, surplus v p i ≤ ∑ i ∈ univ \ T, marginal m v i := by
      apply sum_le_sum
      intro i hi
      exact not_lt.mp fun lt => (mem_sdiff.mp hi).2 (cover (mem_filter.mpr ⟨mem_univ _, lt⟩))
    have cap := le.trans (asc T)
    rw [sum_sdiff_eq_sub (subset_univ T)] at cap
    have lt := od.strict env.values hp.normal
    unfold bound at lt
    have eq : value m v T = revenue m p + ∑ i ∈ T, surplus v p i :=
      ha.tight env.values hp.normal
    linarith
  obtain ⟨K, kq, h⟩ := exists_minimal sub no
  exact ⟨K, h, fun i hi => (mem_filter.mp (kq hi)).2⟩

variable [DecidableEq B]

theorem Path.forget {n : ℕ} (h : Path m e v rule p n q) : Path m e v unrestricted p n q := by
  induction h with
  | refl => exact .refl
  | step _ u _ ih => exact ih.step u trivial

/-- (Theorem 5.4.5, existence) In a finite bundle market with at least one assignment, freedom
to discard any buyer’s bundle and nonnegative integer values (zero for nothing), some choice of
minimally undersupplied groups using known values gives all buyers their welfare contributions
as net payoffs at clearing after unit raises from zero on all their demanded bundles exactly
when each group’s removal costs at least its members’ separate welfare losses combined. -/
theorem attainable_iff (env : Market m e v) : ASC m v ↔
    ∃ p a, Finished m e v unrestricted p a ∧
      ∀ i, v i (m a i) - p i (m a i) = marginal m v i := by
  constructor
  · intro asc
    obtain ⟨n, p, a, path, done, _⟩ := termination env (asc_choice env asc)
    refine ⟨p, a, ⟨⟨n, path.forget⟩, done⟩, fun i => ?_⟩
    have guard : Protected m e v (aboveMarginal m v) i :=
      fun _ _ _ _ h hi => h i hi
    exact guard.payoff env ⟨⟨n, path⟩, done⟩
  · rintro ⟨p, a, done, eq⟩
    have op := (done.optimal env).2
    have pay : surplus v p = marginal m v :=
      funext fun i => (Eq.symm (done.2.2 i)).trans (eq i)
    rw [pay] at op
    have h := (core_iff env.values.nonneg).mpr ⟨_, op⟩
    have r : balance m v (marginal m v) = revenue m p := by
      unfold balance
      linarith [h.total]
    exact (marginal_core_iff env.values.nonneg).mp (r.symm ▸ h)

omit [Fintype B] [Nonempty B] [DecidableEq B] in
theorem unchanged_others (m : A → I → B) (same : ∀ j, j ≠ i → w j = v j) :
    value m w (univ.erase i) = value m v (univ.erase i) := by
  have eq (z : A) : ∑ j ∈ univ.erase i, w j (m z j) = ∑ j ∈ univ.erase i, v j (m z j) :=
    sum_congr rfl fun j hj => by rw [same j (mem_erase.mp hj).1]
  obtain ⟨z, hz⟩ := attains m w (univ.erase i)
  obtain ⟨t, ht⟩ := attains m v (univ.erase i)
  exact le_antisymm ((hz.trans (eq z)).trans_le (assignment_le m v _ _))
    ((ht.trans (eq t).symm).trans_le (assignment_le m w _ _))

/-- In a finite bundle market with at least one assignment and freedom to discard any buyer’s
bundle, if one buyer consistently reports a false valuation, all others bid sincerely and all
reports are nonnegative integers (zero for nothing), clearing after unit raises from zero on
every demanded bundle of a minimally undersupplied group gives that buyer at most their true
welfare contribution as value minus price. -/
theorem deviation_bound (env : Market m e w) (same : ∀ j, j ≠ i → w j = v j)
    (fake : Finished m e w other q b) :
    v i (m b i) - q i (m b i) ≤ marginal m v i := by
  obtain ⟨eq, op⟩ := fake.optimal env
  have upper := optimal_upper env.values.nonneg op i
  have d : w i (m b i) - q i (m b i) = surplus w q i := fake.2.2 i
  have le := assignment_le m v univ b
  have others : ∑ j ∈ univ.erase i, w j (m b j) = ∑ j ∈ univ.erase i, v j (m b j) :=
    sum_congr rfl fun j hj => by rw [same j (mem_erase.mp hj).1]
  rw [marginal, eq, value_split m w i, unchanged_others m same, others] at upper
  rw [value_split m v i] at le
  unfold marginal
  linarith

/-- In a finite bundle market with at least one assignment, freedom to discard any buyer’s
bundle and nonnegative integer values (zero for nothing), if both runs clear after unit raises
from zero on every demanded bundle of a minimally undersupplied group and the honest rule
selects a buyer only while their surplus exceeds their welfare contribution, that buyer cannot
gain by one fixed false valuation of the same form while others bid sincerely. -/
theorem sincere (env : Market m e v) (guard : Protected m e v rule i)
    (honest : Finished m e v rule p a) (env' : Market m e w)
    (same : ∀ j, j ≠ i → w j = v j) (fake : Finished m e w other q b) :
    v i (m b i) - q i (m b i) ≤ v i (m a i) - p i (m a i) :=
  (deviation_bound env' same fake).trans_eq (guard.payoff env honest).symm

end Packages

section Goods
variable {G : Type} [Fintype G]

omit [Fintype I] in
theorem discard_goods : Discardable (Items.held (I := I) (G := G)) ∅ := by
  intro a S
  let z : Items.Assignment I G := fun x => (a x).bind (fun j => if j ∈ S then some j else none)
  refine ⟨z, fun i => ?_⟩
  ext x
  rw [Items.mem_held]
  unfold z
  cases h : a x with
  | none => split <;> simp [h]
  | some j =>
    by_cases same : j = i
    · subst j
      split_ifs <;> simp_all
    · split_ifs <;> simp [h, same]

variable [DecidableEq G] {v w p q : I → Items.Val G} {a b : Items.Assignment I G}
  {i : I} {rule other : Policy I (Finset G)}

theorem substitutes_low (gs : ∀ i, Items.Substitutes (v i)) (i : I) :
    LastContribution Items.held v i := by
  intro S miss
  have inter : insert i S ∩ univ.erase i = S := by
    ext j
    by_cases h : j = i <;> simp [h, miss]
  have union : insert i S ∪ univ.erase i = univ := by
    ext j
    by_cases h : j = i <;> simp [h]
  have cmp := Items.welfare_submodular gs (insert i S) (univ.erase i)
  rw [inter, union] at cmp
  unfold marginal
  linarith

/-- (Theorem 5.4.5 under gross substitutes) For finitely many buyers and goods, unsold goods
allowed and nonnegative integer gross-substitutes values for all bundles (zero for nothing),
every run clearing after unit raises from zero on every demanded bundle of a minimally
undersupplied group charges each buyer the welfare their presence costs the others, however ties
are broken. -/
theorem substitutes_vickrey (hv : Normal ∅ v) (integer : Integral v)
    (gs : ∀ i, Items.Substitutes (v i)) (done : Finished Items.held ∅ v rule p a) (i : I) :
    p i (Items.held a i) = value Items.held v (univ.erase i) -
      ∑ j ∈ univ.erase i, v j (Items.held a j) :=
  vickrey ⟨hv, integer, discard_goods⟩ (substitutes_low gs) done i

/-- (Lemma 5.4.6 under gross substitutes) For finitely many buyers and goods with unsold goods
allowed and nonnegative integer private values for all bundles with nothing worth zero, if true
values satisfy gross substitutes and others bid sincerely, no fixed false valuation of the same
form, even with complements, improves value minus charge when both runs clear after unit
increases from zero on every demanded bundle of a minimally undersupplied group. -/
theorem substitutes_sincere (hv : Normal ∅ v) (integer : Integral v)
    (gs : ∀ i, Items.Substitutes (v i)) (honest : Finished Items.held ∅ v rule p a)
    (hw : Normal ∅ w) (integer' : Integral w) (same : ∀ j, j ≠ i → w j = v j)
    (fake : Finished Items.held ∅ w other q b) :
    v i (Items.held b i) - q i (Items.held b i) ≤ v i (Items.held a i) - p i (Items.held a i) :=
  have env : Market Items.held ∅ v := ⟨hv, integer, discard_goods⟩
  sincere env (contribution_protects env (substitutes_low gs i) rule) honest
    ⟨hw, integer', discard_goods⟩ same fake

end Goods
end
end Vohra.Ascending
