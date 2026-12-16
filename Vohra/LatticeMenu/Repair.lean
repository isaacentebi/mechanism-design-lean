module

public import Vohra.Optimal.Virtual

@[expose] public section

/-! Pages 114–118. Types are ordered, but the allocations may lie in a partial order.
Strict increasing differences only restrict comparisons between ordered allocations.
Pairwise comparability of neighboring awards suffices for the reduction to OPT2. -/

namespace Vohra.LatticeMenu
open IC Optimal Finset
noncomputable section

variable {T A : Type} [LinearOrder T] [PartialOrder A]

/-- Every higher type values each strict increase in the allocation strictly more. -/
def StrictDifferences (v : T → A → ℝ) : Prop :=
  ∀ ⦃s t : T⦄, s < t → ∀ ⦃a b : A⦄, a < b → v s b - v s a < v t b - v t a

variable {v : T → A → ℝ} {q : T → A} {p f : T → ℝ}

/-- Under strict increasing differences on comparable bundles, raising the type weakly increases the
value of every weak increase in the bundle. -/
theorem StrictDifferences.weak (h : StrictDifferences v) {s t : T} (hst : s ≤ t)
    {a b : A} (hab : a ≤ b) : v s b - v s a ≤ v t b - v t a := by
  rcases hst.eq_or_lt with rfl | hs
  · exact le_rfl
  rcases hab.eq_or_lt with rfl | ha
  · simp
  exact (h hs ha).le

variable [Fintype T]

/-- Each pair of consecutive reports receives comparable bundles in the given partial order. -/
def ComparableNeighbors (q : T → A) : Prop :=
  ∀ s, q s ≤ q (nextType s) ∨ q (nextType s) ≤ q s

/-- With finitely many ordered types, strict increasing differences and comparable neighboring
awards, two-way neighbor incentives force the entire allocation to be nondecreasing. -/
theorem monotone_of_adjacent (h : StrictDifferences v) (hc : ComparableNeighbors q)
    (hp : Adjacent (table v q) p) : Monotone q := by
  intro s t hst
  induction s using WellFoundedGT.induction with
  | ind s ih =>
    rcases hst.eq_or_lt with rfl | hs
    · exact le_rfl
    apply le_trans _ (ih _ (lt_next hs) (next_le hs))
    rcases hc s with le | le
    · exact le
    rcases le.eq_or_lt with he | lt
    · exact he.ge
    obtain ⟨hd,hu⟩ := hp s
    unfold table at hd hu
    linarith [h (lt_next hs) lt]

/-- For nondecreasing bundles on finitely many ordered types with strict increasing differences,
truthful reporting against both neighbors implies truthful reporting against every report. -/
theorem honest_of_adjacent (h : StrictDifferences v) (hm : Monotone q)
    (hp : Adjacent (table v q) p) : Honest (table v q) p := by
  have bounds (t s : T) (hst : s ≤ t) :
      v s (q t) - v s (q s) ≤ p t - p s ∧ p t - p s ≤ v t (q t) - v t (q s) := by
    induction s using WellFoundedGT.induction with
    | ind s ih =>
      rcases hst.eq_or_lt with rfl | hs
      · simp
      obtain ⟨hl,hr⟩ := ih _ (lt_next hs) (next_le hs)
      obtain ⟨hd,hu⟩ := hp s
      unfold table at hd hu
      constructor
      · linarith [h.weak (le_next s) (hm (next_le hs))]
      · linarith [h.weak (next_le hs) (hm (le_next s))]
  intro t s
  unfold table
  rcases le_total s t with hs | hs
  · linarith [(bounds t s hs).2]
  · linarith [(bounds s t hs).1]

/-- With finite ordered types and strict increasing differences on comparable bundles, Equation 6.2
makes any nondecreasing bundle assignment truthful. -/
theorem envelope_honest (h : StrictDifferences v) (hm : Monotone q) :
    Honest (table v q) (charge v q) := by
  apply honest_of_adjacent h hm
  intro s
  unfold table
  have hh := h.weak (le_next s) (hm (le_next s))
  constructor <;> linarith [charge_step v q s]

/-- With finite ordered types, strict increasing differences and comparable neighboring bundles,
truthful prices exist exactly when the assignment is nondecreasing. -/
theorem implementable_iff (h : StrictDifferences v) (hc : ComparableNeighbors q) :
    Implementable (table v q) ↔ Monotone q := by
  constructor
  · rintro ⟨p,hp⟩
    exact monotone_of_adjacent h hc (p := p) (fun _ => ⟨hp _ _, hp _ _⟩)
  · exact fun hm => ⟨_, envelope_honest h hm⟩

/-- OPT2 weights each type's value net of the upper tail adjustment by that type's mass. -/
def objective (v : T → A → ℝ) (f : T → ℝ) (q : T → A) : ℝ :=
  ∑ t, f t * (v t (q t) - (tailMass f t / f t) * increment v q t)

omit [PartialOrder A] in
/-- For any assignment and positive masses on finitely many ordered types, the OPT2 objective equals
the weighted sum of the charges in Equation 6.2. -/
theorem objective_eq (hf : ∀ t, 0 < f t) (v : T → A → ℝ) (q : T → A) :
    objective v f q = ∑ t, f t * charge v q t := by
  rw [payment_identity]
  apply sum_congr rfl
  intro t _
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ (hf t).ne']

omit [PartialOrder A] in
/-- With positive masses on finite ordered types and zero outside utility, truthful and voluntary
charges for any assignment earn at most its OPT2 objective. -/
theorem revenue_le_objective (hf : ∀ t, 0 < f t) (hp : Honest (table v q) p)
    (hr : IR (table v q) p) : ∑ t, f t * p t ≤ objective v f q := by
  rw [objective_eq hf]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (charge_upper hp hr t) (hf t).le

/-- With finite ordered types of positive mass, values nondecreasing in type with strict increasing
differences and comparable neighboring bundles in every feasible assignment, truthful voluntary
revenue can reach a given target exactly when OPT2 can reach it. -/
theorem target_iff (feasible : (T → A) → Prop) (h : StrictDifferences v)
    (hi : ∀ a, Monotone fun t => v t a) (hc : ∀ q, feasible q → ComparableNeighbors q)
    (hf : ∀ t, 0 < f t) (b : ℝ) :
    (∃ q p, feasible q ∧ Honest (table v q) p ∧ IR (table v q) p ∧ b ≤ ∑ t, f t * p t) ↔
    ∃ q, feasible q ∧ Monotone q ∧ b ≤ objective v f q := by
  constructor
  · rintro ⟨q,p,hq,hp,hr,hb⟩
    exact ⟨q,hq,(implementable_iff h (hc q hq)).mp ⟨p,hp⟩,
      hb.trans (revenue_le_objective hf hp hr)⟩
  · rintro ⟨q,hq,hm,hb⟩
    rw [objective_eq hf] at hb
    exact ⟨q,charge v q,hq,envelope_honest h hm,
      charge_IR (fun s => sub_nonneg.mpr (hi _ (le_next s))),hb⟩

end
end Vohra.LatticeMenu
