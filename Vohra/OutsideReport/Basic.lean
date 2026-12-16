module

public import Vohra.IC.Basic

@[expose] public section

/-! Page 111. Rows are true types and columns are reports. The extra row
values every allocation at zero. The extra column specifies what the old
types receive by reporting the dummy, whose charge is fixed at zero. -/

namespace Vohra.OutsideReport
open IC
noncomputable section

variable {T : Type} {U : Table T ℝ} {p : T → ℝ} {q : Option T → ℝ}

/-- The extra type values nothing and the extra report gives each ordinary type t value d t. -/
def extend (U : Table T ℝ) (d : T → ℝ) : Table (Option T) ℝ
  | none, _ => 0
  | some t, none => d t
  | some t, some s => U t s

/-- Extend a schedule of charges or type weights by zero at the dummy. -/
def withZero (p : T → ℝ) : Option T → ℝ
  | none => 0
  | some t => p t

/-- With expected value less charge and a free dummy type valuing every assignment at zero,
truth is optimal throughout the extended table exactly when old types report honestly, each
earns at least its value for the dummy allocation and all old charges are nonnegative. -/
theorem extended_iff (d : T → ℝ) (hq : q none = 0) :
    Honest (extend U d) q ↔ Honest U (q ∘ some) ∧
      (∀ t, d t ≤ U t t - q (some t)) ∧ ∀ t, 0 ≤ q (some t) := by
  constructor
  · intro h
    exact ⟨fun t s => h (some t) (some s),
      fun t => by simpa [extend, hq] using h (some t) none,
      fun t => by simpa [extend, hq] using h none (some t)⟩
  · rintro ⟨h, hir, hn⟩ (_ | t) (_ | s)
    · exact le_rfl
    · simpa [extend, hq] using hn s
    · simpa [extend, hq] using hir t
    · exact h t s

/-- For any real interim table with value less charge, adding a zero-value row and column
at charge zero preserves truthfulness at the given prices exactly when the original prices
make honesty optimal, leave all truthful payoffs nonnegative and are nonnegative. -/
theorem zero_iff :
    Honest (extend U 0) (withZero p) ↔ Honest U p ∧ IR U p ∧ ∀ t, 0 ≤ p t :=
  extended_iff 0 rfl

/-- On a finite nonempty table of nonnegative gross values with truthful real charges,
adding the least truthful payoff to each charge makes honesty optimal with a free zero-value
dummy row and column, and this increase is nonnegative exactly when participation at zero
was already voluntary. -/
theorem normalize [Fintype T] [Nonempty T] (hu : ∀ t r, 0 ≤ U t r) (hp : Honest U p) :
    ∃ c : ℝ, IsLeast (Set.range (fun t => U t t - p t)) c ∧ (0 ≤ c ↔ IR U p) ∧
      Honest (extend U 0) (withZero (fun t => p t + c)) := by
  obtain ⟨c, hc, hir, s, hs⟩ := normalize_IR hp
  have hl : IsLeast (Set.range (fun t => U t t - p t)) c := by
    refine ⟨⟨s, by linarith⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    linarith [hir t]
  refine ⟨c, hl, ⟨fun h t => h.trans (hl.2 ⟨t, rfl⟩), ?_⟩, zero_iff.mpr ⟨hc, hir, ?_⟩⟩
  · intro h
    linarith [h s]
  · intro t
    linarith [hc s t, hu s t]

/-- On a finite table of nonnegative expected values, truthful charges leaving each type
at least zero net payoff can all be weakly raised to make honesty optimal with a free
zero-value dummy row and column. -/
theorem raise [Fintype T] (hu : ∀ t r, 0 ≤ U t r) (hp : Honest U p) (hir : IR U p) :
    ∃ c : ℝ, 0 ≤ c ∧ Honest (extend U 0) (withZero (fun t => p t + c)) := by
  rcases isEmpty_or_nonempty T with hempty | hne
  · refine ⟨0, le_rfl, zero_iff.mpr ?_⟩
    simp [Honest, IR]
  obtain ⟨c, _, hc, h⟩ := normalize hu hp
  exact ⟨c, hc.mpr hir, h⟩

/-- For a finite table of nonnegative expected values with unrestricted real charges,
honesty and participation at zero are jointly feasible exactly when truth can be made
optimal with a free zero-value dummy row and column. -/
theorem feasible_iff [Fintype T] (hu : ∀ t r, 0 ≤ U t r) :
    (∃ p, Honest U p ∧ IR U p) ↔ ∃ q, q none = 0 ∧ Honest (extend U 0) q := by
  constructor
  · rintro ⟨p, hp, hi⟩
    obtain ⟨c, _, h⟩ := raise hu hp hi
    exact ⟨_, rfl, h⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨hp, hi, _⟩ := (extended_iff _ hq).mp h
    exact ⟨_, hp, hi⟩

end
end Vohra.OutsideReport
