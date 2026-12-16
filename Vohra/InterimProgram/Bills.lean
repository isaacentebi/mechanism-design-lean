module

public import Vohra.Voluntary.Distances

@[expose] public section

/-! Pages 110–113. An interim row records expected gross values, one for
each possible report. Allow any real entries, including negative values.
Participation uses the zero outside option directly. -/

namespace Vohra.InterimProgram
open IC Network Finset
attribute [local instance] Network.complete
noncomputable section

variable {T : Type} [Fintype T] {U : Table T ℝ}

def bill (U : Table T ℝ) (t : T) : ℝ :=
  univ.inf' ⟨t, mem_univ t⟩ (fun s => U s s + dist (arc U) s t)

private theorem bill_le (U : Table T ℝ) (s t : T) :
    bill U t ≤ U s s + dist (arc U) s t :=
  inf'_le (fun s => U s s + dist (arc U) s t) (mem_univ s)

private theorem start (U : Table T ℝ) (t : T) :
    ∃ s, bill U t = U s s + dist (arc U) s t := by
  obtain ⟨s, _, h⟩ := exists_mem_eq_inf' (s := univ) ⟨t, mem_univ t⟩
    (fun s => U s s + dist (arc U) s t)
  exact ⟨s, h⟩

/-- On a finite table of real expected values with no negative cycle, charging each type the
least starting value plus distance to that type makes honesty maximize expected value less
charge and leaves every type at least zero, and no other such schedule charges any type more. -/
theorem greatest (h : NoNegative (arc U)) :
    IsGreatest {p | Honest U p ∧ IR U p} (bill U) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t s
    obtain ⟨i, hi⟩ := start U s
    have bound := h.dist_potential (connected_complete T) i (i := s) (j := t) ()
    have cap := bill_le U i t
    unfold arc at bound hi cap
    linarith
  · intro t
    have cap := bill_le U t t
    rw [dist_self h] at cap
    linarith
  · rintro p ⟨hp, hir⟩ t
    obtain ⟨s, hs⟩ := start U t
    have b := ((potential_bounds (connected_complete T) h s).2.2 p
      (honest_iff.mp hp) t).2
    linarith [hir s]

/-- For any finite table of real expected values and an outside option of zero, the computed
bills are truthful and voluntary exactly when some unrestricted real bills make honesty optimal. -/
theorem succeeds (U : Table T ℝ) :
    Honest U (bill U) ∧ IR U (bill U) ↔ Implementable U :=
  ⟨fun h => ⟨_, h.1⟩, fun h => (greatest ((rochet U).mp h)).1⟩

/-- On a finite implementable table of expected values, each highest voluntary truthful charge
equals the gross value at a type left with zero rent plus the shortest distance from it. -/
theorem source (h : NoNegative (arc U)) (t : T) :
    ∃ s, bill U s = U s s ∧ bill U t = U s s + dist (arc U) s t := by
  obtain ⟨s, hs⟩ := start U t
  obtain ⟨hp, hir⟩ := (greatest h).1
  have b := ((potential_bounds (connected_complete T) h s).2.2 _
      (honest_iff.mp hp) t).2
  exact ⟨s, by linarith [hir s], hs⟩

/-- For a fixed finite rational table admitting truthful real charges, the checker's highest
truthful charges with nonnegative payoffs coincide exactly with the real shortest-path bills. -/
theorem checker {n : ℕ} (X : Checker.Input n) (h : Implementable (Checker.realTable X)) :
    bill (Checker.realTable X) = fun t => (Checker.highest X t : ℝ) :=
  (greatest ((rochet _).mp h)).unique
    (Checker.highest_greatest ((Checker.regular_iff_implementable X).mpr h))

omit [Fintype T] in
/-- For real expected values on any set of types, a truthful schedule can extract the full
assigned value from every type exactly when no type values another report's assignment more
than the type assigned it does. -/
theorem extraction (U : Table T ℝ) :
    (∃ p, Honest U p ∧ ∀ t, p t = U t t) ↔ ∀ t s, U t s ≤ U s s := by
  constructor
  · rintro ⟨p,hp,e⟩ t s
    have cmp := hp t s
    rw [e s,e t] at cmp
    linarith
  · exact fun h => ⟨fun s => U s s, fun t s => by simpa using h t s, fun _ => rfl⟩

/-- With finite types and real expected values, the cycle test and equality of every highest
truthful voluntary bill with its assigned value are together equivalent to each column having
a largest entry on its diagonal. -/
theorem full_iff (U : Table T ℝ) :
    NoNegative (arc U) ∧ (∀ t, bill U t = U t t) ↔ ∀ t s, U t s ≤ U s s := by
  rw [← extraction]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨_, (greatest h).1.1, e⟩
  · rintro ⟨p,hp,e⟩
    have hs := (rochet U).mp ⟨_,hp⟩
    have hi : IR U p := fun t => by rw [e t]; simp
    refine ⟨hs, fun t => le_antisymm (sub_nonneg.mp ((greatest hs).1.2 t)) ?_⟩
    exact (e t).symm.le.trans ((greatest hs).2 ⟨hp, hi⟩ t)

end
end Vohra.InterimProgram
