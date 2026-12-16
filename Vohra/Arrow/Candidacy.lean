module

public import Vohra.Arrow.Choice

@[expose] public section

/-! Section 2.2.1. The hypotheses and conclusion refer only to the full
ballot and to ballots after one candidate leaves. Candidate preferences
are separate from voter preferences and cannot change the voting rule. -/

namespace Vohra.Arrow.Choice

variable {I A : Type} {x y c : A}

def Top (r : Ranking A) (a : A) := ∀ b, a ≠ b → r.pref a b

def AgreeExcept (P Q : Profile I A) (c : A) :=
  ∀ i x y, x ≠ c → y ≠ c → ((P i).pref x y ↔ (Q i).pref x y)

structure Stable (f : Rule I A) (g : A → Rule I A) : Prop where
  eligible : ∀ c P, g c P ≠ c
  independent : ∀ c P Q, AgreeExcept P Q c → g c P = g c Q
  unanimous : ∀ P x, (∀ i, Top (P i) x) → f P = x
  stay : ∀ P c r, Top r c → ¬r.pref (g c P) (f P)

variable {f : Rule I A} {g : A → Rule I A} {P Q : Profile I A}

def dropLast (c : A) (P : Profile I A) := raise {c}ᶜ P

theorem drop_agrees (c : A) (P : Profile I A) : AgreeExcept P (dropLast c P) c := by
  intro i x y hx hy
  simp [dropLast, raise, Ranking.raise, hx, hy]

theorem drop_bottom (c : A) (P : Profile I A) (i : I) (hx : x ≠ c) :
    (dropLast c P i).pref x c :=
  .inl ⟨hx, fun a => a rfl⟩

/-- If all strict voter profiles are allowed, one eligible winner depends only on how voters
rank those running, a unanimous favorite wins in the full field and no candidate can gain by
leaving under any strict ranking that puts them first, withdrawing a losing candidate leaves
the winner unchanged (2.2.4). -/
theorem Stable.loser (h : Stable f g) (a : f P ≠ c) : g c P = f P := by
  classical
  by_contra b
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  let r := firstTwo c (g c P)
  have top : Top r c := by
    intro x e
    by_cases k : x = g c P
    · subst x
      exact firstTwo_pref e
    simp [r, firstTwo, Prod.Lex.toLex_lt_toLex, e.symm, k]
  apply h.stay P c r top
  simp [r, firstTwo, Prod.Lex.toLex_lt_toLex, a, h.eligible, Ne.symm b]

/-- If all strict voter profiles are allowed, one eligible winner depends only on how voters
rank those running, a unanimous favorite wins in the full field and no candidate can gain by
leaving under any strict ranking that puts them first, the winner belongs to any finite
nonempty group every voter ranks above all outsiders (2.2.5). -/
theorem Stable.above (h : Stable f g) (s : Finset A) (ne : s.Nonempty)
    (a : Above P (s : Set A)) : f P ∈ s := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp at ne
  | @insert c s hc ih =>
    by_cases e : s.Nonempty
    · have b : Above (dropLast c P) (s : Set A) := by
        intro i x hx y hy
        have k : x ≠ c := fun z => hc (z ▸ hx)
        by_cases w : y = c
        · subst y
          exact drop_bottom _ _ _ k
        exact (drop_agrees c P i x y k w).mp
          (a i x (Finset.mem_insert_of_mem hx) y (by simp [w, show y ∉ s from hy]))
      have u := ih e b
      by_contra v
      have j : f P ≠ c := fun z => v (by simp [z])
      have t : f (dropLast c P) ≠ c := fun z => hc (z ▸ u)
      have eq := h.independent c _ _ (drop_agrees c P)
      rw [h.loser j, h.loser t] at eq
      exact v (Finset.mem_insert_of_mem (eq.symm ▸ u))
    · have k := Finset.not_nonempty_iff_eq_empty.mp e
      subst s
      have win := h.unanimous P c (fun i y cy =>
        a i c (by simp) y (by simp [cy.symm]))
      simp [win]

section
variable [Finite A]

/-- For a finite field of at least three candidates, if all strict voter profiles are allowed,
one eligible winner depends only on how voters rank those running, a unanimous favorite wins
in the full field and no candidate can gain by leaving under any strict ranking that puts them
first, a single withdrawal gives the same winner as moving that candidate to last on every
ballot. -/
theorem Stable.without (h : Stable f g) (t : Three A) (c : A) (P : Profile I A) :
    g c P = f (dropLast c P) := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨x, y, _, xy, _, _⟩ := id t
  have ne : (Finset.univ.erase c).Nonempty := by
    by_cases k : x = c
    · exact ⟨y, by simp [← k, xy.symm]⟩
    · exact ⟨x, by simp [k]⟩
  have top : Above (dropLast c P) (↑(Finset.univ.erase c) : Set A) := by
    have e : (↑(Finset.univ.erase c) : Set A) = {c}ᶜ := by ext x; simp
    rw [e]
    exact raise_above {c}ᶜ P
  have diff : f (dropLast c P) ≠ c := (Finset.mem_erase.mp (h.above _ ne top)).1
  exact (h.independent c _ _ (drop_agrees c P)).trans (h.loser diff)

theorem Stable.keep (h : Stable f g) (t : Three A) (a : f P ≠ c) :
    f (dropLast c P) = f P :=
  (h.without t c P).symm.trans (h.loser a)

/-- For a finite field of at least three candidates, if all strict voter profiles are allowed,
one eligible winner depends only on how voters rank those running, a unanimous favorite wins
in the full field and no candidate can gain by leaving under any strict ranking that puts them
first, the full field never elects a candidate whom every voter ranks below the same rival. -/
theorem Stable.pareto (h : Stable f g) (t : Three A) : Pareto f := by
  classical
  let := Fintype.ofFinite A
  intro P x y e all win
  have step (s : Finset A) (a : x ∉ s) (b : y ∉ s)
      (k : ∀ i z, z ∉ s → x ≠ z → (P i).pref x z) : False := by
    induction s using Finset.induction_on generalizing P with
    | empty =>
      exact e ((h.unanimous P x (fun i z xz => k i z (by simp) xz)).symm.trans win)
    | @insert c s _ ih =>
      simp only [Finset.mem_insert, not_or] at a b
      have next := (h.keep t (show f P ≠ c by rw [win]; exact b.1)).trans win
      apply ih (P := dropLast c P) _ next a.2 b.2
      · intro i z hz xz
        by_cases u : z = c
        · subst z
          exact drop_bottom _ _ _ a.1
        exact (drop_agrees c P i x z a.1 u).mp (k i z (by simp [u, hz]) xz)
      · exact fun i => (drop_agrees c P i x y a.1 b.1).mp (all i)
  apply step ((Finset.univ.erase x).erase y) (by simp) (by simp)
  intro i z k xz
  have : z = y := by simpa [xz.symm] using k
  exact this.symm ▸ all i

/-- For a finite field of at least three candidates, if all strict voter profiles are allowed,
one eligible winner depends only on how voters rank those running, a unanimous favorite wins
in the full field and no candidate can gain by leaving under any strict ranking that puts them
first, two different full-field winners must face different vote splits in their mutual
comparison. -/
theorem Stable.coherent (h : Stable f g) (t : Three A) : Coherent f := by
  classical
  let := Fintype.ofFinite A
  intro P Q e
  have step (s : Finset A) (a : f P ∉ s) (b : f Q ∉ s)
      (k : ∀ i x y, x ∉ s → y ∉ s → ((P i).pref x y ↔ (Q i).pref x y)) :
      f P = f Q := by
    clear e
    induction s using Finset.induction_on generalizing P Q with
    | empty =>
      have : P = Q := funext fun i => Ranking.ext fun x y => k i x y (by simp) (by simp)
      rw [this]
    | @insert c s _ ih =>
      simp only [Finset.mem_insert, not_or] at a b
      rw [← h.keep t a.1, ← h.keep t b.1]
      apply ih
      · rw [h.keep t a.1]
        exact a.2
      · rw [h.keep t b.1]
        exact b.2
      · intro i x y hx hy
        by_cases u : x = c
        · subst x
          by_cases v : y = c
          · subst y
            simp [Ranking.irrefl]
          simp [(dropLast c P i).asymm (drop_bottom c P i v),
            (dropLast c Q i).asymm (drop_bottom c Q i v)]
        by_cases v : y = c
        · subst y
          simp [drop_bottom c P i u, drop_bottom c Q i u]
        exact (drop_agrees c P i x y u v).symm.trans
          ((k i x y (by simp [u, hx]) (by simp [v, hy])).trans (drop_agrees c Q i x y u v))
  by_cases same : f P = f Q
  · exact same
  apply step ((Finset.univ.erase (f P)).erase (f Q)) (by simp) (by simp)
  intro i x y hx hy
  have hx' : x = f Q ∨ x = f P := by simpa [imp_iff_not_or] using hx
  have hy' : y = f Q ∨ y = f P := by simpa [imp_iff_not_or] using hy
  have v : (P i).pref (f P) (f Q) ↔ (Q i).pref (f P) (f Q) := Set.ext_iff.mp e i
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    simp [Ranking.irrefl, (P i).reverse same, (Q i).reverse same, v]

/-- For finitely many voters and a finite field of at least three candidates, if all strict
voter profiles are allowed, one eligible winner depends only on how voters rank those running,
a unanimous favorite wins in the full field and no candidate can gain by leaving under any
strict ranking that puts them first, one fixed voter gets their favorite remaining candidate
both before and after any single withdrawal. -/
theorem candidacy [Finite I] (t : Three A) (h : Stable f g) :
    ∃ i, (∀ P, Top (P i) (f P)) ∧ ∀ c P y, y ≠ c → g c P ≠ y → (P i).pref (g c P) y := by
  obtain ⟨i, hi⟩ := dictator_of_coherent t (h.pareto t) (h.coherent t)
  refine ⟨i, hi, ?_⟩
  intro c P y yc e
  apply (drop_agrees c P i _ y (h.eligible _ _) yc).mpr
  rw [h.without t] at e ⊢
  exact hi _ _ e

end
end Vohra.Arrow.Choice
