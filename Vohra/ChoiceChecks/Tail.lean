module

public import Vohra.Arrow.TopPair

@[expose] public section

/-! Claim 2.2.6. Candidates have zero-based labels, so the first candidate
of the prescribed tail in T(k) has label k. Moving that candidate last breaks
the tail when a later label exists. Restoring the first k candidates above
the rest puts the displaced candidate exactly where the induction needs it. -/

namespace Vohra.ChoiceChecks.Tail
open Vohra.Arrow Vohra.Arrow.Choice

variable {I : Type} {n k : ℕ} {x y : Fin n} {S : Set I}
  {P Q : Profile I (Fin n)} {f : Rule I (Fin n)} {g : Fin n → Rule I (Fin n)}

/-- In T(k), every candidate with label at least k must follow every smaller label. -/
def Ordered (k : ℕ) (P : Profile I (Fin n)) :=
  ∀ i (a b : Fin n), a < b → k ≤ b.val → (P i).pref a b

def restore (k : ℕ) (P : Profile I (Fin n)) := raise {a | a.val < k} P

/-- With at least one voter and strict ballots on candidates labeled from 0 to n − 1, moving c
to last on every ballot breaks the requirement that c precede every larger label whenever one
exists. -/
theorem bottom_breaks [Nonempty I] {c d : Fin n} (cd : c < d) (P : Profile I (Fin n)) :
    ¬ Ordered c.val (dropLast c P) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (dropLast c P i).asymm (h i _ _ cd cd.le) (drop_bottom c P i cd.ne.symm)

/-- On strict ballots 01324 and 10324 listed best first, 4 is last and 3 precedes 2, so moving
3 last preserves the split between the top two candidates but still fails to put 3 after all
smaller labels and before 4. -/
theorem counterexample :
    ∃ P : Profile Bool (Fin 5), TopPair {false} 0 1 P ∧ Ordered 4 P ∧ ¬ Ordered 3 P ∧
      TopPair {false} 0 1 (dropLast 3 P) ∧ ¬ Ordered 3 (dropLast 3 P) := by
  let pos (i : Bool) (a : Fin 5) : ℕ :=
    if a = 0 then (if i then 1 else 0) else if a = 1 then (if i then 0 else 1)
    else if a = 2 then 3 else if a = 3 then 2 else 4
  have inj : ∀ i a b, pos i a = pos i b → a = b := by decide
  let P (i : Bool) : Ranking (Fin 5) := {
    pref := fun a b => pos i a < pos i b
    irrefl := fun _ => lt_irrefl _
    trans := fun a b => lt_trans a b
    total := fun e => lt_or_gt_of_ne (fun eq => e (inj i _ _ eq)) }
  have top : TopPair {false} 0 1 P := by
    constructor
    · have first : ∀ i a b, (a = 0 ∨ a = 1) → b ≠ 0 → b ≠ 1 → pos i a < pos i b := by decide
      intro i a ha b hb
      simp at ha hb
      exact first i a b ha hb.1 hb.2
    · ext i
      change pos i 0 < pos i 1 ↔ i = false
      cases i <;> decide
  refine ⟨P, top, ?_, ?_, ⟨?_, ?_⟩, bottom_breaks (show (3 : Fin 5) < 4 by decide) P⟩
  · change ∀ i (a b : Fin 5), a < b → 4 ≤ b.val → pos i a < pos i b
    decide
  · intro h
    exact (by decide : ¬pos false 2 < pos false 3) (h false 2 3 (by decide) (by decide))
  · intro i a ha b hb
    have ne : a ≠ 3 := by rintro rfl; simp at ha
    by_cases last : b = 3
    · subst b
      exact drop_bottom _ _ _ ne
    exact (drop_agrees 3 P i a b ne last).mp (top.1 i a ha b hb)
  · exact (raise_votes P (s := ({3} : Set (Fin 5))ᶜ) (x := 0) (y := 1)
      (by simp) (by simp)).trans top.2

/-- For strict ballots on candidates labeled from 0 to n − 1, if every label greater than k
follows all smaller labels, moving the labels below k to the front in their original order
makes every label at least k follow all smaller labels. -/
theorem ordered_restore (t : Ordered (k + 1) P) : Ordered k (restore k P) := by
  intro i a b ab hb
  by_cases ha : a.val < k
  · exact .inl ⟨ha, not_lt_of_ge hb⟩
  exact .inr ⟨iff_of_false ha (not_lt_of_ge hb), t i a b ab (by omega)⟩

/-- For strict ballots on candidates labeled from 0 to n − 1, if every label greater than c
follows all smaller labels, moving the labels below c to the front in their original order
changes only comparisons involving c. -/
theorem agree_restore (c : Fin n) (t : Ordered (c.val + 1) P) :
    AgreeExcept P (restore c.val P) c := by
  intro i a b ha hb
  by_cases left : a < c <;> by_cases right : b < c
  · simp [restore, raise, Ranking.raise, left, right]
  · exact iff_of_true (t i a b (by omega) (by omega)) (.inl ⟨left, right⟩)
  · exact iff_of_false ((P i).asymm (t i b a (by omega) (by omega)))
      ((restore c.val P i).asymm (.inl ⟨right, left⟩))
  · simp [restore, raise, Ranking.raise, left, right]

/-- For strict ballots on candidates labeled from 0 to n − 1, if x and y have labels smaller
than k and rank above every outsider on each ballot, moving the labels below k to the front in
their original order preserves that lead and each vote between x and y. -/
theorem restore_pair (hx : x.val < k) (hy : y.val < k) (a : TopPair S x y P) :
    TopPair S x y (restore k P) := by
  let s : Set (Fin n) := {u | u.val < k}
  refine ⟨?_, (raise_votes P (show x ∈ s from hx) (show y ∈ s from hy)).trans a.2⟩
  intro i u hu v hv
  have left : u ∈ s := by rcases hu with rfl | rfl <;> assumption
  by_cases right : v ∈ s
  · exact .inr ⟨iff_of_true left right, a.1 i u hu v hv⟩
  exact .inl ⟨left, right⟩

/-- For candidates labeled from 0 to n − 1, if all strict voter profiles are allowed, one
eligible winner depends only on how voters rank those running, a unanimous favorite wins in
the full field and no candidate can gain by leaving under any strict ranking that puts them
first, moving labels below c to the front in their original order preserves the winner when
each ballot ranks x and y with labels smaller than c above all outsiders and puts every label
greater than c after all smaller labels. -/
theorem stable_step (h : Stable f g) (c : Fin n) (hx : x.val < c.val) (hy : y.val < c.val)
    (t : Ordered (c.val + 1) P) (a : TopPair S x y P) : f P = f (restore c.val P) := by
  have loses {R : Profile I (Fin n)} (top : TopPair S x y R) : f R ≠ c := by
    have win : f R ∈ ({x,y} : Finset (Fin n)) := h.above _ (by simp) (by simpa using top.1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at win
    omega
  have eq := h.independent c _ _ (agree_restore c t)
  rw [h.loser (loses a), h.loser (loses (restore_pair hx hy a))] at eq
  exact eq

private theorem base (hx : x.val = 0) (hy : y.val = 1) (t : Ordered 2 P) (u : Ordered 2 Q)
    (a : TopPair S x y P) (b : TopPair S x y Q) : P = Q := by
  funext i
  apply Ranking.ext
  have forward (r s : Fin n) (rs : r < s) : (P i).pref r s ↔ (Q i).pref r s := by
    by_cases tail : 2 ≤ s.val
    · exact iff_of_true (t i r s rs tail) (u i r s rs tail)
    have er : r = x := by omega
    have es : s = y := by omega
    rw [er, es]
    exact Set.ext_iff.mp (a.2.trans b.2.symm) i
  intro r s
  rcases lt_trichotomy r s with rs | rs | rs
  · exact forward r s rs
  · subst s
    simp [Ranking.irrefl]
  rw [(P i).reverse rs.ne, (Q i).reverse rs.ne, forward s r rs]

/-- For candidates labeled from 0 to n − 1, if all strict voter profiles are allowed, one
eligible winner depends only on how voters rank those running, a unanimous favorite wins in
the full field and no candidate can gain by leaving under any strict ranking that puts them
first, any two profiles with 0 and 1 in the top two places on every ballot and the same voters
preferring 0 to 1 give the same winner. -/
theorem repaired_induction (h : Stable f g) (hx : x.val = 0) (hy : y.val = 1)
    (a : TopPair S x y P) (b : TopPair S x y Q) : f P = f Q := by
  have step (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ n) {U V : Profile I (Fin n)}
      (t : Ordered k U) (u : Ordered k V) (w : TopPair S x y U) (v : TopPair S x y V) :
      f U = f V := by
    induction k, lo using Nat.le_induction generalizing U V with
    | base => rw [base hx hy t u w v]
    | succ k lo ih =>
      let c : Fin n := ⟨k, hi⟩
      have xc : x.val < c.val := by change x.val < k; omega
      have yc : y.val < c.val := by change y.val < k; omega
      rw [stable_step h c xc yc t w, stable_step h c xc yc u v]
      exact ih (by omega) (ordered_restore t) (ordered_restore u)
        (restore_pair xc yc w) (restore_pair xc yc v)
  have last (R : Profile I (Fin n)) : Ordered n R := by
    intro i r s _ hs
    omega
  exact step n (by omega) le_rfl (last P) (last Q) a b

end Vohra.ChoiceChecks.Tail
