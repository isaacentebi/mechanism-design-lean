module

public import Vohra.IC.Basic
public import Vohra.Arrow.Impossibility

@[expose] public section

/-! Section 4.2.4. The unrestricted domain is needed only for value
differences. Each agent may add a common amount to all outcome values. -/

namespace Vohra.Roberts
open Function Finset IC
noncomputable section

variable {I T A : Type}

/-- Every list of values is available up to translation by a common scalar. -/
def Rich (v : I → T → A → ℝ) :=
  ∀ i (u : A → ℝ), ∃ (t : T) (c : ℝ), ∀ a, v i t a = u a + c

def gap (v : I → T → A → ℝ) (r : I → T) (a b : A) (i : I) := v i (r i) a - v i (r i) b

variable [DecidableEq I]

structure Rule (v : I → T → A → ℝ) (g : (I → T) → A) : Prop where
  rich : Rich v
  onto : Surjective g
  pair : ∀ i r t s, slice v g i r t s + slice v g i r s t ≤
    slice v g i r t t + slice v g i r s s

variable {v : I → T → A → ℝ} {g : (I → T) → A} {a b c : A} {r s : I → T}

theorem of_dsic {P : I → (I → T) → ℝ} (hv : Rich v) (hg : Surjective g) (hp : DSIC v g P) :
    Rule v g := ⟨hv, hg, fun i r t s => by linarith [(hp i r).two_cycle s t]⟩

omit [DecidableEq I] in
theorem Rich.realize (h : Rich v) (a : A) (d : A → I → ℝ) :
    ∃ r : I → T, ∀ b, b ≠ a → ∀ i, gap v r a b i = d b i := by
  classical
  choose r z e using fun i => h i (fun b => if b = a then 0 else -d b i)
  refine ⟨r, fun b ne i => ?_⟩
  simp [gap, e, ne]

variable [Fintype I]

/-- On a product of private reports, strict improvement of the winner
against every rival for every agent preserves that winner under the
unilateral two-cycle condition. -/
theorem Rule.raise (h : Rule v g) (hr : g r = a)
    (better : ∀ i b, b ≠ a → gap v r a b i < gap v s a b i) : g s = a := by
  let change (J : Finset I) (i : I) := if i ∈ J then s i else r i
  have invariant (J : Finset I) : g (change J) = a := by
    induction J using Finset.induction_on with
    | empty => simpa [change] using hr
    | @insert i J out ih =>
      have old : update (change J) i (r i) = change J := by
        have ei : change J i = r i := by simp [change, out]
        rw [← ei, update_eq_self]
      have new : update (change J) i (s i) = change (insert i J) := by
        funext j
        by_cases k : j = i
        · subst j
          simp [change]
        simp [change, k]
      by_contra ne
      have pair := h.pair i (change J) (r i) (s i)
      simp only [slice, table, old, ih, new] at pair
      have win := better i _ ne
      unfold gap at win
      linarith
  simpa [change] using invariant univ

/-- If each of finitely many agents can report any private value vector up to a constant, every
outcome can win and swapping two types’ outcomes for one agent with other reports fixed never raises
their combined value, a distinct rival cannot replace a winner whose value advantage over that rival
strictly increases for every agent (Lemma 4.2.16). -/
theorem Rule.no_switch (h : Rule v g) (hr : g r = a) (ab : a ≠ b)
    (up : ∀ i, gap v r a b i < gap v s a b i) : g s ≠ b := by
  classical
  intro hs
  let mid (i : I) := (gap v r a b i + gap v s a b i) / 2
  let d (c : A) (i : I) := if c = b then mid i else
    max (gap v r a c i) (gap v s b c i + mid i) + 1
  obtain ⟨z, hz⟩ := h.rich.realize a d
  have zb (i : I) : gap v z a b i = mid i := by simpa [d] using hz b ab.symm i
  have left : g z = a := by
    apply h.raise hr
    intro i c ca
    by_cases k : c = b
    · subst c
      rw [zb]
      unfold mid
      linarith [up i]
    rw [hz c ca, show d c i = _ from ite_eq_right k]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have right : g z = b := by
    apply h.raise hs
    intro i c cb
    by_cases k : c = a
    · subst c
      have m := zb i
      unfold mid at m
      have u := up i
      unfold gap at *
      linarith
    have e := hz c k i
    simp only [d, ite_eq_right cb] at e
    have big := le_max_right (gap v r a c i) (gap v s b c i + mid i)
    have m := zb i
    unfold gap at e big m ⊢
    linarith
  exact ab (left.symm.trans right)

/-- Any specified vector of value differences can occur at a profile at
which the rule chooses one of the two compared alternatives. -/
theorem Rule.isolate (h : Rule v g) (ab : a ≠ b) (x : I → ℝ) :
    ∃ r, (g r = a ∨ g r = b) ∧ gap v r a b = x := by
  classical
  obtain ⟨s, hs⟩ := h.onto a
  let d (c : A) (i : I) := if c = b then x i else gap v s a c i + 1
  obtain ⟨r, hr⟩ := h.rich.realize a d
  refine ⟨r, ?_, funext fun i => by simpa [d] using hr b ab.symm i⟩
  by_cases k : g r = a
  · exact Or.inl k
  right
  by_contra ne
  apply h.no_switch hs (s := r) (Ne.symm k) _ rfl
  intro i
  simp [hr _ k, d, ne]

/-- Two strict comparison thresholds can be chained through a third outcome. -/
theorem Rule.chain (h : Rule v g) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {x y : I → ℝ} (hr : g r = a) (hs : g s = b)
    (left : ∀ i, gap v r a b i < x i) (right : ∀ i, gap v s b c i < y i) :
    ∃ z, g z = a ∧ gap v z a c = x + y := by
  classical
  let d (k : A) (i : I) := if k = b then x i else if k = c then x i + y i else gap v r a k i + 1
  obtain ⟨z, hz⟩ := h.rich.realize a d
  have zb (i : I) : gap v z a b i = x i := by simpa [d] using hz b ab.symm i
  have zc (i : I) : gap v z a c i = x i + y i := by simpa [d, bc.symm] using hz c ac.symm i
  have nb : g z ≠ b := h.no_switch hr ab fun i => (left i).trans_eq (zb i).symm
  have nc : g z ≠ c := by
    apply h.no_switch hs bc
    intro i
    have k := right i
    have p := zb i
    have q := zc i
    unfold gap at *
    linarith
  refine ⟨z, ?_, funext zc⟩
  by_contra k
  apply h.no_switch hr (s := z) (Ne.symm k) _ rfl
  intro i
  simp [hz _ k, d, nb, nc]

end
end Vohra.Roberts
