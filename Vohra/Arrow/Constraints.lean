module

public import Vohra.Arrow.Program

@[expose] public section

/-! The decisiveness implications on a restricted common domain (§2.1).
Pairwise decisions on fictitious votes are filled in with the unanimous
answer when the domain permits only one ordering of the pair. -/

namespace Vohra.Arrow

variable {A R I : Type} {x y z : A} {b : R → Ranking A} {d : Decisions I A}
  {p q : R}

open Classical in
noncomputable def fill (b : R → Ranking A) (d : Decisions I A) : Decisions I A :=
  fun x y S => if ∃ p, (b p).pref x y then
    if ∃ q, (b q).pref y x then d x y S else 1
  else 0

private theorem ne_of_pref (a : (b p).pref x y) : x ≠ y :=
  fun k => (b p).irrefl y (k ▸ a)

private theorem all_of_no_reverse (e : x ≠ y) (h : ¬∃ r, (b r).pref y x) (r : R) :
    (b r).pref x y := ((b r).total e).resolve_right (fun k => h ⟨r,k⟩)

/-- Filling in unreachable coalitions on a common ranking domain
preserves the integer decision for every attainable pairwise vote. -/
theorem fill_votes (h : IP b d) (P : I → R) (e : x ≠ y) :
    fill b d x y (votes b P x y) = d x y (votes b P x y) := by
  classical
  unfold fill
  split
  · split
    · rfl
    · next no => exact (h.unanimous P x y e (fun i => all_of_no_reverse e no (P i))).symm
  · next no =>
      have k := h.unanimous P y x e.symm (fun i => all_of_no_reverse e.symm no (P i))
      have c := h.complement P x y e
      change d x y (votes b P x y) + _ = 1 at c
      omega

open Classical in
private noncomputable def splitVotes (S : Set I) (p q : R) := fun i => if i ∈ S then p else q

private theorem mixed (S : Set I) (a : (b p).pref x y) (u : (b q).pref y x) :
    votes b (splitVotes S p q) x y = S := by
  classical
  ext i
  by_cases k : i ∈ S
  · simp [votes, splitVotes, k, a]
  · simp [votes, splitVotes, k, (b q).asymm u]

private theorem mixed_bound (h : IP b d) (S : Set I) (a : (b p).pref x y) (u : (b q).pref y x) :
    d x y S + d y x Sᶜ = 1 := by
  have E := h.complement (splitVotes S p q) x y (ne_of_pref a)
  change d x y (votes b _ x y) + d y x (votes b _ y x) = 1 at E
  rwa [votes_reverse _ _ (ne_of_pref a), mixed S a u] at E

/-- On a nonempty domain the filled decision and its opposite for
the complementary set sum to one, even for unanimous pairs. -/
theorem fill_complement [Nonempty R] (h : IP b d) (S : Set I) (e : x ≠ y) :
    fill b d x y S + fill b d y x Sᶜ = 1 := by
  classical
  by_cases a : ∃ p, (b p).pref x y
  · by_cases c : ∃ q, (b q).pref y x
    · simp only [fill, ite_eq_left a, ite_eq_left c]
      obtain ⟨p,hp⟩ := a
      obtain ⟨q,hq⟩ := c
      exact mixed_bound h S hp hq
    · simp [fill, a, c]
  · have c : ∃ q, (b q).pref y x :=
      ⟨Classical.arbitrary R, all_of_no_reverse e.symm a _⟩
    simp [fill, a, c]

private theorem filled_mixed (S : Set I) (a : (b p).pref x y) (u : (b q).pref y x) :
    fill b d x y S = d x y (votes b (splitVotes S p q) x y) := by
  rw [mixed S a u, fill, ite_eq_left ⟨p,a⟩, ite_eq_left ⟨q,u⟩]

private theorem filled_le (h : IP b d) (S : Set I) (a : (b p).pref x y) (q : R) :
    fill b d x y S ≤ d x y (votes b (splitVotes S p q) x y) := by
  classical
  let : Nonempty R := ⟨p⟩
  rcases (b q).total (ne_of_pref a) with k|k
  · have uni : d x y (votes b (splitVotes S p q) x y) = 1 := by
      apply h.unanimous _ _ _ (ne_of_pref a)
      intro i
      simp only [joint, splitVotes]
      split <;> assumption
    rw [uni]
    have := fill_complement h S (ne_of_pref a)
    omega
  · exact (filled_mixed S a k).le

private theorem triangle_le (h : IP b d) (P : I → R) (a : (b p).pref x y) (c : (b p).pref y z) :
    d x y (votes b P x y) + d y z (votes b P y z) ≤ 1 + d x z (votes b P x z) := by
  have e := ne_of_pref ((b p).trans a c)
  have w := h.triangle P x y z (ne_of_pref a) (ne_of_pref c) e
  have v := h.complement P x z e
  change d x y (votes id (joint b P) x y) + d y z (votes id (joint b P) y z) ≤
    1 + d x z (votes id (joint b P) x z)
  omega

/-- Claim 2.1.1. Under (2.1)–(2.3), if both x-y-z and y-z-x are allowed,
a group's decision for x over y implies its decision for x over z,
and its decision for z over x implies its decision for y over x. -/
theorem decisiveness (h : IP b d) (a : (b p).pref x y) (c : (b p).pref y z)
    (u : (b q).pref y z) (v : (b q).pref z x) (S : Set I) :
    d x y S ≤ d x z S ∧ d z x S ≤ d y x S := by
  classical
  have ay := (b p).trans a c
  have ux := (b q).trans u v
  have first (D : Set I) : d x y D ≤ d x z D := by
    have le := triangle_le h (splitVotes D p q) a c
    have uni : d y z (votes b (splitVotes D p q) y z) = 1 := by
      apply h.unanimous _ _ _ (ne_of_pref c)
      intro i
      simp only [joint, splitVotes]
      split <;> assumption
    rw [mixed D a ux, mixed D ay v, uni] at le
    omega
  have e := mixed_bound h Sᶜ a ux
  have f := mixed_bound h Sᶜ ay v
  rw [compl_compl] at e f
  have := first Sᶜ
  exact ⟨first S, by omega⟩

/-- Claim 2.1.2. If the common domain permits x-y-z, the two
transitivity inequalities hold for each group under (2.1)–(2.3),
using the unanimous answer on pairs with only one allowed order. -/
theorem decisiveness_triangle (h : IP b d) (a : (b p).pref x y) (c : (b p).pref y z)
    (S : Set I) :
    fill b d x y S + fill b d y z S ≤ 1 + fill b d x z S ∧
    fill b d z x S ≤ fill b d z y S + fill b d y x S := by
  let : Nonempty R := ⟨p⟩
  have az := (b p).trans a c
  have first (D : Set I) : fill b d x y D + fill b d y z D ≤ 1 + fill b d x z D := by
    by_cases v : ∃ q, (b q).pref z x
    · obtain ⟨q,k⟩ := v
      rw [filled_mixed D az k]
      exact (Nat.add_le_add (filled_le h D a q) (filled_le h D c q)).trans
        (triangle_le h _ a c)
    · rw [show fill b d x z D = 1 by rw [fill, ite_eq_left ⟨p,az⟩, ite_eq_right v]]
      have := fill_complement h D (ne_of_pref a)
      have := fill_complement h D (ne_of_pref c)
      omega
  have k := first Sᶜ
  have e := fill_complement h Sᶜ (ne_of_pref a)
  have f := fill_complement h Sᶜ (ne_of_pref c)
  have g := fill_complement h Sᶜ (ne_of_pref az)
  rw [compl_compl] at e f g
  exact ⟨first S, by omega⟩

end Vohra.Arrow
