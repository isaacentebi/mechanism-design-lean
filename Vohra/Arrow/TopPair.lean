module

public import Vohra.Arrow.Candidacy

@[expose] public section

namespace Vohra.Arrow.Choice

variable {I A : Type} {x y : A} {S : Set I} {P Q : Profile I A}
  {f : Rule I A} {g : A → Rule I A}

def TopPair (S : Set I) (x y : A) (P : Profile I A) :=
  Above P {x, y} ∧ votes id P x y = S

/- Definition 2.2.7 uses an actual profile with the specified pair
at the top of every ballot and exactly S supporting x over y. -/
open Classical in
noncomputable def pairDecision (f : Rule I A) : Decisions I A :=
  fun x y S => if x ≠ y ∧ ∃ P, TopPair S x y P ∧ f P = x then 1 else 0

variable [Finite A]

/-- For a finite field of at least three candidates, if all strict voter profiles are allowed,
one eligible winner depends only on how voters rank those running, a unanimous favorite wins
in the full field and no candidate can gain by leaving under any strict ranking that puts them
first, any two profiles with distinct x and y in the top two places on every ballot and the
same voters preferring x to y give the same winner (2.2.6). -/
theorem Stable.top_pair (h : Stable f g) (t : Three A) (e : x ≠ y)
    (a : TopPair S x y P) (b : TopPair S x y Q) : f P = f Q := by
  have pair {U : Profile I A} (u : TopPair S x y U) : f U = x ∨ f U = y :=
    (h.pareto t).above ⟨x, by simp⟩ u.1
  have eq := a.2.trans b.2.symm
  rcases pair a with pa|pa <;> rcases pair b with qb|qb
  · exact pa.trans qb.symm
  · exact h.coherent t P Q (by rw [pa, qb, eq])
  · exact h.coherent t P Q (by rw [pa, qb, votes_reverse id P e, votes_reverse id Q e, eq])
  · exact pa.trans qb.symm

private theorem agrees (h : Stable f g) (t : Three A) :
    pairDecision f = Domain.encode (joint id) (ranking (h.pareto t) (h.coherent t)) := by
  classical
  funext x y S
  have equiv : (x ≠ y ∧ ∃ P, TopPair S x y P ∧ f P = x) ↔
      ∃ P, votes id (joint id P) x y = S ∧ Beats f P x y := by
    constructor
    · rintro ⟨ne,P,⟨_,eq⟩,k⟩
      exact ⟨P,eq,ne,P,k,rfl⟩
    rintro ⟨P,eq,e,Q,hq,ev⟩
    let s : Set A := {x,y}
    have a : x ∈ s := by simp [s]
    have b : y ∈ s := by simp [s]
    have votes' := raise_votes P a b
    refine ⟨e,raise s P,⟨raise_above s P, votes'.trans eq⟩,?_⟩
    have pair : f (raise s P) = x ∨ f (raise s P) = y :=
      (h.pareto t).above ⟨x,a⟩ (raise_above s P)
    rcases pair with k|k
    · exact k
    exact (h.coherent t Q (raise s P) (by rw [hq, k, ev, votes'])).symm.trans hq
  simp only [pairDecision, Domain.encode, ranking, equiv]
  congr 1

/-- For a finite field of at least three candidates, if all strict voter profiles are allowed,
one eligible winner depends only on how voters rank those running, a unanimous favorite wins
in the full field and no candidate can gain by leaving under any strict ranking that puts them
first, recording which side can win each split with that pair in the top two places on every
ballot respects unanimity, picks one side per pair and rules out three-way cycles (2.2.8). -/
theorem Stable.pair_program (h : Stable f g) (t : Three A) : IP id (pairDecision f) := by
  rw [agrees h t]
  exact (ranking_arrovian (h.pareto t) (h.coherent t)).toIP.1

end Vohra.Arrow.Choice
