module

public import Vohra.Arrow.Profiles

@[expose] public section

namespace Vohra.Arrow

def Three (A : Type) := ∃ x y z : A, x ≠ y ∧ y ≠ z ∧ x ≠ z

variable {A I : Type} {x y u v : A} {S T : Set I} {d : Decisions I A}

theorem Three.fresh (t : Three A) (a b : A) : ∃ c, a ≠ c ∧ b ≠ c := by
  obtain ⟨x, y, z, e, f, g⟩ := t
  by_contra! h
  by_cases hx : a = x
  · subst a
    exact f ((h y e).symm.trans (h z g))
  by_cases hy : a = y
  · subst a
    exact g ((h x hx).symm.trans (h z f))
  exact e ((h x hx).symm.trans (h y hy))

theorem IP.changeRight (h : IP id d) (e : x ≠ y) (f : x ≠ v)
    (a : d x y S = 1) : d x v S = 1 := by
  by_cases k : y = v
  · exact k ▸ a
  exact h.compose e k f Set.inter_subset_left Set.subset_union_left a (h.full k)

theorem IP.changeLeft (h : IP id d) (e : x ≠ y) (f : u ≠ y)
    (a : d x y S = 1) : d u y S = 1 := by
  by_cases k : u = x
  · exact k.symm ▸ a
  exact h.compose k e f Set.inter_subset_right Set.subset_union_right (h.full k) a

/-- With all strict profiles on at least three alternatives, if 0–1 decisions by pair and
exact supporters respect unanimity, pick one side per pair and avoid three-way cycles, any
group winning on one ordered pair of distinct options wins on every such pair. -/
theorem IP.neutral (h : IP id d) (t : Three A) (e : x ≠ y) (f : u ≠ v)
    (a : d x y S = 1) : d u v S = 1 := by
  by_cases k : u = y
  · obtain ⟨z, xz, uz⟩ := t.fresh x u
    exact h.changeRight uz f (h.changeLeft xz uz (h.changeRight e xz a))
  exact h.changeRight k f (h.changeLeft e k a)

theorem IP.negate (h : IP id d) (t : Three A) (e : x ≠ y) (S : Set I) :
    d x y Sᶜ = 1 ↔ d x y S ≠ 1 := by
  have := h.opposite e S
  constructor
  · intro a
    have := h.neutral t e e.symm a
    omega
  · intro k
    exact h.neutral t e.symm e (by omega : d y x Sᶜ = 1)

theorem IP.inter (h : IP id d) (t : Three A) (e : x ≠ y)
    (a : d x y S = 1) (c : d x y T = 1) : d x y (S ∩ T) = 1 := by
  obtain ⟨z, xz, yz⟩ := t.fresh x y
  exact h.compose xz yz.symm e (Set.Subset.refl _)
    (Set.inter_subset_left.trans Set.subset_union_left)
    (h.neutral t e xz a) (h.neutral t e yz.symm c)

theorem IP.empty (h : IP id d) (t : Three A) (e : x ≠ y) : d x y ∅ ≠ 1 := by
  simpa using (h.negate t e ∅).mp (by simpa using h.full e)

theorem IP.upward (h : IP id d) (t : Three A) (e : x ≠ y)
    (sub : S ⊆ T) (a : d x y S = 1) : d x y T = 1 := by
  by_contra c
  have b := h.inter t e a ((h.negate t e T).mpr c)
  have no : S ∩ Tᶜ = ∅ := Set.eq_empty_of_forall_notMem fun _ k => k.2 (sub k.1)
  exact h.empty t e (no ▸ b)

/-- For finitely many voters and all strict profiles on at least three alternatives, any 0–1
decisions by pair and exact supporters that respect unanimity, pick one side per pair and
avoid three-way cycles give a win precisely to groups containing one fixed voter. -/
theorem IP.dictator [Finite I] (h : IP id d) (t : Three A) :
    ∃ i : I, ∀ (x y : A), x ≠ y → ∀ S : Set I, (d x y S = 1 ↔ i ∈ S) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨a, b, _, e, _, _⟩ := id t
  have singleton : ∃ i : I, d a b {i} = 1 := by
    by_contra! no
    have omitSet (s : Finset I) : d a b (s : Set I)ᶜ = 1 := by
      induction s using Finset.induction_on with
      | empty => simpa using h.full e
      | @insert i s _ ih =>
        rw [Finset.coe_insert, Set.insert_eq, Set.compl_union]
        exact h.inter t e ((h.negate t e {i}).mpr (no i)) ih
    exact h.empty t e (by simpa using omitSet Finset.univ)
  obtain ⟨i, hi⟩ := singleton
  refine ⟨i, fun x y f S => ?_⟩
  have win : d x y {i} = 1 := h.neutral t e f hi
  constructor
  · intro k
    by_contra hin
    have c := h.upward t f (Set.singleton_subset_iff.mpr (show i ∈ Sᶜ from hin)) win
    exact (h.negate t f S).mp c k
  · exact fun hin => h.upward t f (Set.singleton_subset_iff.mpr hin) win

def Dictatorial (F : (I → Ranking A) → Ranking A) := ∃ i, ∀ P, F P = P i

/-- With finitely many voters and all strict ranking profiles on at least three alternatives,
a strict social ranking respects unanimous preferences and uses only each pair’s own votes
exactly when it always copies one fixed voter’s ranking (Arrow’s theorem, 2.1.4). -/
theorem arrow [Finite I] (t : Three A) (F : (I → Ranking A) → Ranking A) :
    Arrovian id F ↔ Dictatorial F := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := IP.dictator h.toIP.1 t
    refine ⟨i, fun P => Ranking.ext fun x y => ?_⟩
    by_cases e : x = y
    · subst y
      simp [(F P).irrefl, (P i).irrefl]
    exact (h.toIP.2 P x y e).trans (hi x y e _)
  · rintro ⟨i, hi⟩
    constructor
    · intro P x y _ a
      rw [hi]
      exact a i
    · intro P Q x y a
      rw [hi, hi]
      exact Set.ext_iff.mp a i

end Vohra.Arrow
