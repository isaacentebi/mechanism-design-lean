module

public import Vohra.IC.Split
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace Vohra.IC
noncomputable section

variable {T A : Type} {v : T → A → ℝ} {g : T → A}

/-- A type-dependent positive margin for the two groups of menu items,
as in the unions used in the definition preceding Theorem 4.3.2. -/
def PointwiseSplit (v : T → A → ℝ) :=
  ∃ (L R : Set A) (r : A → ℝ), Disjoint L R ∧
    (∀ t, ∃ δ, 0 < δ ∧ (Wins v r δ L R t ∨ Wins v r δ R L t)) ∧
    (∃ t δ, 0 < δ ∧ Wins v r δ L R t) ∧ (∃ t δ, 0 < δ ∧ Wins v r δ R L t)

/-- With at most countably many outcomes and payoffs equal to private value minus price, truthful
prices for each rule differ only by a constant if no menu has two disjoint groups that both
attract types and let each type prefer one offer to all opposing offers by a positive margin
specific to that type. -/
theorem countable_revenue [Countable A] (no : ¬PointwiseSplit v) :
    RevenueEquivalent (table v g) := by
  classical
  intro p q hp hq
  by_contra fail
  have pair : ∃ i j, p i - q i < p j - q j := by
    by_contra! h
    apply fail
    rcases isEmpty_or_nonempty T with e | ne
    · exact ⟨0,fun t => isEmptyElim t⟩
    obtain ⟨i⟩ := ne
    exact ⟨p i - q i, fun t => by linarith [h i t, h t i]⟩
  obtain ⟨i, j, ij⟩ := pair
  let : Nonempty T := ⟨i⟩
  obtain ⟨a, ha⟩ := prices_on_range hp
  obtain ⟨b, hb⟩ := prices_on_range hq
  let d (c : A) := a c - b c
  have eq (t : T) : d (g t) = p t - q t := by simp [d, ha, hb]
  obtain ⟨z,⟨low,high⟩,out⟩ := ((Set.countable_range d).dense_compl ℝ).inter_open_nonempty
    _ isOpen_Ioo (Set.nonempty_Ioo.mpr ij)
  have miss (t : T) : d (g t) ≠ z := fun eq => out ⟨_,eq⟩
  let r (c : A) := (a c + b c)/2
  let L := {c : A | c ∈ Set.range g ∧ d c < z}
  let R := {c : A | c ∈ Set.range g ∧ z < d c}
  have left (t : T) (lt : d (g t) < z) : ∃ δ, 0 < δ ∧ Wins v r δ L R t := by
    refine ⟨(z - d (g t))/2, by linarith, g t, ⟨⟨_,rfl⟩,lt⟩, ?_⟩
    rintro c ⟨⟨s,rfl⟩,h⟩
    have le := hq t s
    simp only [table, r, ha, hb, eq] at le h ⊢
    linarith
  have right (t : T) (lt : z < d (g t)) : ∃ δ, 0 < δ ∧ Wins v r δ R L t := by
    refine ⟨(d (g t) - z)/2, by linarith, g t, ⟨⟨_,rfl⟩,lt⟩, ?_⟩
    rintro c ⟨⟨s,rfl⟩,h⟩
    have le := hp t s
    simp only [table, r, ha, hb, eq] at le h ⊢
    linarith
  apply no
  refine ⟨L, R, r, Set.disjoint_left.mpr fun _ l h => l.2.not_ge h.2.le, ?_,
    ⟨i, left i (by rwa [eq])⟩, ⟨j, right j (by rwa [eq])⟩⟩
  intro t
  rcases lt_or_gt_of_ne (miss t) with lt | lt
  · obtain ⟨δ,pos,k⟩ := left t lt
    exact ⟨δ,pos,.inl k⟩
  obtain ⟨δ,pos,k⟩ := right t lt
  exact ⟨δ,pos,.inr k⟩

end
end Vohra.IC
