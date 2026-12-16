module

public import Vohra.BinaryMenu.Arcs
public import Vohra.IC.Split

@[expose] public section

/-! Page 45, §4.2.1. A charge is subtracted from value. The gap below is
the price of b minus the price of a, so the reverse arc is negated. -/

namespace Vohra.BinaryMenu
open Set IC
noncomputable section

variable {T A I : Type} {v : T → A → ℝ} {g : T → A} {a b : A}

private theorem price_bound {r : A → ℝ} (hp : Honest (table v g) (r ∘ g))
    (ha : a ∈ range g) (hb : b ∈ range g) :
    BddBelow (differences v g a b) ∧ r b - r a ≤ outcomeArc v g a b := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have bound : r b - r a ∈ lowerBounds (differences v g a b) := by
    rintro _ ⟨u, hu, rfl⟩
    have le := hp u s
    simp only [table, Function.comp_apply, hs, hu] at le
    linarith
  exact ⟨⟨_, bound⟩, le_csInf ⟨_, t, ht, rfl⟩ bound⟩

/-- If precisely a and b are attainable, honesty maximizes private value minus outcome price
exactly when b’s price minus a’s lies between two finite bounds inclusive, the supremum of b’s
value advantage among types assigned a and the infimum among types assigned b. -/
theorem price_iff (hg : range g = {a, b}) (r : A → ℝ) :
    Honest (table v g) (r ∘ g) ↔
      BddBelow (differences v g a b) ∧ BddBelow (differences v g b a) ∧
        r b - r a ∈ Icc (-outcomeArc v g b a) (outcomeArc v g a b) := by
  constructor
  · intro hp
    have ha : a ∈ range g := hg ▸ by simp
    have hb : b ∈ range g := hg ▸ by simp
    obtain ⟨ab, up⟩ := price_bound hp ha hb
    obtain ⟨ba, lo⟩ := price_bound hp hb ha
    exact ⟨ab, ba, by linarith, up⟩
  · rintro ⟨ab, ba, lo, up⟩ t s
    have cases' (u : T) : g u = a ∨ g u = b := hg.subset (mem_range_self u)
    simp only [table, Function.comp_apply]
    rcases cases' t with ht | ht <;> rcases cases' s with hs | hs <;> rw [ht, hs]
    · have le : outcomeArc v g b a ≤ v t a - v t b := csInf_le ba ⟨t, ht, rfl⟩
      linarith
    · have le : outcomeArc v g a b ≤ v t b - v t a := csInf_le ab ⟨t, ht, rfl⟩
      linarith

/-- If only a and b are attainable and no pair gains in total by swapping them, honesty maximizes
private value minus charge exactly when charges depend only on the outcome and b’s extra price
lies between the supremum of its value advantage among types getting a and the infimum among types
getting b, inclusive. -/
theorem all_charges (hg : range g = {a, b}) (h : Geometry.Pairwise univ v g) (p : T → ℝ) :
    Honest (table v g) p ↔ ∃ r : A → ℝ, p = r ∘ g ∧
      r b - r a ∈ Icc (-outcomeArc v g b a) (outcomeArc v g a b) := by
  have ha : a ∈ range g := hg ▸ by simp
  have hb : b ∈ range g := hg ▸ by simp
  constructor
  · intro hp
    have : Nonempty T := ⟨ha.choose⟩
    obtain ⟨r, hr⟩ := prices_on_range hp
    have eq : p = r ∘ g := (funext hr).symm
    exact ⟨r, eq, ((price_iff hg r).mp (eq ▸ hp)).2.2⟩
  · rintro ⟨r, rfl, gap⟩
    have arcs := pairwise_iff_arcs.mp h
    exact (price_iff hg r).mpr ⟨(arcs a ha b hb).1, (arcs b hb a ha).1, gap⟩

/-- When a and b are offered and private values pass the pairwise test,
their two arc bounds on b's extra charge are the supremum of b's value advantage
among types getting a and the infimum of that advantage among types getting b. -/
theorem price_endpoints (h : Geometry.Pairwise univ v g) (ha : a ∈ range g) (hb : b ∈ range g) :
    IsLUB ((fun t => v t b - v t a) '' {t | g t = a}) (-outcomeArc v g b a) ∧
    IsGLB ((fun t => v t b - v t a) '' {t | g t = b}) (outcomeArc v g a b) := by
  have bounded := (pairwise_iff_arcs.mp h a ha b hb).1
  obtain ⟨s, hs⟩ := ha
  have ne : (differences v g a b).Nonempty := ⟨_, hb.choose, hb.choose_spec, rfl⟩
  refine ⟨⟨?_, ?_⟩, isGLB_csInf ne bounded⟩
  · rintro _ ⟨u, hu, rfl⟩
    linarith [(arc_bounds h hb (show g u = a from hu)).1]
  · intro z hz
    rw [neg_le]
    refine le_csInf ⟨_, s, hs, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have le : v u b - v u a ≤ z := hz ⟨u, hu, rfl⟩
    linarith

/-- If exactly two distinct outcomes a and b are attainable and no pair of types gains in total by
swapping them, the extra price of b that makes honesty maximize private value minus price can take
every value from the supremum of b’s advantage among types getting a to the infimum among types
getting b, including both endpoints. -/
theorem price_interval (hg : range g = {a, b}) (ab : a ≠ b)
    (h : Geometry.Pairwise univ v g) :
    (Icc (-outcomeArc v g b a) (outcomeArc v g a b)).Nonempty ∧
      {d | ∃ r : A → ℝ, Honest (table v g) (r ∘ g) ∧ r b - r a = d} =
        Icc (-outcomeArc v g b a) (outcomeArc v g a b) := by
  classical
  have ha : a ∈ range g := hg ▸ by simp
  have hb : b ∈ range g := hg ▸ by simp
  refine ⟨nonempty_Icc.mpr (by linarith [(pairwise_iff_arcs.mp h a ha b hb).2]), ?_⟩
  ext d
  constructor
  · rintro ⟨r, hp, rfl⟩
    exact ((price_iff hg r).mp hp).2.2
  · intro hd
    let r : A → ℝ := fun x => if x = b then d else 0
    have gap : r b - r a = d := by simp [r, ab]
    exact ⟨r, (all_charges hg h _).mpr ⟨r, rfl, gap.symm ▸ hd⟩, gap⟩

/-- On any private type space, even an empty one, if all reports yield
the same outcome, exactly the constant quasilinear charges make truth optimal. -/
theorem constant_iff (hg : (range g).Subsingleton) (p : T → ℝ) :
    Honest (table v g) p ↔ ∀ s t, p s = p t := by
  have eq (s t : T) : g s = g t := hg (mem_range_self s) (mem_range_self t)
  exact ⟨fun hp s t => taxation hp (eq s t), fun he t s => by rw [table, table, eq s t, he s t]⟩

/-- With other reports fixed and at most two outcomes ever assigned, on any set of private types,
even an empty one, real charges can make honesty maximize value minus charge exactly when swapping
any two types’ outcomes never raises their combined value (page 45). -/
theorem binary_iff (few : (range g).encard ≤ 2) :
    Implementable (table v g) ↔ Geometry.Pairwise univ v g := by
  constructor
  · rintro ⟨_, hp⟩
    exact (show Geometry.Obeys univ v g _ from fun t _ s _ => hp t s).pairwise
  · intro h
    rcases (range g).subsingleton_or_nontrivial with one | ⟨a, ha, b, hb, ab⟩
    · exact ⟨fun _ => 0, (constant_iff one _).mpr (fun _ _ => rfl)⟩
    have hg : range g = {a, b} :=
      ((finite_singleton b).insert a |>.eq_of_subset_of_encard_le
        (insert_subset ha (singleton_subset_iff.mpr hb)) (by rwa [encard_pair ab])).symm
    obtain ⟨ne, eq⟩ := price_interval hg ab h
    rw [← eq] at ne
    obtain ⟨_, _, hr, _⟩ := ne
    exact ⟨_, hr⟩

/-- On any subset of private types where at most two outcomes are assigned, real charges can make
honesty maximize value minus charge exactly when no pair in that subset can raise its combined
value by swapping outcomes. -/
theorem restricted_iff {S : Set T} (few : (g '' S).encard ≤ 2) :
    Implementable (Geometry.restricted S v g) ↔ Geometry.Pairwise S v g := by
  have test := binary_iff (v := S.domRestrict v) (g := S.domRestrict g)
    (by rwa [range_domRestrict])
  exact test.trans ⟨fun h s hs t ht => h ⟨s, hs⟩ trivial ⟨t, ht⟩ trivial,
    fun h s _ t _ => h _ s.property _ t.property⟩

/-- For agents sharing any type space and earning private value minus charge, if each can induce
at most two outcomes at fixed rival reports, real charges can make honesty dominant exactly when
no two types of any agent can raise their combined value by swapping outcomes at any fixed rival
reports (page 45). -/
theorem dominant_iff [DecidableEq I] (w : I → T → A → ℝ) (f : (I → T) → A)
    (few : ∀ i r, (range fun t => f (Function.update r i t)).encard ≤ 2) :
    (∃ P, DSIC w f P) ↔
      ∀ i r, Geometry.Pairwise univ (w i) (fun t => f (Function.update r i t)) := by
  rcases isEmpty_or_nonempty T with e | ne
  · exact ⟨fun _ _ _ t => isEmptyElim t, fun _ => ⟨fun _ _ => 0, fun _ _ t => isEmptyElim t⟩⟩
  rw [IC.dominant_iff]
  exact forall_congr' fun i => forall_congr' fun r =>
    (rochet (slice w f i r)).symm.trans (binary_iff (few i r))

end
end Vohra.BinaryMenu
