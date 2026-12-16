module

public import Vohra.IC.Basic

@[expose] public section

/-! Chapter 4.2–4.3. We use only outcomes actually offered by the rule.
The infimum of an unbounded set of real numbers cannot be used as a real price bound. -/

namespace Vohra.IC
open Network Function
attribute [local instance] Network.complete
noncomputable section
variable {T A : Type} {v : T → A → ℝ} {g : T → A} {p q : T → ℝ}

def RevenueEquivalent (U : Table T ℝ) : Prop :=
  ∀ p q, Honest U p → Honest U q → ∃ c : ℝ, ∀ t, p t = q t + c

def Menu (v : T → A → ℝ) (g : T → A) (price : A → ℝ) : Prop :=
  ∀ t a, v t a - price a ≤ v t (g t) - price (g t)

/-- With other reports fixed, if every outcome is attainable and honesty maximizes private value
minus charge, each outcome has one price and each type receives an outcome maximizing its value
minus that price (4.2.3). -/
theorem menu_of_honest (hg : Surjective g) (hp : Honest (table v g) p) :
    ∃ price, p = price ∘ g ∧ Menu v g price := by
  let price := p ∘ surjInv hg
  have he : p = price ∘ g := funext fun t => taxation hp (surjInv_eq hg _).symm
  refine ⟨price, he, ?_⟩
  intro t a
  obtain ⟨s,rfl⟩ := hg a
  simpa [he, table] using hp t s

theorem Menu.honest {price : A → ℝ} (h : Menu v g price) :
    Honest (table v g) (price ∘ g) := fun t s => h t (g s)

def differences (v : T → A → ℝ) (g : T → A) (a b : A) :=
  {z : ℝ | ∃ t, g t = b ∧ v t b - v t a = z}

def outcomeArc (v : T → A → ℝ) (g : T → A) (a b : A) :=
  sInf (differences v g a b)

theorem Menu.bounds {price : A → ℝ} (h : Menu v g price) (a b : A) :
    ∀ z ∈ differences v g a b, price b - price a ≤ z := by
  rintro _ ⟨t,rfl,rfl⟩
  linarith [h t a]

theorem Menu.potential {price : A → ℝ} (h : Menu v g price) (hg : Surjective g) :
    Potential (outcomeArc v g) price := by
  intro a b _
  obtain ⟨t, ht⟩ := hg b
  exact le_csInf ⟨_, t, ht, rfl⟩ (h.bounds a b)

theorem menu_of_potential {price : A → ℝ} (h : Potential (outcomeArc v g) price)
    (hb : ∀ a b, BddBelow (differences v g a b)) : Menu v g price := by
  intro t a
  have hh : price (g t) - price a ≤ v t (g t) - v t a :=
    le_trans (h (i := a) (j := g t) ()) (csInf_le (hb a (g t)) ⟨t,rfl,rfl⟩)
  linarith

/-- With other reports fixed and every outcome attainable, real charges can make honesty maximize
private value minus charge exactly when each step from a to b has a finite cost, the infimum of
b’s value minus a’s among types assigned b, and no finite cycle of outcomes costs less than zero
(4.2.4). -/
theorem outcome_iff (hg : Surjective g) :
    Implementable (table v g) ↔
      (∀ a b, BddBelow (differences v g a b)) ∧ NoNegative (outcomeArc v g) := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨r,_,h⟩ := menu_of_honest hg hp
    exact ⟨fun a b => ⟨_, h.bounds a b⟩, (h.potential hg).noNegative⟩
  · rintro ⟨hb,hn⟩
    obtain ⟨r,hr⟩ := (feasible_iff (connected_complete A)).mpr hn
    exact ⟨_, (menu_of_potential hr hb).honest⟩

private theorem unique_potentials {w : A → A → ℝ} (h : NoNegative w) :
    (∀ p q, Potential w p → Potential w q → ∃ c : ℝ, ∀ t, p t = q t + c) ↔
    ∀ a b, dist w a b + dist w b a = 0 := by
  have hc := connected_complete A
  constructor
  · intro hu a b
    obtain ⟨c,he⟩ := hu _ _ (h.dist_potential hc a) (h.dist_potential hc b)
    linarith [he a, he b, dist_self h a, dist_self h b]
  · intro hzero p q hp hq
    rcases isEmpty_or_nonempty A with he | hne
    · exact ⟨0,fun t => isEmptyElim t⟩
    let a := Classical.choice hne
    refine ⟨p a - q a, fun b => ?_⟩
    obtain ⟨_,_,hb⟩ := potential_bounds hc h a
    obtain ⟨lp,up⟩ := hb _ hp b
    obtain ⟨lq,uq⟩ := hb _ hq b
    linarith [hzero a b]

/-- For any table of private values admitting charges that make honesty maximize value minus
charge, all such charges differ by a constant exactly when the infima of total gross losses along
finite paths between any two types sum to zero in opposite directions. -/
theorem revenue_types {U : Table T ℝ} (h : Implementable U) :
    RevenueEquivalent U ↔ ∀ s t, dist (arc U) s t + dist (arc U) t s = 0 := by
  rw [← unique_potentials ((rochet _).mp h)]
  unfold RevenueEquivalent
  simp_rw [honest_iff]

/-- For a fixed rule reaching every outcome and admitting prices that make honesty maximize
private value minus price, all such prices differ by a constant exactly when the infima of finite
path costs in opposite directions sum to zero for every pair of outcomes (4.3.1). -/
theorem revenue_equivalence (hg : Surjective g) (h : Implementable (table v g)) :
    RevenueEquivalent (table v g) ↔
      ∀ a b, dist (outcomeArc v g) a b + dist (outcomeArc v g) b a = 0 := by
  obtain ⟨hb,hn⟩ := (outcome_iff hg).mp h
  rw [← unique_potentials hn]
  constructor
  · intro hr r r' h1 h2
    obtain ⟨c,hc⟩ := hr _ _ (menu_of_potential h1 hb).honest (menu_of_potential h2 hb).honest
    refine ⟨c, fun a => ?_⟩
    obtain ⟨t,rfl⟩ := hg a
    exact hc t
  · intro hu p q hp hq
    obtain ⟨r,rfl,hr⟩ := menu_of_honest hg hp
    obtain ⟨r',rfl,hr'⟩ := menu_of_honest hg hq
    obtain ⟨c,hc⟩ := hu _ _ (hr.potential hg) (hr'.potential hg)
    exact ⟨c, fun t => hc (g t)⟩

/-- Every nontrivial partition has an across-partition pair with zero round-trip edge cost. -/
def TwoConnected (w : A → A → ℝ) : Prop :=
  ∀ S : Set A, S.Nonempty → Sᶜ.Nonempty → ∃ a ∈ S, ∃ b ∉ S, w a b + w b a = 0

/-- For a fixed rule reaching every outcome, all charges that make honesty maximize private value
minus charge differ by a constant if every division of outcomes into two nonempty groups has a
pair across the groups whose two direct arc costs sum to zero (4.3.3). -/
theorem two_connected (hg : Surjective g) (hc : TwoConnected (outcomeArc v g)) :
    RevenueEquivalent (table v g) := by
  intro p q hp hq
  obtain ⟨r,rfl,hr⟩ := menu_of_honest hg hp
  obtain ⟨r',rfl,hr'⟩ := menu_of_honest hg hq
  rcases isEmpty_or_nonempty A with he | hne
  · exact ⟨0,fun t => isEmptyElim (g t)⟩
  let a := Classical.choice hne
  let c := r a - r' a
  let S := {i | r i = r' i + c}
  refine ⟨c, fun t => ?_⟩
  change g t ∈ S
  by_contra ht
  obtain ⟨i,hi,j,hj,hz⟩ := hc S ⟨a, by change r a = r' a + c; unfold c; ring⟩ ⟨g t, ht⟩
  apply hj
  change r j = r' j + c
  change r i = r' i + c at hi
  have hp := hr.potential hg
  have hq := hr'.potential hg
  linarith [hp (i := i) (j := j) (), hp (i := j) (j := i) (),
    hq (i := i) (j := j) (), hq (i := j) (j := i) ()]

end
end Vohra.IC
