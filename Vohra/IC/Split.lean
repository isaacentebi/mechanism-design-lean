module

public import Vohra.IC.Revenue

@[expose] public section

/-! Section 4.3.2. A type-by-type strict preference for one side of a menu
can be too small to change any price. A uniform positive gap is exact. -/

namespace Vohra.IC
open Function
noncomputable section

variable {T A : Type} {v : T → A → ℝ} {g : T → A} {p q : T → ℝ}

/-- The offered outcomes are split into two groups. At the listed prices, both
groups attract some types and every type prefers one group by more than δ. -/
def Wins (v : T → A → ℝ) (r : A → ℝ) (δ : ℝ) (L R : Set A) (t : T) : Prop :=
  ∃ a ∈ L, ∀ b ∈ R, v t b - r b + δ < v t a - r a

def Split (v : T → A → ℝ) (δ : ℝ) : Prop :=
  ∃ (L R : Set A) (r : A → ℝ), Disjoint L R ∧
    (∀ t, Wins v r δ L R t ∨ Wins v r δ R L t) ∧
    (∃ t, Wins v r δ L R t) ∧ (∃ t, Wins v r δ R L t)

theorem prices_on_range [Nonempty T] (hp : Honest (table v g) p) :
    ∃ r : A → ℝ, ∀ t, r (g t) = p t :=
  ⟨p ∘ invFun g, fun t => taxation hp (invFun_eq ⟨t, rfl⟩)⟩

private theorem gaps
    (h : ¬∃ c : ℝ, ∀ t, p t = q t + c) :
    ∃ i j, p i - q i < p j - q j := by
  by_contra! hle
  apply h
  rcases isEmpty_or_nonempty T with e | e
  · exact ⟨0, fun t => isEmptyElim t⟩
  obtain ⟨i⟩ := e
  exact ⟨p i - q i, fun t => by linarith [hle i t, hle t i]⟩

variable [Finite A]

theorem split_of_not_equivalent (h : ¬RevenueEquivalent (table v g)) :
    ∃ δ, 0 < δ ∧ Split v δ := by
  classical
  unfold RevenueEquivalent at h
  push Not at h
  obtain ⟨p, q, hp, hq, ne⟩ := h
  obtain ⟨i, j, ij⟩ := gaps (p := p) (q := q) (by simpa using ne)
  have : Nonempty T := ⟨i⟩
  obtain ⟨a, ha⟩ := prices_on_range hp
  obtain ⟨b, hb⟩ := prices_on_range hq
  let d (c : A) := a c - b c
  have eq (t : T) : d (g t) = p t - q t := by simp [d, ha, hb]
  have lt : d (g i) < d (g j) := by simpa only [eq] using ij
  let L := {c | c ∈ Set.range g ∧ d c ≤ d (g i)}
  let R := {c | c ∈ Set.range g ∧ d (g i) < d c}
  let r (c : A) := (a c + b c) / 2
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image R d (Set.toFinite _) ⟨g j, ⟨j, rfl⟩, lt⟩
  let δ := (d c - d (g i)) / 4
  have ltc : d (g i) < d c := hc.2
  have gap (t s : T) (ht : g t ∈ L) (hs : g s ∈ R) :
      p t - q t + 2 * δ < p s - q s := by
    rw [← eq, ← eq s]
    unfold δ
    linarith [ht.2, hmin _ hs]
  have left (t : T) (ht : d (g t) ≤ d (g i)) : Wins v r δ L R t := by
    have mem : g t ∈ L := ⟨⟨t, rfl⟩, ht⟩
    refine ⟨g t, mem, ?_⟩
    rintro z hz
    obtain ⟨s, rfl⟩ := hz.1
    have k := hq t s
    unfold table at k
    simp only [r, ha, hb]
    linarith [gap t s mem hz]
  have right (t : T) (ht : d (g i) < d (g t)) : Wins v r δ R L t := by
    have mem : g t ∈ R := ⟨⟨t, rfl⟩, ht⟩
    refine ⟨g t, mem, ?_⟩
    rintro z hz
    obtain ⟨s, rfl⟩ := hz.1
    have k := hp t s
    unfold table at k
    simp only [r, ha, hb]
    linarith [gap s t hz mem]
  refine ⟨δ, by unfold δ; linarith, L, R, r, ?_, ?_, ⟨i, left i le_rfl⟩, ⟨j, right j lt⟩⟩
  · exact Set.disjoint_left.mpr fun _ l r => r.2.not_ge l.2
  · exact fun t => (le_or_gt (d (g t)) (d (g i))).imp (left t) (right t)

theorem Split.failure {δ : ℝ} (h : Split v δ) (pos : 0 < δ) :
    ∃ g : T → A, Implementable (table v g) ∧ ¬RevenueEquivalent (table v g) := by
  classical
  obtain ⟨L, R, r, _, all, ⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  have ne : (L ∪ R).Nonempty := ⟨hx.choose, Or.inl hx.choose_spec.1⟩
  choose g hg best using fun t => Set.exists_max_image (L ∪ R)
    (fun c => v t c - r c) (Set.toFinite _) ne
  have keep (t : T) (win : Wins v r δ L R t) (b : A) (hb : b ∈ R) :
      v t b - r b + δ < v t (g t) - r (g t) := by
    obtain ⟨a, ha, k⟩ := win
    exact (k b hb).trans_le (best t a (.inl ha))
  have inL (t : T) (w : Wins v r δ L R t) : g t ∈ L :=
    (hg t).resolve_right (fun k => by linarith [keep t w _ k])
  have outL (t : T) (w : Wins v r δ R L t) : g t ∉ L := by
    obtain ⟨a, ha, k⟩ := w
    intro ht
    have lt := (k _ ht).trans_le (best t a (.inr ha))
    linarith
  let p := r ∘ g
  let q (t : T) := p t + if g t ∈ L then δ else 0
  have hp : Honest (table v g) p := fun t s => best t (g s) (hg s)
  have hq : Honest (table v g) q := by
    intro t s
    have b := hp t s
    simp only [q, p, comp_apply, table] at b ⊢
    split_ifs with hs ht ht
    · linarith
    · linarith
    · have win := (all t).resolve_right fun w => outL t w ht
      linarith [keep t win (g s) ((hg s).resolve_left hs)]
    · linarith
  refine ⟨g, ⟨p, hp⟩, fun h => ?_⟩
  obtain ⟨c, hc⟩ := h p q hp hq
  have a := hc x
  have b := hc y
  simp only [q, ite_eq_left (inL x hx), ite_eq_right (outL y hy)] at a b
  linarith

/-- With finitely many outcomes and payoffs equal to private value minus price, truthful price
differences are unique for every implementable rule exactly when no menu has two disjoint groups
of offers that both attract types and give every type a preference for one group by a common
positive margin (corrected 4.3.2). -/
theorem all_revenue_iff :
    (∀ g : T → A, Implementable (table v g) → RevenueEquivalent (table v g)) ↔
      ¬∃ δ, 0 < δ ∧ Split v δ := by
  constructor
  · rintro h ⟨δ, pos, s⟩
    obtain ⟨g, a, b⟩ := s.failure pos
    exact b (h g a)
  · intro h g _ a
    by_contra hn
    exact h (split_of_not_equivalent (g := g) (fun k => hn (k a)))

end
end Vohra.IC
