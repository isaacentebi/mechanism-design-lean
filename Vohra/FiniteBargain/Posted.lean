module

public import Vohra.FiniteBargain.Efficiency

@[expose] public section

/-! A stronger incentive requirement gives a different test. With
dominant strategies, ex-post participation and no outside money at
any profile, one common price must cover all profitable trades. -/

namespace Vohra.FiniteBargain
open Exchange Optimal Finset
noncomputable section

variable {S B : Type} (c : S → ℝ) (v : B → ℝ) (x : Sheet S B)

def Statewise : Prop :=
  Probability x ∧ ∃ p q, Truthful c v x x p q ∧ Voluntary c v x x p q ∧
    ∀ s b, 0 ≤ p s b + q s b

def Covers (z : ℝ) : Prop :=
  ∀ s b, c s < v b → c s ≤ z ∧ z ≤ v b

def posted (z : ℝ) (s : S) (b : B) : ℝ := if c s < v b then z else 0

variable {c v x}

/-- If one price lies between cost and value on every strict gain, paying it only at strictly beneficial trades is dominant-strategy truthful, ex-post voluntary and exactly balanced. -/
theorem posted_implements {z : ℝ} (hz : Covers c v z) :
    Truthful c v (strictTrade c v) (strictTrade c v) (-(posted c v z)) (posted c v z) ∧
    Voluntary c v (strictTrade c v) (strictTrade c v) (-(posted c v z)) (posted c v z) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro b s t
    by_cases h : c s < v b
    · have lo := (hz s b h).1
      by_cases k : c t < v b <;> simp [IC.table,linear,strictTrade,posted,h,k]
      linarith
    by_cases k : c t < v b
    · have hi := (hz t b k).2
      simp [IC.table,linear,strictTrade,posted,h,k]
      linarith
    simp [IC.table,linear,strictTrade,posted,h,k]
  · intro s b t
    by_cases h : c s < v b
    · have hi := (hz s b h).2
      by_cases k : c s < v t <;> simp [IC.table,linear,strictTrade,posted,h,k]
      linarith
    by_cases k : c s < v t
    · have lo := (hz s t k).1
      simp [IC.table,linear,strictTrade,posted,h,k]
      linarith
    simp [IC.table,linear,strictTrade,posted,h,k]
  · intro b s
    by_cases h : c s < v b
    · have lo := (hz s b h).1
      simp [IC.table,linear,strictTrade,posted,h]
      linarith
    simp [IC.table,linear,strictTrade,posted,h]
  intro s b
  by_cases h : c s < v b
  · have hi := (hz s b h).2
    simp [IC.table,linear,strictTrade,posted,h]
    linarith
  simp [IC.table,linear,strictTrade,posted,h]

/-- With efficient trade, dominant strategies, ex-post participation and no statewise subsidy, the seller cost at one trading pair cannot exceed the buyer value at another if the crossed pair must also trade. -/
theorem crossing_bound (hx : Efficient c v x) (h : Statewise c v x)
    {s t : S} {b u : B} (hsb : c s < v b) (hsu : c s < v u) (htu : c t < v u) :
    c t ≤ v b := by
  obtain ⟨_,p,q,ht,hi,hb⟩ := h
  have a := ht.2 s u b
  have d := ht.1 u s t
  have l := hi.1 u t
  have r := hi.2 s b
  simp only [IC.table,linear,Pi.neg_apply,hx.sell _ _ hsb,hx.sell _ _ hsu,
    hx.sell _ _ htu,mul_one] at a d l r
  linarith [hb s u]

variable [Fintype S]

/-- With finitely many seller types, efficient dominant-strategy trade with ex-post participation and no statewise subsidy exists exactly when one common price covers all strictly profitable pairs. -/
theorem statewise_iff_posted :
    (∃ x, Efficient c v x ∧ Statewise c v x) ↔ ∃ z, Covers c v z := by
  classical
  constructor
  · rintro ⟨x,hx,h⟩
    let active := univ.filter (fun s => ∃ b, c s < v b)
    have mem (s : S) : s ∈ active ↔ ∃ b, c s < v b := by simp [active]
    by_cases ha : active.Nonempty
    · obtain ⟨t,ht,top⟩ := exists_max_image active c ha
      obtain ⟨u,hu⟩ := (mem t).mp ht
      refine ⟨c t,fun s b hs => ?_⟩
      have lo := top s ((mem s).mpr ⟨b,hs⟩)
      exact ⟨lo,crossing_bound hx h hs (lo.trans_lt hu) hu⟩
    exact ⟨0,fun s b hs => (ha ⟨s,(mem s).mpr ⟨b,hs⟩⟩).elim⟩
  rintro ⟨z,hz⟩
  obtain ⟨ht,hi⟩ := posted_implements hz
  have he := strict_efficient c v
  exact ⟨_,he,he.feasible,_,_,ht,hi,by simp⟩

/-- With finitely many seller types, statewise no subsidy for efficient dominant-strategy ex-post voluntary trade is achievable exactly when a single bilateral transfer per profile suffices. -/
theorem statewise_iff_balanced :
    (∃ x, Efficient c v x ∧ Statewise c v x) ↔
      ∃ x z, Efficient c v x ∧ Truthful c v x x (-z) z ∧ Voluntary c v x x (-z) z := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := statewise_iff_posted.mp h
    exact ⟨_,_,strict_efficient c v,posted_implements hz⟩
  rintro ⟨x,z,hx,ht,hi⟩
  exact ⟨x,hx,hx.feasible,_,_,ht,hi,by simp⟩

end
end Vohra.FiniteBargain
