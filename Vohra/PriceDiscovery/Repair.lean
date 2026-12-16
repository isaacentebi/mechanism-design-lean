module

public import Vohra.PriceDiscovery.Definition

@[expose] public section

/-! Page 91 uses a zero price for receiving nothing. Step 1 on page 103
sets every initial price to zero. Even a nonnegative initial price for
receiving nothing for the third bidder on the first profile suffices. -/

namespace Vohra.PriceDiscovery
open Efficiency.TwoGoods
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]
  {D : Set (Profile I)} {P : Auction I} {v v' : Profile I}

/-- Two profiles requiring the same split and different second charges conflict if demand on
the first path cannot distinguish them at prices consistent with ascent, its third charge and a
nonnegative initial price of nothing. -/
theorem conflict (w : Trio I) {a b b' : ℝ} (hb : b ≠ b')
    (h : ∀ r, EfficientAt v r →
      r = split w ∧ charge v r w.two = b ∧ charge v r w.three = a)
    (h' : ∀ r, EfficientAt v' r → r = split w ∧ charge v' r w.two = b')
    (same : ∀ p : Profile I, 0 ≤ p w.three noneB → p w.three left ≤ a →
      ∀ i x, Demand (v i) (p i) x ↔ Demand (v' i) (p i) x)
    (hP : PathOn D P) (hv : v ∈ D) (hv' : v' ∈ D) (ht : 0 ≤ P v start w.three noneB) :
    ¬ (Implements P v ∧ Implements P v') := by
  rintro ⟨⟨r,hr,hprice⟩,⟨s,hs,hprice'⟩⟩
  obtain ⟨rfl,hb₁,ha⟩ := h r hr
  obtain ⟨rfl,hb₂⟩ := h' s hs
  have final : P v finish w.three left = a := by
    simpa [split,bundle,w.th,left] using (hprice w.three).2.trans ha
  have he : P v' = P v := by
    apply hP.observed v hv v' hv'
    intro t
    exact same (P v t)
      (ht.trans (hP.increases v hv _ _ (show start ≤ t from t.2.1)))
      ((hP.increases v hv _ _ (show t ≤ finish from t.2.2)).trans_eq final)
  have he₁ := (hprice w.two).2.trans hb₁
  have he₂ := (hprice' w.two).2.trans hb₂
  rw [he,he₁] at he₂
  exact hb he₂

/-- With a positive two-item complementarity premium, two specific valid profiles already
defeat any path obeying 5.6 on those profiles if the third buyer's initial empty-bundle price
on the first profile is nonnegative. -/
theorem premium_conflict (w : Trio I) (u : Premium)
    (hP : PathOn D P) (hv : profile w u 0 ∈ D) (hv' : profile w u (u.y / 4) ∈ D)
    (ht : 0 ≤ P (profile w u 0) start w.three noneB) :
    ¬ (Implements P (profile w u 0) ∧ Implements P (profile w u (u.y / 4))) := by
  have hy := u.hy
  refine conflict w (a := u.a) (b := u.b + u.y / 2 - 0)
    (b' := u.b + u.y / 2 - u.y / 4) (by linarith)
    (fun _ he => forced_prices w u le_rfl (by linarith) he) ?_ ?_ hP hv hv' ht
  · intro r he
    obtain ⟨hr,hb,_⟩ := forced_prices w u (by linarith) (by linarith) he
    exact ⟨hr,hb⟩
  · intro p h0 ha i x
    by_cases hi : i = w.three
    · subst i
      rw [profile_three, profile_three]
      exact same_demand u (by linarith) h0 ha x
    · have stay : profile w u 0 i = profile w u (u.y / 4) i := by simp [profile,hi]
      rw [stay]

/-- For any valid two-good bidder failing gross substitutes and any finite population of at
least three, two profiles of substitutes opponents defeat every path obeying 5.6 and
monotonicity if one initial empty-bundle price is nonnegative. -/
theorem initial_empty_impossible (w : Trio I) {bad : Bundle → ℝ} (hv : Valid bad)
    (fail : ¬ Substitutes bad) :
    ∃ f g : Profile I, f w.one = bad ∧ g w.one = bad ∧
      (∀ i, Valid (f i) ∧ Valid (g i)) ∧
      (∀ i, i ≠ w.one → Substitutes (f i) ∧ Substitutes (g i)) ∧
      ∀ D : Set (Profile I), f ∈ D → g ∈ D →
        ∀ P : Auction I, PathOn D P → 0 ≤ P f start w.three noneB →
          ¬ (Implements P f ∧ Implements P g) := by
  have gap := lt_of_not_ge (mt (substitutes_iff hv.1).mpr fail)
  let u : Premium := ⟨bad left,bad right,bad both - (bad left + bad right),
    hv.2.1,hv.2.2.1,sub_pos.mpr gap⟩
  have eq : u.first = bad := by
    have sum : u.a + u.b + u.y = bad both := by unfold u; simp
    rw [Premium.first,sum]
    exact (menu_eq hv.1).symm
  have k : 0 ≤ u.y / 4 := by linarith [u.hy]
  refine ⟨profile w u 0,profile w u (u.y / 4),(profile_one w u _).trans eq,
    (profile_one w u _).trans eq,?_,?_,?_⟩
  · exact fun i => ⟨profile_valid w u le_rfl i,profile_valid w u k i⟩
  · exact fun i hi => ⟨others_substitutes w u le_rfl i hi,others_substitutes w u k i hi⟩
  · intro D hf hg P hP
    exact premium_conflict w u hP hf hg

/-- For any normalized monotone two-good bidder failing substitutes and any finite population
of at least three, either page 91's price convention or page 103's zero initialization repairs
Theorem 5.6.1 on just two profiles with substitutes opponents. -/
theorem book_impossible (w : Trio I) {bad : Bundle → ℝ} (hv : Valid bad)
    (fail : ¬ Substitutes bad) :
    ∃ f g : Profile I, f w.one = bad ∧ g w.one = bad ∧
      (∀ i, Valid (f i) ∧ Valid (g i)) ∧
      (∀ i, i ≠ w.one → Substitutes (f i) ∧ Substitutes (g i)) ∧
      ∀ D : Set (Profile I), f ∈ D → g ∈ D →
        ∀ P : Auction I, PathOn D P → (Page91Prices D P ∨ StartsAtZero D P) →
          ¬ (Implements P f ∧ Implements P g) := by
  obtain ⟨f,g,hf,hg,hvalid,hsub,h⟩ := initial_empty_impossible w hv fail
  refine ⟨f,g,hf,hg,hvalid,hsub,?_⟩
  intro D hD hD' P hP hp
  apply h D hD hD' P hP
  rcases hp with hz | hz
  · exact (hz _ hD _ _).1.ge
  · exact (hz _ hD _ _).ge

end
end Vohra.PriceDiscovery
