module

public import Vohra.CapacityMore.Law

@[expose] public section

/-! The continuous payment identity is applied conditionally on each
capacity. The difference between receipts and virtual surplus is the
expected bottom rent across these capacity rows. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set
noncomputable section

def Honest (a b C : ℝ) (q p : Report → ℝ) :=
  ∀ t ∈ domain a b C, ∀ s ∈ domain a b C, s.2 ≤ t.2 →
    t.1 * q s - p s ≤ t.1 * q t - p t

def Voluntary (a b C : ℝ) (q p : Report → ℝ) :=
  ∀ t ∈ domain a b C, 0 ≤ t.1 * q t - p t

def bottom (a : ℝ) (q p : Report → ℝ) (c : ℝ) := a * q (a,c) - p (a,c)

def tariff (a : ℝ) (q : Report → ℝ) (t : Report) :=
  IC.envelope (fun v => q (v,t.2)) a 0 t.1

variable {a b C : ℝ} {q p : Report → ℝ}

theorem Honest.row (h : Honest a b C q p) {c : ℝ} (hc : c ∈ Icc 0 C) :
    IC.HonestOn (Icc a b) (fun v => q (v,c)) (fun v => p (v,c)) :=
  fun t ht s hs => h (t,c) ⟨ht,hc⟩ (s,c) ⟨hs,hc⟩ le_rfl

theorem tariff_rent (a : ℝ) (q : Report → ℝ) (t : Report) :
    t.1 * q t - tariff a q t = ∫ v in a..t.1, q (v,t.2) := by
  simp [tariff,IC.envelope]

@[simp] theorem tariff_bottom (a : ℝ) (q : Report → ℝ) (c : ℝ) :
    bottom a q (tariff a q) c = 0 := by
  simp [bottom,tariff,IC.envelope]

/-- On the real value-capacity rectangle, if quantity increases weakly in both reports and capacity inflation is excluded, the zero-bottom-rent integral charge deters every allowed lie. -/
theorem tariff_honest (hm : MonotoneOn q (domain a b C)) :
    Honest a b C q (tariff a q) := by
  intro t ht s hs h
  have row (c : ℝ) (hc : c ∈ Icc 0 C) : MonotoneOn (fun u => q (u,c)) (Icc a b) :=
    fun u hu v hv e => hm (show (u,c) ∈ domain a b C from ⟨hu,hc⟩)
      (show (v,c) ∈ domain a b C from ⟨hv,hc⟩) ⟨e,le_rfl⟩
  have hab := ht.1.1.trans ht.1.2
  have hh := IC.envelope_honest ordConnected_Icc (left_mem_Icc.mpr hab) (row s.2 hs.2) 0
  have hi (c : ℝ) (hc : c ∈ Icc 0 C) :
      IntervalIntegrable (fun v => q (v,c)) volume a t.1 :=
    Vohra.Continuous.integrable_mono ht.1.1
      ((row c hc).mono (Icc_subset_Icc le_rfl ht.1.2))
  calc
    _ ≤ t.1 * q (t.1,s.2) - tariff a q (t.1,s.2) := hh _ ht.1 _ hs.1
    _ ≤ _ := by
      rw [tariff_rent a q (t.1,s.2),tariff_rent]
      apply intervalIntegral.integral_mono_on ht.1.1 (hi s.2 hs.2) (hi t.2 ht.2)
      intro u hu
      have hu' := Icc_subset_Icc le_rfl ht.1.2 hu
      exact hm (show (u,s.2) ∈ domain a b C from ⟨hu',hs.2⟩)
        (show (u,t.2) ∈ domain a b C from ⟨hu',ht.2⟩) ⟨le_rfl,h⟩

/-- For nonnegative quantities on the value-capacity rectangle, each honest type earns nonnegative utility at the integral tariff. -/
theorem tariff_voluntary (hn : ∀ t ∈ domain a b C, 0 ≤ q t) :
    Voluntary a b C q (tariff a q) := by
  intro t ht
  rw [tariff_rent]
  exact intervalIntegral.integral_nonneg ht.1.1 fun _ hu =>
    hn _ ⟨⟨hu.1,hu.2.trans ht.1.2⟩,ht.2⟩

namespace Law
variable (F : Law a b C)

/-- With conditional densities positive almost everywhere, truthful reporting incentives and integrable receipts and virtual surplus, expected receipts equal expected conditional virtual surplus less average utility at the lowest value in each capacity row. -/
theorem revenue_eq (hf : F.Positive) (h : Honest a b C q p)
    (hp : Integrable p F.μ) (hq : Integrable (fun t => F.score t * q t) F.μ) :
    (∫ t, p t ∂F.μ) = (∫ t, F.score t * q t ∂F.μ) - ∫ c, bottom a q p c ∂F.capacity := by
  obtain ⟨ip,ep⟩ := F.conditional_mean hp
  obtain ⟨iq,eq⟩ := F.conditional_mean hq
  have he : bottom a q p =ᵐ[F.capacity]
      (fun c => F.mean (fun t => F.score t * q t) c - F.mean p c) := by
    filter_upwards [F.support,hf] with c hc hpos
    have row : F.mean p c = F.mean (fun t => F.score t * q t) c - bottom a q p c :=
      (F.conditional c).revenue_eq hpos (h.row hc)
    rw [row, sub_sub_cancel]
  rw [ep,eq, integral_congr_ae he, integral_sub iq ip, sub_sub_cancel]

end Law
end
end Vohra.Capacity.Interval
