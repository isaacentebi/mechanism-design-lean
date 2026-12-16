module

public import Vohra.IC.Ordered
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! Sections 4.4 and 6.2.7. An envelope proof by bisection. No derivative
or continuity assumption on a monotone allocation is needed. -/

namespace Vohra.IC
open MeasureTheory Set intervalIntegral
noncomputable section

def HonestOn (S : Set ℝ) (q p : ℝ → ℝ) : Prop :=
  ∀ t ∈ S, ∀ s ∈ S, t * q s - p s ≤ t * q t - p t

def envelope (q : ℝ → ℝ) (a u t : ℝ) : ℝ :=
  t * q t - (∫ x in a..t, q x) - u

variable {S : Set ℝ} {a s t : ℝ} {q p p' : ℝ → ℝ}

theorem HonestOn.monotone (h : HonestOn S q p) : MonotoneOn q S := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra! hgt
  nlinarith [h t ht s hs, h s hs t ht, mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hgt)]

theorem HonestOn.gap (h : HonestOn S q p) (h' : HonestOn S q p')
    (hs : s ∈ S) (ht : t ∈ S) :
    p t - p' t - (p s - p' s) ≤ (t - s) * (q t - q s) := by
  linarith [h t ht s hs, h' s hs t ht]

private theorem refined (hS : OrdConnected S) (h : HonestOn S q p) (h' : HonestOn S q p')
    (hs : s ∈ S) (ht : t ∈ S) (n : ℕ) :
    2^n * (p t - p' t - (p s - p' s)) ≤ (t - s) * (q t - q s) := by
  induction n generalizing s t with
  | zero => simpa using h.gap h' hs ht
  | succ n ih =>
    let m := (s + t) / 2
    have hm : m ∈ S := by
      apply hS.uIcc_subset hs ht
      rcases le_total s t with hst | hst
      · rw [uIcc_of_le hst]
        exact ⟨by unfold m; linarith, by unfold m; linarith⟩
      rw [uIcc_of_ge hst]
      exact ⟨by unfold m; linarith, by unfold m; linarith⟩
    rw [pow_succ]
    have h1 := ih hs hm
    have h2 := ih hm ht
    unfold m at h1 h2
    linarith

/-- For a fixed quantity rule on any real interval of private types, any two prices making honesty
maximize type times quantity minus price differ by the same constant throughout the interval. -/
theorem interval_unique (hS : OrdConnected S) (h : HonestOn S q p) (h' : HonestOn S q p')
    (hs : s ∈ S) (ht : t ∈ S) : p t - p' t = p s - p' s := by
  have bound (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S) : p t - p' t ≤ p s - p' s := by
    by_contra! hn
    have hp := sub_pos.mpr hn
    obtain ⟨n,hlt⟩ := pow_unbounded_of_one_lt
      ((t - s) * (q t - q s) / (p t - p' t - (p s - p' s))) (by norm_num : (1:ℝ) < 2)
    exact (not_lt.mpr (refined hS h h' hs ht n)) ((div_lt_iff₀ hp).mp hlt)
  exact le_antisymm (bound _ _ hs ht) (bound _ _ ht hs)

theorem integral_lower (hS : OrdConnected S) (hq : MonotoneOn q S) (hs : s ∈ S) (ht : t ∈ S) :
    (t - s) * q s ≤ ∫ x in s..t, q x := by
  rcases le_total s t with hst | hst
  · have hi : IntervalIntegrable q volume s t := (hq.mono (hS.uIcc_subset hs ht)).intervalIntegrable
    have hh := integral_mono_on hst (intervalIntegrable_const (c := q s)) hi
      fun x hx => hq hs (hS.out hs ht hx) hx.1
    simpa [intervalIntegral.integral_const] using hh
  · have hi : IntervalIntegrable q volume t s := (hq.mono (hS.uIcc_subset ht hs)).intervalIntegrable
    have hh := integral_mono_on hst hi (intervalIntegrable_const (c := q s))
      fun x hx => hq (hS.out ht hs hx) hs hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    rw [integral_symm]
    linarith

theorem envelope_honest (hS : OrdConnected S) (ha : a ∈ S) (hq : MonotoneOn q S) (u : ℝ) :
    HonestOn S q (envelope q a u) := by
  intro t ht s hs
  have hi {x : ℝ} (hx : x ∈ S) : IntervalIntegrable q volume a x :=
    (hq.mono (hS.uIcc_subset ha hx)).intervalIntegrable
  unfold envelope
  linarith [integral_interval_sub_left (hi ht) (hi hs), integral_lower hS hq hs ht]

/-- For private types on a real interval containing a reference type a, using expected quantities
for lotteries, honesty maximizes type times quantity minus price exactly when quantity is
nondecreasing and each price equals gross value minus a’s truthful payoff minus the integral of
quantity from a to the report (6.16). -/
theorem payment_formula (hS : OrdConnected S) (ha : a ∈ S) :
    HonestOn S q p ↔ MonotoneOn q S ∧ ∀ t ∈ S,
      p t = t * q t - (∫ x in a..t, q x) - (a * q a - p a) := by
  constructor
  · intro h
    refine ⟨h.monotone, fun t ht => ?_⟩
    have hh := interval_unique hS h (envelope_honest hS ha h.monotone (a * q a - p a)) ha ht
    simp only [envelope, integral_same] at hh
    linarith
  · rintro ⟨hq,hp⟩ t ht s hs
    have h := envelope_honest hS ha hq (a * q a - p a) t ht s hs
    rw [hp t ht, hp s hs]
    exact h

end
end Vohra.IC
