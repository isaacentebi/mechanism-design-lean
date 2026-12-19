module

public import Vohra.Forecast.Scores

@[expose] public section

namespace Vohra.Forecast.Panel

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def pool (r b c : K) := (r + b + c) / 3

def shared (p b c r : K) := expected .brier p (pool r b c)

def reply (p b c : K) := max 0 (min 1 (3 * p - b - c))

variable (p b c r : K)

/-- For any three forecasts of the same binary event, the realized Brier reward for their
mean exceeds or ties the mean of their rewards by one ninth of the sum of the three
squared pairwise differences. -/
theorem diversity (y : Bool) :
    reward .brier (pool r b c) y - pool (reward .brier r y) (reward .brier b y)
      (reward .brier c y) = ((r - b)^2 + (b - c)^2 + (c - r)^2) / 9 := by
  simp only [pool, reward]
  ring

/-- With a fixed binary outcome law, two fixed reports and Brier points on the
arithmetic mean, an adviser's expected score falls short of a perfect match to
their belief by one ninth of their squared distance from the unrestricted best reply. -/
theorem shortfall :
    expected .brier p p - shared p b c r = (r - (3*p - b - c))^2 / 9 := by
  rw [shared, brier_loss, pool]
  ring

/-- Clamping three times a belief minus two fixed reports always gives a number in the unit interval. -/
theorem feasible : reply p b c ∈ Set.Icc (0 : K) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem closer {t r : K} (hr : r ∈ Set.Icc (0 : K) 1)
    (h : r ≠ max 0 (min 1 t)) :
    (max 0 (min 1 t) - t)^2 < (r - t)^2 := by
  obtain ⟨hl,hu⟩ := hr
  rcases le_total t 0 with ht|ht
  · rw [min_eq_right (ht.trans zero_le_one), max_eq_left ht] at h ⊢
    nlinarith [sq_pos_of_ne_zero h, mul_nonpos_of_nonneg_of_nonpos hl ht]
  rcases le_total t 1 with hu'|hu'
  · rw [min_eq_right hu', max_eq_right ht] at h ⊢
    simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  rw [min_eq_left hu', max_eq_right zero_le_one] at h ⊢
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')]

/-- With any report between zero and one available, a fixed external binary event and two
known fixed peer reports, a risk-neutral adviser paid for the three-person average
uniquely prefers three times their belief minus the peer reports, clipped to zero or one. -/
theorem best (hr : r ∈ Set.Icc (0 : K) 1) (hne : r ≠ reply p b c) :
    shared p b c r < shared p b c (reply p b c) := by
  have h : (reply p b c - (3*p - b - c))^2 < (r - (3*p - b - c))^2 :=
    closer hr hne
  linarith [shortfall p b c r, shortfall p b c (reply p b c)]

/-- A risk-neutral adviser with an interior belief about a fixed binary event and
two fixed peer reports maximizes the expected Brier reward for the mean by
reporting honestly exactly when the two peers average to that belief. -/
theorem honest_iff (hp : p ∈ Set.Ioo (0 : K) 1) :
    (∀ s ∈ Set.Icc (0 : K) 1, shared p b c s ≤ shared p b c p) ↔ b + c = 2*p := by
  have h0 := hp.1
  have h1 := hp.2
  constructor
  · intro h
    have eq : p = reply p b c := by
      by_contra hd
      exact (best p b c p ⟨h0.le,h1.le⟩ hd).not_ge (h _ (feasible p b c))
    unfold reply at eq
    rcases le_total (3*p-b-c) 1 with below|above
    · rw [min_eq_right below] at eq
      rcases le_total 0 (3*p-b-c) with hh|hh
      · rw [max_eq_right hh] at eq
        linarith
      · rw [max_eq_left hh] at eq
        linarith
    · rw [min_eq_left above, max_eq_right zero_le_one] at eq
      linarith
  · intro h s hs
    have hr : reply p b c = p := by
      rw [reply, show 3*p-b-c=p by linarith, min_eq_right h1.le, max_eq_right h0.le]
    by_cases same : s = p
    · exact le_of_eq (by rw [same])
    · have hlt := best p b c s hs (by rwa [hr])
      rw [hr] at hlt
      exact hlt.le

section Private

variable {ι : Type*} [Fintype ι] (w : ι → K) (y : ι → Bool) (u v : ι → K)

/-- Average over the possible joint states of the event and both private reports. -/
def avg (f : ι → K) : K := ∑ i, w i * f i

/-- The adviser submits a single number before learning the event or the other two reports. -/
def privateScore (s : K) : K :=
  avg w fun i => reward .brier (pool s (u i) (v i)) (y i)

/-- For a fixed finite joint law of the event and both peer reports, possibly correlated,
the change in expected Brier reward for the mean between any two submissions depends
only on the event probability and the expected peer reports. -/
theorem private_difference (hw : ∑ i, w i = 1) (s : K) :
    privateScore w y u v r - privateScore w y u v s =
    shared (avg w fun i => if y i then 1 else 0) (avg w u) (avg w v) r -
      shared (avg w fun i => if y i then 1 else 0) (avg w u) (avg w v) s := by
  let t (i : ι) : K := if y i then 1 else 0
  calc
    _ = ∑ i, (r - s)/9 * (6 * (w i * t i) - 2 * (w i * u i) -
        2 * (w i * v i) - (r + s) * w i) := by
      unfold privateScore avg
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [reward, pool, t]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hw, shared, brier_expected,
        pool, avg, t]
      ring

/-- A risk-neutral adviser facing an unchanged finite probability law of the binary
event and two hidden peer submissions uniquely maximizes expected Brier points on
the mean over the unit interval by using the same best reply to the two expected submissions. -/
theorem private_best (hw : ∑ i, w i = 1) (hr : r ∈ Set.Icc (0 : K) 1)
    (hne : r ≠ reply (avg w fun i => if y i then 1 else 0) (avg w u) (avg w v)) :
    privateScore w y u v r < privateScore w y u v
      (reply (avg w fun i => if y i then 1 else 0) (avg w u) (avg w v)) := by
  rw [← sub_neg, private_difference r w y u v hw, sub_neg]
  exact best _ _ _ _ hr hne

end Private

/-- For a fixed binary event believed 60% likely and fixed peer reports of 40% and 50%,
an adviser gains 1/100 expected points by reporting 90% under shared scoring and
loses 9/100 under individual scoring. -/
theorem example_gain :
    let p : ℚ := 3/5
    let b : ℚ := 2/5
    let c : ℚ := 1/2
    reply p b c = 9/10 ∧ pool p b c = 1/2 ∧ pool (reply p b c) b c = p ∧
    shared p b c (reply p b c) - shared p b c p = 1/100 ∧
    expected .brier p p - expected .brier p (reply p b c) = 9/100 := by
  decide +kernel

end Vohra.Forecast.Panel
