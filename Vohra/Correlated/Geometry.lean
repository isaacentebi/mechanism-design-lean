module

public import Vohra.LP.Farkas
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! §6.2.6. A row is the law of the other reports given one's true type.
A contingent charge is an unrestricted real vector indexed by those reports. -/

namespace Vohra.Correlated
open Finset
noncomputable section

variable {T S : Type} [Fintype S]

structure Beliefs (T S : Type) [Fintype S] where
  prob : T → S → ℝ
  nonneg : ∀ t s, 0 ≤ prob t s
  total : ∀ t, ∑ s, prob t s = 1

namespace Beliefs

def mean (f : Beliefs T S) (t : T) (p : S → ℝ) := ∑ s, f.prob t s * p s

theorem shift (f : Beliefs T S) (t : T) (p : S → ℝ) (c : ℝ) :
    f.mean t (fun s => p s + c) = f.mean t p + c := by
  simp only [mean, mul_add, sum_add_distrib, ← sum_mul, f.total, one_mul]

variable [Fintype T]

/-- Row t is a nonnegative combination of the other rows. -/
def Mixes (f : Beliefs T S) (t : T) (w : T → ℝ) : Prop :=
  0 ≤ w ∧ w t = 0 ∧ ∀ s, ∑ u, w u * f.prob u s = f.prob t s

def Cone (f : Beliefs T S) : Prop := ∀ t w, ¬ f.Mixes t w

variable {f : Beliefs T S} {t : T} {w : T → ℝ}

theorem Mixes.mean (h : f.Mixes t w) (p : S → ℝ) :
    ∑ u, w u * f.mean u p = f.mean t p := by
  unfold Beliefs.mean
  rw [LP.regroup]
  simp only [h.2.2]

/-- For finite probability rows the coefficients in any conic representation automatically sum to one. -/
theorem Mixes.mass (h : f.Mixes t w) : ∑ u, w u = 1 := by
  simpa [Beliefs.mean, f.total] using h.mean (fun _ => 1)

/-- For finite probability rows, identical beliefs at two distinct types violate the cone condition. -/
theorem duplicate {u : T} (ne : u ≠ t) (eq : f.prob u = f.prob t) : ¬ f.Cone := by
  classical
  intro hc
  refine hc t (fun a => if a = u then 1 else 0) ⟨?_, by simp [ne.symm], ?_⟩
  · intro a
    change 0 ≤ if a = u then (1 : ℝ) else 0
    split <;> norm_num
  · intro s
    simp [ite_mul, eq]

/-- An independent law fails the cone condition whenever at least two own types are possible. -/
theorem independent [Nontrivial T] (f : Beliefs T S)
    (same : ∀ t u, f.prob t = f.prob u) : ¬ f.Cone := by
  obtain ⟨u,t,ne⟩ := exists_pair_ne T
  exact duplicate ne (same u t)

-- Splitting a real price into positive and negative parts forces equality in the dual.
private theorem free_farkas (A : T → S → ℝ) (b : T → ℝ)
    (h : ∀ y : T → ℝ, 0 ≤ y → (∀ s, ∑ u, y u * A u s = 0) →
      0 ≤ ∑ u, y u * b u) :
    ∃ p : S → ℝ, ∀ u, ∑ s, A u s * p s ≤ b u := by
  let D : T → S ⊕ S → ℝ := fun u => Sum.elim (A u) (-A u)
  suffices ∃ x, LP.Primal D b x by
    obtain ⟨x, _, hx⟩ := this
    refine ⟨fun s => x (.inl s) - x (.inr s), fun u => ?_⟩
    simpa [Fintype.sum_sum_type, D, neg_mul, sum_neg_distrib, mul_sub,
      sum_sub_distrib, sub_eq_add_neg, mul_add, mul_neg, sum_add_distrib] using hx u
  apply LP.farkas.mpr
  intro y hy
  rw [LP.dot_comm]
  apply h y hy.1
  intro s
  apply le_antisymm _ (hy.2 (.inl s))
  simpa [D, mul_neg, sum_neg_distrib] using hy.2 (.inr s)

-- The centered inequalities have a zero row at t, so its multiplier can be discarded.
private theorem normalize (f : Beliefs T S) (t : T) (b : T → ℝ)
    (bound : ∀ w, f.Mixes t w → ∑ u, w u * b u ≤ b t)
    (y : T → ℝ) (hy : 0 ≤ y)
    (eq : ∀ s, ∑ u, y u * (f.prob t s - f.prob u s) = 0) :
    0 ≤ ∑ u, y u * (b t - b u) := by
  classical
  let z : T → ℝ := fun u => if u = t then 0 else y u
  have erase (v : T → ℝ) :
      ∑ u, y u * (v t - v u) = ∑ u, z u * (v t - v u) := by
    refine sum_congr rfl fun u _ => ?_
    by_cases e : u = t <;> simp [e, z]
  rw [erase b]
  have nn (u : T) : 0 ≤ z u := by
    unfold z
    split
    · exact le_rfl
    · exact hy u
  by_cases all : ∀ u, z u = 0
  · simp [all]
  obtain ⟨a,ha⟩ := not_forall.mp all
  have pos : 0 < ∑ u, z u :=
    sum_pos' (fun u _ => nn u) ⟨a, mem_univ _, (nn a).lt_of_ne (Ne.symm ha)⟩
  have mix : f.Mixes t (fun u => z u / ∑ i, z i) := by
    refine ⟨fun u => div_nonneg (nn u) pos.le, by simp [z], fun s => ?_⟩
    have e := eq s
    rw [erase (fun u => f.prob u s)] at e
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at e
    simp only [div_mul_eq_mul_div, ← sum_div]
    exact (div_eq_iff pos.ne').mpr (by rw [mul_comm]; linarith)
  have k := bound _ mix
  simp only [div_mul_eq_mul_div, ← sum_div] at k
  rw [div_le_iff₀ pos, mul_comm (b t)] at k
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  exact sub_nonneg.mpr k

/-- For finite probability rows a real contingent charge can meet all lower bounds on its means with equality at t exactly when each mixture reproducing row t respects the same bound at t. -/
theorem support_iff (f : Beliefs T S) (t : T) (b : T → ℝ) :
    (∃ p, f.mean t p = b t ∧ ∀ u, b u ≤ f.mean u p) ↔
      ∀ w, f.Mixes t w → ∑ u, w u * b u ≤ b t := by
  constructor
  · rintro ⟨p,eq,h⟩ w hw
    exact (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (hw.1 u)).trans_eq
      ((hw.mean p).trans eq)
  intro h
  obtain ⟨p,hp⟩ := free_farkas (fun u s => f.prob t s - f.prob u s)
    (fun u => b t - b u) (normalize f t b h)
  refine ⟨fun s => p s + (b t - f.mean t p), by rw [shift]; ring, fun u => ?_⟩
  rw [shift]
  have e := hp u
  simp only [sub_mul, sum_sub_distrib] at e
  unfold mean
  linarith

/-- For finitely many types each with a conditional probability distribution over finitely many
opponent states, every type has an unrestricted state-dependent charge averaging zero for it and at
least 1 for every other type exactly when no type’s distribution is a mixture of the others. -/
theorem cone_iff_lotteries (f : Beliefs T S) :
    f.Cone ↔ ∀ t, ∃ p, f.mean t p = 0 ∧ ∀ u, u ≠ t → 1 ≤ f.mean u p := by
  classical
  constructor
  · intro hc t
    obtain ⟨p,hp,le⟩ := (f.support_iff t (fun u => if u = t then 0 else 1)).mpr
      (fun w hw => (hc t w hw).elim)
    exact ⟨p, by simpa using hp, fun u ne => by simpa [ne] using le u⟩
  intro lot t w h
  obtain ⟨p,hp,le⟩ := lot t
  have bound : ∑ u, w u ≤ ∑ u, w u * f.mean u p := by
    refine sum_le_sum fun u _ => ?_
    by_cases e : u = t
    · simp [e, h.2.1]
    · exact le_mul_of_one_le_right (h.1 u) (le u e)
  rw [h.mass, h.mean p, hp] at bound
  norm_num at bound

end Beliefs
end
end Vohra.Correlated
