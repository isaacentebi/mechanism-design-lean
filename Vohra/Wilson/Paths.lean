module

public import Vohra.Wilson.Grid

@[expose] public section

/-! Section 6.5.1. The source is the zero bundle offered at zero charge.
A radial walk visits each radius in order, staying at the destination angle.
The charge potential compares it with every walk, including detours to larger radii. -/

namespace Vohra.Wilson
open Finset IC Optimal Quiver Network
attribute [local instance] Network.complete
noncomputable section

variable {T A : Type} [Fintype T] [LinearOrder T]
variable {r R f : T → ℝ} {g angle : A → ℝ} {q : A → T → ℝ × ℝ} {p : A → T → ℝ}

def priorLength (R : T → ℝ) (i : T) : ℝ :=
  if h : (univ.filter (fun j => j < i)).Nonempty then
    R ((univ.filter (fun j => j < i)).max' h)
  else 0

private theorem first_or_previous (i : T) :
    IsBot i ∨ ∃ k, k < i ∧ nextType k = i := by
  by_cases h : ∃ j, j < i
  · obtain ⟨j,hj⟩ := h
    obtain ⟨k,_,hk,he⟩ := previous hj
    exact .inr ⟨k,hk,he⟩
  exact .inl fun j => le_of_not_gt fun hj => h ⟨j,hj⟩

private theorem bottom_price (r R : T → ℝ) {i : T} (h : IsBot i) :
    price r R i = r i * R i := by
  rw [price_eq, sum_eq_zero, sub_zero]
  intro j hj
  exact (not_lt.mpr (h j) (mem_filter.mp hj).2).elim

private theorem price_rise (r R : T → ℝ) {k i : T} (hn : nextType k = i) :
    price r R i - price r R k = r i * (R i - R k) := by
  simpa only [price, linear, hn, mul_sub] using charge_step (linear r) R k

/-- For any finite ordered list of radii and lengths, the discrete envelope price at a ring sums
each radius up to that ring times the change from the previous length, starting with length zero
(6.39 and 6.42). -/
theorem price_sum (r R : T → ℝ) (i : T) :
    price r R i = ∑ j with j ≤ i, r j * (R j - priorLength R j) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases first_or_previous i with h | ⟨k,hk,hn⟩
    · have hset : univ.filter (fun j => j ≤ i) = {i} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hj => hj.antisymm (h j), fun he => he.le⟩
      have hno : ¬ (univ.filter (fun j => j < i)).Nonempty := by
        rintro ⟨j,hj⟩
        exact not_lt.mpr (h j) (mem_filter.mp hj).2
      simp only [bottom_price r R h, hset, sum_singleton, priorLength, dite_eq_right hno, sub_zero]
    · have hlast (j : T) (hj : j < i) : j ≤ k := by
        by_contra! h
        exact not_lt.mpr ((hn.symm.le).trans (next_le h)) hj
      have hset : univ.filter (fun j => j ≤ i) = insert i (univ.filter (fun j => j ≤ k)) := by
        ext j
        simp only [mem_insert, mem_filter, mem_univ, true_and]
        exact ⟨fun hj => hj.eq_or_lt.imp id (hlast j), fun h =>
          h.elim Eq.le (fun hj => hj.trans hk.le)⟩
      have hprev : priorLength R i = R k := by
        let s := univ.filter (fun j => j < i)
        have hmem : k ∈ s := mem_filter.mpr ⟨mem_univ _,hk⟩
        have hne : s.Nonempty := ⟨k,hmem⟩
        have he : s.max' hne = k := (hlast _ (mem_filter.mp (s.max'_mem hne)).2).antisymm
          (s.le_max' k hmem)
        unfold priorLength
        rw [dite_eq_left hne, he]
      rw [hset, sum_insert (by simp [hk.not_ge]), hprev, ← ih k hk, ← price_rise r R hn]
      ring

theorem price_nonneg (hr0 : ∀ i, 0 ≤ r i) (hm : Monotone R) (hR : ∀ i, 0 ≤ R i) (i : T) :
    0 ≤ price r R i := by
  rw [price_sum]
  apply sum_nonneg
  intro j _
  apply mul_nonneg (hr0 j)
  apply sub_nonneg.mpr
  unfold priorLength
  split
  · rename_i h
    exact hm (mem_filter.mp (max'_mem _ h)).2.le
  exact hR _

def rootedValues (r : T → ℝ) (angle : A → ℝ) (q : A → T → ℝ × ℝ) :
    Table (Option (A × T)) ℝ
  | some i, some j => values r angle q i j
  | _, _ => 0

def rootedPrice (p : A → T → ℝ) : Option (A × T) → ℝ
  | some i => charges p i
  | none => 0

omit [Fintype T] [LinearOrder T] in
theorem rooted_honest (hh : Feasible r angle q p) (h0 : ∀ a i, 0 ≤ p a i) :
    Honest (rootedValues r angle q) (rootedPrice p) := by
  rintro (_|i) (_|j)
  · exact le_rfl
  · simpa [rootedValues, rootedPrice, charges] using h0 j.1 j.2
  · simpa [rootedValues, rootedPrice] using hh.2 i
  exact hh.1 i j

inductive Radial (a : A) : (i : T) → Route none (some (a,i)) → Prop
  | first {i : T} (h : IsBot i) :
      Radial a i (.cons .nil ())
  | step {k i : T} {d : Route none (some (a,k))}
      (h : Radial a k d) (hk : k < i) (hn : nextType k = i) : Radial a i (d.cons ())

theorem radial_exists (a : A) (i : T) : ∃ d, Radial a i d := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases first_or_previous i with h | ⟨k,hk,hn⟩
    · exact ⟨_, .first h⟩
    obtain ⟨d,hd⟩ := ih k hk
    exact ⟨_, .step hd hk hn⟩

/-- Every route from the outside option through consecutive radii at one angle has cost equal to the discrete envelope price for that common radial schedule. -/
theorem Radial.cost_eq (r R : T → ℝ) (angle : A → ℝ)
    {a : A} {i : T} {d : Route none (some (a,i))} (h : Radial a i d) :
    cost (arc (rootedValues r angle (aligned angle R))) d = price r R i := by
  induction h with
  | first h =>
    simp [bottom_price r R h, arc, rootedValues, values, aligned, gross_ray]
  | step _ _ hn ih =>
    rw [cost_cons, ih]
    simp only [arc, rootedValues, values, aligned, gross_ray, project_self]
    linarith [price_rise r R hn]

/-- For one buyer with private two-good values on a finite polar grid of strictly increasing
nonnegative radii with positive product weights, quasilinear dot-product payoffs and cost equal to
half the squared bundle length, in every profit-maximizing truthful menu of signed bundles with
the zero bundle free as an outside option, a shortest path from that option visits consecutive
radii at the destination angle and costs exactly the destination price (6.5.3). -/
theorem radial_shortest [Fintype A] (hr : StrictMono r) (hr0 : ∀ i, 0 ≤ r i)
    (hf : ∀ i, 0 < f i) (hg : ∀ a, 0 < g a) (ho : IsOpt r f angle g q p)
    (a : A) (i : T) :
    (∃ d, Radial a i d ∧ cost (arc (rootedValues r angle q)) d = p a i) ∧
    ∀ d : Route none (some (a,i)), p a i ≤ cost (arc (rootedValues r angle q)) d := by
  obtain ⟨R,hm,hR,he⟩ := optimum_exists hr hr0 hf hg angle
  obtain ⟨rfl,rfl⟩ := (he _ _).mp ho
  obtain ⟨d,hd⟩ := radial_exists a i
  refine ⟨⟨d,hd,hd.cost_eq r R angle⟩, fun e => ?_⟩
  have hh := rooted_honest ho.1 (fun _ i => price_nonneg hr0 hm hR i)
  simpa only [rootedPrice, charges, sub_zero] using ((honest_iff.mp hh).bound e)

end
end Vohra.Wilson
