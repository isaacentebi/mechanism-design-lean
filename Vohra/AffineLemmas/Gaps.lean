module

public import Vohra.Roberts.Affine

@[expose] public section

/-! Section 4.2.4, pages 55–57. The book indexes an arc by the rival first
and the winner second. The shifted threshold takes the winner first.
The vector 1 has one in every coordinate. -/

namespace Vohra.Roberts
open Finset Function
noncomputable section

variable {I T A : Type}

/-- U(a,b) consists of all advantages of b over a at profiles selecting b. -/
def U (v : I → T → A → ℝ) (g : (I → T) → A) (a b : A) : Set (I → ℝ) :=
  {x | ∃ r, g r = b ∧ gap v r b a = x}

variable [DecidableEq I] {v : I → T → A → ℝ} {g : (I → T) → A} {a b c : A}
    {x y : I → ℝ} {ε : ℝ}

/-- If agents can report arbitrary value differences, every outcome can win and swapping
one agent’s outcomes across two own reports never raises combined value, each pair a and b
has an attainable vector of individual advantages for b over a when b wins. -/
theorem Rule.U_nonempty (h : Rule v g) (a b : A) : (U v g a b).Nonempty := by
  obtain ⟨r, hr⟩ := h.onto b
  exact ⟨_, r, hr, rfl⟩

/-- If agents can report arbitrary value differences, every outcome can win and swapping
one agent’s outcomes across two own reports never raises combined value, the only vector of
individual advantages of a winning outcome over itself is zero. -/
theorem Rule.U_self (h : Rule v g) (a : A) : U v g a a = {0} := by
  ext x
  constructor
  · rintro ⟨r, _, rfl⟩
    exact Set.mem_singleton_iff.mpr (funext fun i => sub_self _)
  · rintro (rfl : x = 0)
    obtain ⟨r, hr⟩ := h.onto a
    exact ⟨r, hr, funext fun i => sub_self _⟩

variable [Fintype I]

/-- For finitely many agents who can each report any private value vector up to a constant, if every
outcome can win and swapping two types’ outcomes for one agent with other reports fixed never raises
their combined value, any combination of larger or unchanged individual value gaps for a winner over
a distinct rival occurs at some profile with the same winner. -/
theorem Rule.U_upper (h : Rule v g) (ab : a ≠ b) : IsUpperSet (U v g a b) := by
  classical
  intro x y le hx
  -- Keep the original report at every unchanged coordinate.
  have change (J : Finset I) : (fun i => if i ∈ J then y i else x i) ∈ U v g a b := by
    induction J using Finset.induction_on with
    | empty => simpa using hx
    | @insert i J out ih =>
      rcases (le i).eq_or_lt with same | better
      · convert ih using 1
        funext j
        by_cases ji : j = i
        · subst j
          simp [same]
        simp [ji]
      obtain ⟨r, hr, old⟩ := ih
      let d (k : A) := if k = a then y i else gap v r b k i + 1
      obtain ⟨t, z, val⟩ := h.rich i fun k => if k = b then 0 else -d k
      have new (k : A) (kb : k ≠ b) : v i t b - v i t k = d k := by simp [val, kb]
      refine ⟨update r i t, ?_, ?_⟩
      · by_contra lose
        have gain : gap v r b (g (update r i t)) i < d (g (update r i t)) := by
          by_cases win : g (update r i t) = a
          · simpa [win, d, old, out] using better
          simp [d, win]
        have pair := h.pair i r (r i) t
        simp only [IC.slice, IC.table, update_eq_self, hr] at pair
        unfold gap at gain
        linarith [new _ lose]
      funext j
      by_cases ji : j = i
      · subst j
        simpa [gap, d] using new a ab
      simpa [gap, ji] using congrFun old j
  simpa using change univ

/-- With unrestricted comparisons, an onto rule satisfying unilateral two-cycle
inequalities on finitely many agents realizes either a specified gap or its
negative on the reverse arc for distinct outcomes. -/
theorem Rule.U_cover (h : Rule v g) (ab : a ≠ b) (x : I → ℝ) :
    x ∈ U v g a b ∨ -x ∈ U v g b a := by
  obtain ⟨r, win, eq⟩ := h.isolate ab.symm x
  rcases win with win | win
  · exact Or.inl ⟨r, win, eq⟩
  refine Or.inr ⟨r, win, ?_⟩
  rw [← eq]
  funext i
  simp [gap]

/-- For an onto rule with unrestricted differences and unilateral two-cycle
inequalities on finitely many agents, a reverse winning gap strictly below
the negative of a proposed gap rules it out for distinct outcomes. -/
theorem Rule.U_exclude (h : Rule v g) (ab : a ≠ b) (pos : 0 < ε)
    (rev : -x - ε • (1 : I → ℝ) ∈ U v g b a) : x ∉ U v g a b := by
  rintro ⟨r, hr, rfl⟩
  obtain ⟨s, hs, eq⟩ := rev
  apply h.no_switch hr ab.symm _ hs
  intro i
  have e := congrFun eq i
  simp only [gap, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one] at e ⊢
  linarith

section Height
variable [Nonempty I]

def maxGap (x : I → ℝ) : ℝ := univ.sup' univ_nonempty x

/-- The book's h(a,b) is the infimum of the largest individual advantage. -/
def height (v : I → T → A → ℝ) (g : (I → T) → A) (a b : A) : ℝ :=
  sInf (maxGap '' U v g a b)

theorem Rule.threshold_glb (h : Rule v g) (ab : a ≠ b) :
    IsGLB (maxGap '' U v g a b) (threshold v g b a 0) := by
  constructor
  · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    apply h.won ab.symm hr
    intro i
    rw [Pi.zero_apply, zero_add]
    exact le_sup' (gap v r b a) (mem_univ i)
  · intro l hl
    apply le_csInf (h.levels_nonempty b a 0)
    rintro z ⟨r, hr, lt⟩
    apply le_trans (hl ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
    exact (sup'_le_iff _ _).mpr fun i _ => by simpa using (lt i).le

/-- For a finite nonempty group with unrestricted value differences and an onto rule where
swapping one agent’s outcomes across two own reports never raises combined value, for
distinct a and b the infimum of the largest individual advantage of b over a when b wins
equals the infimum of strict common upper bounds at some such win. -/
theorem Rule.height_eq_threshold (h : Rule v g) (ab : a ≠ b) :
    height v g a b = threshold v g b a 0 := by
  have glb := h.threshold_glb ab
  exact (isGLB_csInf ((h.U_nonempty a b).image maxGap) ⟨_, glb.1⟩).unique glb

theorem Rule.height_self (h : Rule v g) (a : A) : height v g a a = 0 := by
  rw [height, h.U_self, Set.image_singleton, csInf_singleton]
  exact sup'_const univ_nonempty 0

/-- For a finite nonempty group with all private value vectors available up to a constant per agent,
if every outcome can win and swapping two types’ outcomes for one agent with other reports fixed
never raises their combined value, the largest individual value advantage of b over a has a finite
infimum across profiles where b wins, even for a = b (Lemma 4.2.17). -/
theorem Rule.height_glb (h : Rule v g) (a b : A) :
    IsGLB (maxGap '' U v g a b) (height v g a b) := by
  rcases eq_or_ne a b with rfl | ab
  · rw [height, h.U_self, Set.image_singleton, csInf_singleton]
    exact isGLB_singleton
  rw [h.height_eq_threshold ab]
  exact h.threshold_glb ab

/-- For a finite nonempty group with unrestricted value differences and an onto rule where
swapping one agent’s outcomes across two own reports never raises combined value, b cannot
win if every individual advantage of b over a is below the infimum of the largest such
advantage across profiles selecting b. -/
theorem Rule.below_height (h : Rule v g) {r : I → T}
    (lt : ∀ i, gap v r b a i < height v g a b) : g r ≠ b := by
  intro win
  have bound : height v g a b ≤ maxGap (gap v r b a) :=
    (h.height_glb a b).1 ⟨_, ⟨r, win, rfl⟩, rfl⟩
  exact bound.not_gt ((sup'_lt_iff _).mpr fun i _ => lt i)

/-- For a finite nonempty group with unrestricted value differences and an onto rule where
swapping one agent’s outcomes across two own reports never raises combined value, for
distinct a and b every number above the infimum of the largest individual advantage of b
over a when b wins occurs as every agent’s advantage at some such win. -/
theorem Rule.above_height (h : Rule v g) (ab : a ≠ b) {z : ℝ}
    (lt : height v g a b < z) : z • (1 : I → ℝ) ∈ U v g a b := by
  rw [h.height_eq_threshold ab] at lt
  obtain ⟨r, hr, better⟩ := h.below lt
  exact h.U_upper ab (fun i => by simpa using (better i).le) ⟨r, hr, rfl⟩

/-- For a finite nonempty group with all private value vectors available up to a constant per agent,
if every outcome can win and swapping two types’ outcomes for one agent with other reports fixed
never raises their combined value, reversing the outcomes negates the infimum over winning profiles
of the largest individual advantage of the winner over its rival, including zero for a
self-comparison (Lemma 4.2.18). -/
theorem Rule.height_reverse (h : Rule v g) (a b : A) :
    height v g a b + height v g b a = 0 := by
  rcases eq_or_ne a b with rfl | ab
  · simp [h.height_self]
  have e := h.reverse ab 0
  rw [neg_zero] at e
  rw [h.height_eq_threshold ab, h.height_eq_threshold ab.symm, e, neg_add_cancel]

end Height

/-- For finitely many agents who can each report any private value vector up to a constant, if every
outcome can win and swapping two types’ outcomes for one agent with other reports fixed never raises
their combined value, the winning gaps of b over a and c over b plus any common positive increment
give attainable winning gaps of c over a whenever a and c differ (Lemma 4.2.19). -/
theorem Rule.chain_U (h : Rule v g) (ac : a ≠ c) (hx : x ∈ U v g a b)
    (hy : y ∈ U v g b c) (pos : 0 < ε) : x + y + ε • (1 : I → ℝ) ∈ U v g a c := by
  have up (d : I → ℝ) : d ≤ d + ε • (1 : I → ℝ) := fun i => by simp [pos.le]
  by_cases ab : a = b
  · subst b
    rw [h.U_self, Set.mem_singleton_iff] at hx
    rw [hx, zero_add]
    exact h.U_upper ac (up y) hy
  by_cases bc : b = c
  · subst b
    rw [h.U_self, Set.mem_singleton_iff] at hy
    rw [hy, add_zero]
    exact h.U_upper ac (up x) hx
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, eq⟩ := h.chain (Ne.symm bc) (Ne.symm ab) ac.symm
    (x := fun i => gap v s c b i + ε / 2) (y := fun i => gap v r b a i + ε / 2)
    hs hr (fun i => by linarith) (fun i => by linarith)
  refine ⟨t, ht, ?_⟩
  rw [eq]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  ring

end
end Vohra.Roberts
