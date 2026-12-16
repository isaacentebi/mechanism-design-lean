module

public import Vohra.Roberts.Comparison

@[expose] public section

/-! A shifted version of the book's h(b,a). The threshold at x is the
infimum common increment to x that strictly exceeds a winning gap for a
against b. No claim is made about selection exactly at the threshold. -/

namespace Vohra.Roberts
open Function
noncomputable section

variable {I T A : Type}

def levels (v : I → T → A → ℝ) (g : (I → T) → A) (a b : A) (x : I → ℝ) : Set ℝ :=
  {z | ∃ r, g r = a ∧ ∀ i, gap v r a b i < x i + z}

def threshold (v : I → T → A → ℝ) (g : (I → T) → A) (a b : A) (x : I → ℝ) :=
  sInf (levels v g a b x)

variable [Fintype I] [DecidableEq I] {v : I → T → A → ℝ} {g : (I → T) → A}
    {a b c : A} {x y : I → ℝ} {r : I → T} {z : ℝ}

theorem Rule.levels_nonempty (h : Rule v g) (a b : A) (x : I → ℝ) :
    (levels v g a b x).Nonempty := by
  obtain ⟨r, hr⟩ := h.onto a
  obtain ⟨m, hm⟩ := (Set.finite_range fun i => gap v r a b i - x i).bddAbove
  refine ⟨m + 1, r, hr, fun i => ?_⟩
  have := hm (Set.mem_range_self i)
  linarith

/-- For finitely many agents who can each report any private value vector up to a constant, if every
outcome can win and swapping two types’ outcomes for one agent with other reports fixed never raises
their combined value, the uniform shifts making proposed gaps strictly exceed some winning gaps for
every agent have a finite lower bound for each pair of distinct outcomes. -/
theorem Rule.levels_bounded (h : Rule v g) (ab : a ≠ b) (x : I → ℝ) :
    BddBelow (levels v g a b x) := by
  obtain ⟨s, hs⟩ := h.onto b
  obtain ⟨m, hm⟩ := (Set.finite_range fun i => gap v s a b i - x i).bddBelow
  refine ⟨m, ?_⟩
  rintro z ⟨r, hr, k⟩
  by_contra! lower
  apply h.no_switch hr ab _ hs
  intro i
  have := hm (Set.mem_range_self i)
  linarith [k i]

theorem Rule.below (h : Rule v g) (lt : threshold v g a b x < z) :
    ∃ r, g r = a ∧ ∀ i, gap v r a b i < x i + z := by
  obtain ⟨c, ⟨r, hr, k⟩, e⟩ := exists_lt_of_csInf_lt (h.levels_nonempty a b x) lt
  exact ⟨r, hr, fun i => (k i).trans (by linarith)⟩

theorem Rule.won (h : Rule v g) (ab : a ≠ b) (hr : g r = a)
    (bound : ∀ i, gap v r a b i ≤ x i + z) : threshold v g a b x ≤ z := by
  by_contra! k
  obtain ⟨d, lo, hi⟩ := exists_between k
  have hd : d ∈ levels v g a b x :=
    ⟨r, hr, fun i => (bound i).trans_lt (by linarith)⟩
  exact hi.not_ge (csInf_le (h.levels_bounded ab x) hd)

/-- For finitely many agents who can each report any private value vector up to a constant, if every
outcome can win and swapping two types’ outcomes for one agent with other reports fixed never raises
their combined value, reversing two distinct outcomes and negating the proposed gaps negates the
infimum of uniform shifts that make those gaps strictly exceed some winning gaps for every agent. -/
theorem Rule.reverse (h : Rule v g) (ab : a ≠ b) (x : I → ℝ) :
    threshold v g b a (-x) = -threshold v g a b x := by
  rcases lt_trichotomy (threshold v g a b x) (-threshold v g b a (-x)) with k | k | k
  · obtain ⟨z, lo, hi⟩ := exists_between k
    obtain ⟨r, hr, f⟩ := h.below lo
    obtain ⟨s, hs, q⟩ := h.below (show threshold v g b a (-x) < -z by linarith)
    apply (h.no_switch hr ab _ hs).elim
    intro i
    have := q i
    have := f i
    simp only [gap, Pi.neg_apply] at *
    linarith
  · linarith
  · obtain ⟨z, lo, hi⟩ := exists_between k
    obtain ⟨r, win, e⟩ := h.isolate ab (fun i => x i + z)
    rcases win with win | win
    · exact (hi.not_ge (h.won ab win (fun i => by rw [e]))).elim
    · have low : threshold v g b a (-x) ≤ -z := by
        apply h.won ab.symm win
        intro i
        have k := congrFun e i
        simp only [gap, Pi.neg_apply] at k ⊢
        linarith
      linarith

theorem Rule.triangle (h : Rule v g) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (x y : I → ℝ) : threshold v g a c (x + y) ≤ threshold v g a b x + threshold v g b c y := by
  by_contra! k
  let δ := (threshold v g a c (x + y) - (threshold v g a b x + threshold v g b c y)) / 3
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨r, hr, f⟩ := h.below (lt_add_of_pos_right (threshold v g a b x) pos)
  obtain ⟨s, hs, q⟩ := h.below (lt_add_of_pos_right (threshold v g b c y) pos)
  obtain ⟨t, ht, eq⟩ := h.chain ab bc ac (x := fun i => x i + (threshold v g a b x + δ))
    (y := fun i => y i + (threshold v g b c y + δ)) hr hs f q
  have upper : threshold v g a c (x + y) ≤
      threshold v g a b x + threshold v g b c y + 2 * δ := by
    apply h.won ac ht
    intro i
    rw [eq]
    simp only [Pi.add_apply]
    linarith
  unfold δ at upper
  linarith

/-- For finitely many agents who can each report any private value vector up to a constant, if every
outcome can win and swapping two types’ outcomes for one agent with other reports fixed never raises
their combined value, adding proposed gaps across three distinct outcomes adds their thresholds,
each the infimum of uniform shifts making those gaps strictly exceed some winning gaps for every
agent. -/
theorem Rule.add (h : Rule v g) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (x y : I → ℝ) : threshold v g a c (x + y) = threshold v g a b x + threshold v g b c y := by
  have back := h.triangle bc.symm ab.symm ac.symm (-y) (-x)
  rw [← neg_add_rev, h.reverse ac, h.reverse bc, h.reverse ab] at back
  exact le_antisymm (h.triangle ab bc ac x y) (by linarith)

theorem Rule.antitone (h : Rule v g) (ab : a ≠ b) : Antitone (threshold v g a b) := by
  intro x y le
  apply le_csInf (h.levels_nonempty a b x)
  rintro z ⟨r, hr, k⟩
  exact h.won ab hr fun i => (k i).le.trans (add_le_add_left (le i) z)

theorem Rule.shift (h : Rule v g) (ab : a ≠ b) (x : I → ℝ) (c : ℝ) :
    threshold v g a b (fun i => x i + c) = threshold v g a b x - c := by
  let y (i : I) := x i + c
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    apply le_csInf (h.levels_nonempty a b x)
    rintro z ⟨r, hr, k⟩
    rw [← le_sub_iff_add_le]
    apply h.won ab hr
    intro i
    linarith [k i]
  · apply le_csInf (h.levels_nonempty a b y)
    rintro z ⟨r, hr, k⟩
    rw [sub_le_iff_le_add]
    apply h.won ab hr
    intro i
    have := k i
    unfold y at this
    linarith

end
end Vohra.Roberts
