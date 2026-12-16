module

public import Vohra.Rationality.Quasilinear

@[expose] public section

namespace Vohra.Rationality
open Network Finset
noncomputable section

variable {I K : Type} [Fintype K] {p x : I → Bundle K} {B : I → ℝ} {u : Bundle K → ℝ}

def Marginal (p x : I → Bundle K) (B : I → ℝ) (s : I → ℝ) : Prop :=
  (∀ i, 1 ≤ s i) ∧ (∀ i, spend (p i) (x i) < B i → s i = 1)

variable [Fintype I] [Nonempty I]

def slope (p x : I → Bundle K) (u : Bundle K → ℝ) (i j : I) :=
  if 0 < costGap p x i j then max 1 ((u (x j) - u (x i)) / costGap p x i j) else 1

def factor (p x : I → Bundle K) (u : Bundle K → ℝ) (i : I) :=
  univ.sup' univ_nonempty (slope p x u i)

theorem QuasiDemand.marginal (h : QuasiDemand p x B u) : Marginal p x B (factor p x u) := by
  have one (i : I) : 1 ≤ factor p x u i := by
    apply le_trans _ (le_sup' (slope p x u i) (mem_univ i))
    simp [slope, costGap]
  refine ⟨one, fun i sl => le_antisymm ?_ (one i)⟩
  apply sup'_le
  intro j _
  unfold slope
  split
  · rename_i pos
    exact max_le le_rfl ((div_le_iff₀ pos).mpr (by rw [one_mul]; exact h.slack i j sl))
  exact le_rfl

theorem QuasiDemand.supports (h : QuasiDemand p x B u) (i k : I) :
    u (x k) - u (x i) ≤ factor p x u i * costGap p x i k := by
  rcases lt_trichotomy (costGap p x i k) 0 with neg | zero | pos
  · have cheap : spend (p i) (x k) ≤ B i :=
      (sub_nonpos.mp neg.le).trans (h.feasible i).2
    have weak := h.comparison i k cheap
    obtain ⟨j, _, e⟩ := exists_mem_eq_sup' univ_nonempty (slope p x u i)
    unfold factor
    rw [e]
    unfold slope
    split
    · rename_i pos
      rcases le_total ((u (x j) - u (x i)) / costGap p x i j) 1 with a | a
      · rwa [max_eq_left a, one_mul]
      · rw [max_eq_right a]
        exact h.ratio i j k pos neg
    · rwa [one_mul]
  · have cheap : spend (p i) (x k) ≤ B i :=
      (sub_nonpos.mp zero.le).trans (h.feasible i).2
    simpa [zero] using h.comparison i k cheap
  · apply (div_le_iff₀ pos).mp
    apply le_trans _ (le_sup' (slope p x u i) (mem_univ k))
    simp [slope, pos]

/-- For a finite nonempty sample of affordable nonnegative purchases of finitely many
divisible goods at given budgets, one concave utility plus change explains demand without
borrowing exactly when values can be assigned so each value change, even for an unaffordable
switch, is at most the cost change at starting prices times a factor per starting observation
of at least 1, fixed at 1 where money remains. -/
theorem quasi_iff (hx : ∀ i, 0 ≤ x i ∧ spend (p i) (x i) ≤ B i) :
    (∃ u, QuasiDemand p x B u) ↔
      ∃ (y s : I → ℝ), Marginal p x B s ∧ ∀ i j, y j - y i ≤ s i * costGap p x i j := by
  constructor
  · rintro ⟨u, h⟩
    exact ⟨fun i => u (x i), factor p x u, h.marginal, h.supports⟩
  · rintro ⟨y, s, hs, h⟩
    refine ⟨utility p x y s, utility_concave _ _ _ _, hx, ?_⟩
    intro i z _ affordable
    rw [utility_interpolates h i]
    have bound := utility_le p x y s i z
    unfold plane at bound
    rcases (hx i).2.eq_or_lt with tight | slack
    · have diff : spend (p i) z - spend (p i) (x i) ≤ 0 := sub_nonpos.mpr
        (affordable.trans_eq tight.symm)
      linarith [mul_le_mul_of_nonpos_right (hs.1 i) diff]
    · rw [hs.2 i slack] at bound
      linarith

/-- For a finite nonempty sample of affordable nonnegative purchases of finitely many
divisible goods at given budgets, one concave utility plus change explains demand without
borrowing exactly when all cycles, including unaffordable switches, have nonnegative total
cost change after scaling each switch at its starting prices by a factor per starting
observation of at least 1, fixed at 1 where money remains. -/
theorem quasi_cycles_iff (hx : ∀ i, 0 ≤ x i ∧ spend (p i) (x i) ≤ B i) :
    (∃ u, QuasiDemand p x B u) ↔ ∃ s, Marginal p x B s ∧
      @NoNegative I (complete I) (fun i j => s i * costGap p x i j) := by
  let : Quiver I := complete I
  rw [quasi_iff hx]
  constructor
  · rintro ⟨y, s, hs, h⟩
    exact ⟨s, hs, (feasible_iff (connected_complete I)).mp ⟨y, fun i j _ => h i j⟩⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨y, hy⟩ := (feasible_iff (connected_complete I)).mpr h
    exact ⟨y, s, hs, fun i j => @hy i j ()⟩

/-- For a finite nonempty sample of nonnegative purchases of finitely many divisible goods
with every observed bundle affordable at every observation, one concave utility plus change
explains demand without borrowing exactly when each cycle of switches has nonnegative total
cost change at the successive starting prices. -/
theorem affordable_iff (hx : ∀ i, 0 ≤ x i) (all : ∀ i j, spend (p i) (x j) ≤ B i) :
    (∃ u, QuasiDemand p x B u) ↔ AffordableTest p x B := by
  refine ⟨fun ⟨_, h⟩ => h.test, ?_⟩
  intro h
  let : Quiver I := graph fun i j => spend (p i) (x j) ≤ B i
  obtain ⟨y, hy⟩ := finite_feasible_iff.mpr h
  apply (quasi_iff (p := p) (x := x) (B := B) (fun i => ⟨hx i, all i i⟩)).mpr
  exact ⟨y, fun _ => 1, ⟨fun _ => le_rfl, fun _ _ => rfl⟩,
    fun i j => by simpa only [one_mul] using @hy i j ⟨all i j⟩⟩

end
end Vohra.Rationality
