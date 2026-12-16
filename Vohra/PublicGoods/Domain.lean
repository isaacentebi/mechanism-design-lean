module

public import Vohra.PublicGoods.Profiles
public import Vohra.AffineLemmas.Geometry

@[expose] public section

namespace Vohra.PublicGoods
open Finset Roberts
noncomputable section

/-- With two public goods and no fixed empty-set value, the nonnegative
weakly monotone valuations have nonempty interior in the full four-dimensional
space of real bundle values. -/
theorem full_dimensional : (interior (domain Set.univ)).Nonempty := by
  let center (S : Bundle) : ℝ := 1 + 2 * S.card
  refine ⟨center, mem_interior_iff_mem_nhds.mpr ?_⟩
  refine Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩
  intro u hu
  have near (S : Bundle) := (dist_pi_lt_iff zero_lt_one).mp (Metric.mem_ball.mp hu) S
  simp only [Real.dist_eq, abs_lt, center] at near
  refine ⟨fun S => ?_, ?_, Set.mem_univ _⟩
  · linarith [(near S).1, Nat.cast_nonneg (α := ℝ) S.card]
  intro S T sub
  rcases sub.eq_or_lt with rfl | lt
  · exact le_rfl
  have step : (S.card : ℝ) + 1 ≤ T.card := by
    exact_mod_cast Nat.succ_le_of_lt (card_lt_card lt)
  linarith [(near S).2, (near T).1]

variable {B : Set ℝ}

/-- For any allowed empty-set values, weak monotonicity on the four bundles
prevents an agent from realizing every value vector up to translation. -/
theorem not_rich : ¬ Rich (value (B := B)) := by
  intro rich
  obtain ⟨t, c, h⟩ := rich false (fun S => if S = ∅ then 1 else 0)
  have le : value false t ∅ ≤ value false t univ := t.property.2.1 (empty_subset _)
  rw [h, h] at le
  norm_num at le

/-- For two agents with all nonnegative private values that never fall when a public good is added
and zero allowed for the empty bundle, a single good can win with zero gaps over both goods and the
empty bundle can win with zero gaps over that single good, yet any positive increment to their sum
would require both agents to prefer no goods to both (Lemma 4.2.19). -/
theorem chain_failure (z : 0 ∈ B) :
    0 ∈ U (value (B := B)) choose univ {false} ∧
    0 ∈ U (value (B := B)) choose {false} ∅ ∧
    ∀ ε : ℝ, 0 < ε → (0 + 0 + ε • (1 : Bool → ℝ)) ∉ U (value (B := B)) choose univ ∅ := by
  refine ⟨⟨_, target z {false}, ?_⟩, ⟨_, target z ∅, ?_⟩, ?_⟩
  · funext i
    simp [gap, value, wants]
  · funext i
    simp [gap, value, wants]
  rintro ε pos ⟨r, _, e⟩
  have eq := congrFun e false
  simp only [gap, value, zero_add, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at eq
  have le : (r false).val ∅ ≤ (r false).val univ := (r false).property.2.1 (empty_subset _)
  linarith

end
end Vohra.PublicGoods
