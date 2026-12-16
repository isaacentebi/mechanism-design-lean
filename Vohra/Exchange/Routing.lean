module

public import Vohra.Exchange.Trade

@[expose] public section

/-! A profile can send probability mass either to the seller keeping the
object or to the buyer receiving it. Unused mass is disposal. The seller's
requested mass is based on one minus the probability of giving up the good. -/

namespace Vohra.Exchange
open Finset LP.Transport
noncomputable section

variable {S B : Type} [Fintype S] [Fintype B] (F : Law S) (G : Law B)

namespace Routing

def recipient (r : S × B) : Bool → S ⊕ B
  | false => .inl r.1
  | true => .inr r.2

def supply (r : S × B) := F.mass r.1 * G.mass r.2

def demand (a : S → ℝ) (d : B → ℝ) : S ⊕ B → ℝ
  | .inl s => F.mass s * (1 - a s)
  | .inr b => G.mass b * d b

def send (x y : Sheet S B) (z : (S × B) × Bool) :=
  supply F G z.1 * (if z.2 then y z.1.1 z.1.2 else 1 - x z.1.1 z.1.2)

theorem positive (r : S × B) : 0 < supply F G r := mul_pos (F.pos _) (G.pos _)

/-- With positive independent finite type probabilities, flows are nonnegative and respect each
profile’s supply exactly when the buyer’s receipt rate lies between zero and the seller’s surrender
rate, which cannot exceed one. -/
theorem within {x y : Sheet S B} : Within (supply F G) (send F G x y) ↔ Possible x y := by
  constructor
  · rintro ⟨nn, cap⟩ s b
    have pos := positive F G (s,b)
    have lo : 0 ≤ supply F G (s,b) * y s b := nn ((s,b),true)
    have hi : 0 ≤ supply F G (s,b) * (1 - x s b) := nn ((s,b),false)
    have e := cap (s,b)
    simp only [Fintype.sum_bool, send, Bool.false_eq_true, ↓reduceIte, ← mul_add] at e
    have le := (mul_le_mul_iff_right₀ pos).mp (e.trans_eq (mul_one _).symm)
    exact ⟨nonneg_of_mul_nonneg_right lo pos, by linarith,
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hi pos)⟩
  · intro h
    constructor
    · rintro ⟨⟨s,b⟩,i⟩
      apply mul_nonneg (positive F G (s,b)).le
      cases i
      · exact sub_nonneg.mpr (h s b).2.2
      · exact (h s b).1
    · rintro ⟨s,b⟩
      simp only [Fintype.sum_bool, send, Bool.false_eq_true, ↓reduceIte, ← mul_add]
      exact mul_le_of_le_one_right (positive F G _).le (by linarith [(h s b).2.1])

variable [DecidableEq S] [DecidableEq B]

/-- For independent finite seller and buyer types with positive probabilities, routing the profile
masses delivers each seller type’s mass times its interim retention rate and each buyer type’s mass
times its interim receipt rate. -/
theorem sent (x y : Sheet S B) :
    delivered recipient (send F G x y) = demand F G (G.rows x) (F.cols y) := by
  funext k
  cases k with
  | inl s =>
    simp [delivered, Fintype.sum_prod_type, recipient, send, supply, demand,
      Law.rows, Law.mean]
    simp only [mul_assoc, ← mul_sum, mul_sub, mul_one, sum_sub_distrib, G.total]
  | inr b =>
    simp [delivered, Fintype.sum_prod_type, recipient, send, supply, demand,
      Law.cols, Law.mean, mul_sum]
    exact sum_congr rfl fun s _ => by ring

/-- For independent full-support laws on two finite supports, implementing reported surrender and receipt probabilities with disposal is equivalent to routing profile mass to retention and delivery. -/
theorem routing_iff {a : S → ℝ} {d : B → ℝ} :
    DisposalReduced F G a d ↔ Feasible recipient (supply F G) (demand F G a d) := by
  constructor
  · rintro ⟨x, y, h, rfl, rfl⟩
    exact ⟨send F G x y, (within F G).mpr h, sent F G x y⟩
  · rintro ⟨z, cap, match'⟩
    let x := fun s b => 1 - z ((s,b),false) / supply F G (s,b)
    let y := fun s b => z ((s,b),true) / supply F G (s,b)
    have e : send F G x y = z := by
      funext w
      obtain ⟨⟨s,b⟩, i⟩ := w
      cases i <;> simp [send, x, y, mul_div_cancel₀ _ (positive F G (s,b)).ne']
    rw [← e] at cap match'
    rw [sent] at match'
    refine ⟨x, y, (within F G).mp cap, funext fun s => ?_, funext fun b => ?_⟩
    · have h : 1 - G.rows x s = 1 - a s :=
        mul_left_cancel₀ (F.pos s).ne' (congrFun match' (.inl s))
      exact sub_right_injective h
    · exact mul_left_cancel₀ (G.pos b).ne' (congrFun match' (.inr b))

end Routing
end
end Vohra.Exchange
