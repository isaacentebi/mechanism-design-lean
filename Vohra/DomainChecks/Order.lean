module

public import Vohra.DomainChecks.Signals

@[expose] public section

/-! Theorem 4.5.1. To obtain the equivalence for all quantity rules, the
strict order must agree with marginal value at each rival profile. The
test rules in the converse use only zero and one for one chosen bidder. -/

namespace Vohra.DomainChecks.Signals
open IC IC.Interdependent Function
noncomputable section

/-- For any number of quasilinear agents with a common nonempty partially ordered signal set and
values linear in own quantity, ex-post truthful pricing is equivalent to own quantity never falling
as own signal rises for every real quantity rule exactly when strict signal and marginal value
rankings agree for each agent at each fixed profile of other signals (Theorem 4.5.1). -/
theorem pointwise_exact {I T : Type} [DecidableEq I] [PartialOrder T] [Nonempty T]
    (v : Marginal I T) :
    (∀ i r s t, s < t ↔ v i (update r i s) < v i (update r i t)) ↔
    ∀ q : (I → T) → I → ℝ, (∃ p, EPIC (utility v) q p) ↔
      ∀ i r, Monotone fun t => q (update r i t) i := by
  classical
  refine ⟨fun h q => pointwise_order v q h,?_⟩
  intro all i r s t
  constructor
  · intro st
    by_contra! h
    let a := v i (update r i s)
    let q (x : I → T) (j : I) : ℝ :=
      if j = i ∧ (a < v j x ∨ (a = v j x ∧ x j = s)) then 1 else 0
    have truth : ByValue v q := by
      intro j x u w hu
      unfold q
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        refine h2 ⟨h1.1,.inl (lt_of_le_of_lt ?_ hu)⟩
        rcases h1.2 with l | ⟨l,_⟩
        · exact l.le
        · exact l.le
      · exact zero_le_one
      · exact le_rfl
    have mono := (all q).mp ((epic_value v q).mpr truth) i r st.le
    have hn : ¬ a < v i (update r i t) := not_lt.mpr h
    norm_num [q,hn,st.ne.symm,a] at mono
  · intro h
    let q (x : I → T) (j : I) : ℝ := if j = i ∧ s ≤ x j then 1 else 0
    have mono : ∀ j r, Monotone fun t => q (update r j t) j := by
      intro j x u w hu
      simp only [q,update_self]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (h2 ⟨h1.1,h1.2.trans hu⟩).elim
      · exact zero_le_one
      · exact le_rfl
    have truth := (epic_value v q).mp ((all q).mpr mono) i r s t h
    have le : s ≤ t := by
      by_contra hn
      norm_num [q,hn] at truth
    exact lt_of_le_of_ne le (fun e => h.ne (by rw [e]))

end
end Vohra.DomainChecks.Signals
