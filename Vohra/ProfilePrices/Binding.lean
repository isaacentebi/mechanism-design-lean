module

public import Vohra.ProfilePrices.Checks

@[expose] public section

/-! The shortest-path argument on page 111 applies separately to each
bidder at each fixed report of the opponents. -/

namespace Vohra.Profiles
open Function
attribute [local instance] Network.complete
variable {m n k : ℕ} {M : Market m n k}

namespace PriceSearch

theorem highest_payoff (M : Market m n k) (i : Fin m) (r : Profile m n) (t s : Fin n) :
    payoff M (highest M) i (update r i t) s =
      M.input i r t s - Checker.highest (M.input i r) s := by
  simp only [payoff,highest,update_self,update_idem,Market.input_update]
  rfl

end PriceSearch

/-- On a finite rational market passing the full scan, each highest charge is certified by a shortest walk of binding deviations from a type with zero truthful payoff at those same opponents' reports. -/
theorem highest_shortest (h : obstruction M = none) (i : Fin m) (r : Profile m n) :
    ∃ t, payoff M (highest M) i (update r i t) t = 0 ∧
      realCharges (highest M) i r = M.realValue i t (M.give (update r i t)) +
        Network.dist (IC.arc (IC.slice M.realValue M.give i r)) t (r i) ∧
      ∃ c : Network.Route t (r i),
        Floyd.reports c = (Floyd.paths (IC.arc (M.input i r)) t (r i)).moves ∧
        Network.cost (IC.arc (IC.slice M.realValue M.give i r)) c =
          Network.dist (IC.arc (IC.slice M.realValue M.give i r)) t (r i) ∧
        ∀ b ∈ Floyd.reports c, payoff M (highest M) i (update r i b.1) b.1 =
          payoff M (highest M) i (update r i b.1) b.2 := by
  have reg := (Checker.regular_iff_payments _).mpr (obstruction_none_iff_payments.mp h i r)
  obtain ⟨t,bind,price,c,moves,cost,gain⟩ := Checker.highest_shortest reg (r i)
  refine ⟨t,?_,price,c,moves,cost,?_⟩
  · rw [PriceSearch.highest_payoff,bind,sub_self]
  intro b hb
  rw [PriceSearch.highest_payoff,PriceSearch.highest_payoff]
  exact (sub_eq_zero.mp (gain b hb)).symm

end Vohra.Profiles
