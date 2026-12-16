module

public import Vohra.InterimProgram.Information
public import Vohra.OutsideReport.Revenue

@[expose] public section

/-! Page 111. Compare the graph with a mandatory zero-price dummy to
the calculation that imposes only the original types' participation. -/

namespace Vohra.InterimProgram
open IC Network OutsideReport
attribute [local instance] Network.complete
noncomputable section

variable {T : Type} [Fintype T] {U : Table T ℝ}

/-- A finite real interim table allows truthful charges with a free zero-value dummy row
and column exactly when the original cycle test succeeds and every highest truthful charge
with participation at zero is nonnegative. -/
theorem dummy_iff (U : Table T ℝ) :
    (∃ q, q none = 0 ∧ Honest (extend U 0) q) ↔
      NoNegative (arc U) ∧ ∀ t, 0 ≤ bill U t := by
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨hp,hi,hn⟩ := (extended_iff _ hq).mp h
    have hc := (rochet U).mp ⟨_,hp⟩
    exact ⟨hc, fun t => (hn t).trans ((greatest hc).2 ⟨hp,hi⟩ t)⟩
  · rintro ⟨hc,hn⟩
    obtain ⟨hp,hi⟩ := (greatest hc).1
    exact ⟨withZero (bill U),rfl,zero_iff.mpr ⟨hp,hi,hn⟩⟩

/-- On any finite real interim table with truthful prices for a free zero-value dummy
row and column, the original highest voluntary charges equal the shortest distances
from the dummy even if some gross values are negative. -/
theorem dummy_bills (h : ∃ q, q none = 0 ∧ Honest (extend U 0) q) :
    bill U = prices U ∘ some :=
  (greatest ((dummy_iff U).mp h).1).unique (OutsideReport.greatest h).2

/-- On a finite rational table admitting truthful real charges, adding a zero-valued
dummy row and column at zero charge preserves feasibility exactly when the checker
gives every type a nonnegative highest truthful charge with voluntary participation. -/
theorem dummy_checker {n : ℕ} (X : Checker.Input n) (h : Implementable (Checker.realTable X)) :
    (∃ q, q none = 0 ∧ Honest (extend (Checker.realTable X) 0) q) ↔
      ∀ t, 0 ≤ Checker.highest X t := by
  rw [dummy_iff, checker X h, and_iff_right ((rochet _).mp h)]
  simp

end
end Vohra.InterimProgram
