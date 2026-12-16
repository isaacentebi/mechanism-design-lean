module

public import Vohra.Voluntary.Examples
public import Vohra.TypeExamples.Jump

@[expose] public section

/-! A finite check covers a larger domain when each true-report pair
has exactly the value of its two recorded regions. In that case honesty
forces all reports in one region to carry the same charge. -/

namespace Vohra.Checker
open IC Floyd Examples

section
variable {T : Type} {n : ℕ} {U : Input n} {V : Table T ℝ} {σ : T → Fin n}

/-- When all gross values factor through a finite rational table of nonempty regions, truthful voluntary real schedules on the whole domain are exactly the lifts of truthful voluntary region prices. -/
theorem voluntary_iff_regions (onto : Function.Surjective σ)
    (agree : ∀ t s, V t s = realTable U (σ t) (σ s)) (q : T → ℝ) :
    Honest V q ∧ IR V q ↔
      ∃ p, Honest (realTable U) p ∧ IR (realTable U) p ∧ q = p ∘ σ := by
  constructor
  · obtain ⟨pick,right⟩ := onto.hasRightInverse
    rintro ⟨hq,hi⟩
    refine ⟨q ∘ pick,?_,?_,?_⟩
    · intro t s
      simpa only [Function.comp_apply,agree,right t,right s] using hq (pick t) (pick s)
    · intro t
      simpa only [Function.comp_apply,agree,right t] using hi (pick t)
    funext t
    have a := hq t (pick (σ t))
    have b := hq (pick (σ t)) t
    rw [agree,agree,right] at a b
    change q t = q (pick (σ t))
    linarith
  rintro ⟨p,hp,hi,rfl⟩
  exact ⟨fun t s => by rw [agree,agree]; exact hp _ _,
    fun t => by rw [agree]; exact hi _⟩

/-- If the values of every true-report pair agree with their nonempty regions in a finite rational table, the checker accepts exactly when truthful voluntary real prices exist on the full domain. -/
theorem payments_iff_regions (onto : Function.Surjective σ)
    (agree : ∀ t s, V t s = realTable U (σ t) (σ s)) :
    (∃ p, solve U = .payments p) ↔ ∃ q, Honest V q ∧ IR V q := by
  rw [payments_iff_voluntary]
  constructor
  · rintro ⟨p,hp,hi⟩
    exact ⟨_,(voluntary_iff_regions onto agree _).mpr ⟨p,hp,hi,rfl⟩⟩
  rintro ⟨q,hq⟩
  obtain ⟨p,hp,hi,_⟩ := (voluntary_iff_regions onto agree q).mp hq
  exact ⟨p,hp,hi⟩

/-- If every pair of reports agrees with its nonempty regions in a finite rational table whose final Floyd diagonal is nonnegative, the highest computed charges lift to the greatest truthful voluntary real schedule on the whole domain. -/
theorem highest_regions (onto : Function.Surjective σ)
    (agree : ∀ t s, V t s = realTable U (σ t) (σ s)) (h : Regular (paths (arc U))) :
    IsGreatest {q : T → ℝ | Honest V q ∧ IR V q} (fun t => (highest U (σ t) : ℝ)) := by
  obtain ⟨hp,hi⟩ := (highest_greatest h).1
  refine ⟨(voluntary_iff_regions onto agree _).mpr ⟨_,hp,hi,rfl⟩,?_⟩
  intro q hq t
  obtain ⟨p,hp,hi,rfl⟩ := (voluntary_iff_regions onto agree q).mp hq
  exact highest_dominates hp hi _

end

/-- In Example 9 with the efficient allocation on the whole unit interval and a zero outside option, the greatest truthful voluntary real charges are 1 below one half and 1/2 from one half onward. -/
theorem example9_interval :
    IsGreatest {q : Jump.Bid → ℝ | Honest (table Jump.value Jump.allocation) q ∧
      IR (table Jump.value Jump.allocation) q}
      (fun t => if t.val < 1/2 then 1 else 1/2) := by
  have onto : Function.Surjective Jump.region := by
    intro i
    fin_cases i
    · exact ⟨Jump.low,by norm_num [Jump.region,Jump.low]⟩
    exact ⟨Jump.half,by norm_num [Jump.region,Jump.half]⟩
  have reg := regular_of_honest (real_honest ((audit_iff _ _).mp example9_prices.2.2.2.1))
  have g := highest_regions (U := ex9) onto Jump.agrees reg
  convert g using 1
  funext t
  unfold Jump.region
  split <;> norm_num [example9_prices.2.1,example9_prices.2.2.1]

end Vohra.Checker
