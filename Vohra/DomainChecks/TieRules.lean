module

public import Vohra.DomainChecks.ThreeSignals

@[expose] public section

/-! Page 76. The printed top-crossing condition leaves the handling of
ties open. Making every weak lead strict after an own-signal increase
is exactly what is needed if *every* efficient selection must work. -/

namespace Vohra.DomainChecks.Signals
open IC IC.Interdependent Function Finset
noncomputable section

/-- For finitely many bidders on a nonempty signal line with strictly
increasing own marginal values, all highest-value selections are ex-post
implementable exactly when raising a weak leader makes it strictly best. -/
theorem every_tie_rule {I T : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [LinearOrder T] [Nonempty T] {v : Marginal I T} (hv : Increasing v) :
    TopCrossing v ↔ ∀ w, Highest v w → ∃ p, EPIC (utility v) (award w) p := by
  classical
  refine ⟨fun hc _ hw => top_crossing hv hc hw,?_⟩
  intro all i r s t st win j hj
  by_contra! h
  let a := update r i s
  let b := update r i t
  have ne : b ≠ a := by
    intro he
    have eq := congrFun he i
    simp [a,b] at eq
    exact st.ne eq.symm
  have best (z : I → T) : ∃ k, ∀ l, v l z ≤ v k z := by
    obtain ⟨k,_,hk⟩ := exists_max_image univ (fun l => v l z) univ_nonempty
    exact ⟨k,fun l => hk l (mem_univ _)⟩
  choose w hw using best
  obtain ⟨k,hk,hbest⟩ : ∃ k, k ≠ i ∧ ∀ l, v l b ≤ v k b := by
    by_cases he : w b = i
    · refine ⟨j,hj,fun l => ?_⟩
      exact (show v l b ≤ v i b from he ▸ hw b l).trans h
    · exact ⟨w b,he,hw b⟩
  let pick (z : I → T) := if z = a then i else if z = b then k else w z
  have highest : Highest v pick := by
    intro z l
    by_cases ha : z = a
    · subst z
      simpa [pick] using (show v l a ≤ v i a from win l)
    by_cases hb : z = b
    · subst z
      simpa [pick,ne] using hbest l
    simpa [pick,ha,hb] using hw z l
  have self : pick a = i := by simp [pick]
  have same : pick b = i := (wins_iff hv pick).mp (all pick highest) i r s t st.le self
  exact hk (by simpa [pick,ne] using same)

/-- For the same three strictly interdependent values, always awarding
to bidder two is efficient and ex-post truthful, while giving bidder one
priority at ties makes ex-post truthfulness impossible. -/
theorem priority_matters :
    Highest Three.worth (fun _ => 1) ∧
    (∃ p, EPIC (utility Three.worth) (award (fun _ => 1)) p) ∧
    Highest Three.worth Three.winner ∧
    ¬ ∃ p, EPIC (utility Three.worth) (award Three.winner) p := by
  have inc := (ordered Three.regular.2).1
  refine ⟨fun r => (Three.top 1 r).mpr (.inl rfl),?_,Three.weak_crossing.2.2.1,
    Three.weak_crossing.2.2.2.2.2⟩
  have : Nonempty S := ⟨z⟩
  exact (wins_iff inc _).mpr (fun _ _ _ _ _ h => h)

end
end Vohra.DomainChecks.Signals
