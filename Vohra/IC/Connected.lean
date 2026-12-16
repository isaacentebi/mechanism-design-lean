module

public import Vohra.IC.Revenue
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Theorem 4.3.4. A difference of indirect utilities is continuous and takes
only finitely many values on a connected domain, hence is constant. -/

namespace Vohra.IC
open Finset
variable {T A : Type} [TopologicalSpace T] [Fintype A]
  {v : T → A → ℝ} {g : T → A} {p q : T → ℝ}

theorem continuous_surplus (hg : Function.Surjective g)
    (hv : ∀ a, Continuous (fun t => v t a)) (hp : Honest (table v g) p) :
    Continuous (fun t => v t (g t) - p t) := by
  obtain ⟨r,rfl,hr⟩ := menu_of_honest hg hp
  rcases isEmpty_or_nonempty T with he | hne
  · exact continuous_of_discreteTopology
  have ha : Nonempty A := hne.map g
  let f := fun a t => v t a - r a
  have hh : (fun t => v t (g t) - (r ∘ g) t) = univ.sup' univ_nonempty f := by
    funext t
    rw [Finset.sup'_apply]
    exact le_antisymm (Finset.le_sup' (fun a => f a t) (mem_univ (g t)))
      ((Finset.sup'_le_iff _ _).mpr fun a _ => hr t a)
  rw [hh]
  exact Continuous.finset_sup' _ fun a _ => (hv a).sub continuous_const

/-- With other reports fixed, if the type space is connected and a rule reaches every one of
finitely many outcomes whose private values vary continuously with type, any two schedules making
honesty maximize value minus charge differ by a constant (4.3.4). -/
theorem connected_revenue [ConnectedSpace T] (hg : Function.Surjective g)
    (hv : ∀ a, Continuous (fun t => v t a)) : RevenueEquivalent (table v g) := by
  intro p q hp hq
  have h : Continuous (fun t => p t - q t) := by
    have hh := (continuous_surplus hg hv hq).sub (continuous_surplus hg hv hp)
    change Continuous (fun t => v t (g t) - q t - (v t (g t) - p t)) at hh
    simpa only [sub_sub_sub_cancel_left] using hh
  have hf : (Set.range fun t => p t - q t).Finite := by
    obtain ⟨r,er,_⟩ := menu_of_honest hg hp
    obtain ⟨r',er',_⟩ := menu_of_honest hg hq
    apply (Set.finite_range fun a => r a - r' a).subset
    rintro _ ⟨t,rfl⟩
    exact ⟨g t, by rw [er, er']; rfl⟩
  let a := Classical.choice (inferInstance : Nonempty T)
  refine ⟨p a - q a, fun t => ?_⟩
  have hs : p t - q t = p a - q a := by
    by_contra hn
    exact (isPreconnected_range h).infinite_of_nontrivial ⟨_,⟨t,rfl⟩,_,⟨a,rfl⟩,hn⟩ hf
  linarith

end Vohra.IC
