module

public import Vohra.Ascending.Basic

@[expose] public section

/-! Section 5.4.1. A bidder is counted exactly when assigned a demanded
bundle. The test for an undersupplied set is equivalent to Z(K) < 0
when the overdemand program is feasible, as proved in Restricted. -/

namespace Vohra.Ascending
open Finset Efficiency.Packages
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype B] [Nonempty B]
  {e : B} {m : A → I → B} {v p : I → B → ℝ} {a : A} {i : I} {K T : Finset I}

def served (m : A → I → B) (v p : I → B → ℝ) (a : A) :=
  univ.filter (fun i => v i (m a i) - p i (m a i) = surplus v p i)

@[simp] theorem mem_served : i ∈ served m v p a ↔ Demands v p i (m a i) := by
  simp [served, Demands]

variable [Fintype A] [Nonempty A]

def Compatible (m : A → I → B) (e : B) (v p : I → B → ℝ) (a : A) :=
  Supplies m p a ∧ ∀ i, i ∈ served m v p a ∨ m a i = e

def CanServe (m : A → I → B) (e : B) (v p : I → B → ℝ) (K : Finset I) :=
  ∃ a, Compatible m e v p a ∧ K ⊆ served m v p a

def Overdemand (m : A → I → B) (e : B) (v p : I → B → ℝ) :=
  CanServe m e v p ∅ ∧ ¬CanServe m e v p (active v p)

theorem CanServe.mono (h : CanServe m e v p K) (sub : T ⊆ K) : CanServe m e v p T := by
  obtain ⟨a, ha, ok⟩ := h
  exact ⟨a, ha, sub.trans ok⟩

theorem Compatible.inactive (hv : Normal e v) (hp : Normal e p)
    (h : Compatible m e v p a) (hi : i ∉ active v p) : i ∈ served m v p a := by
  rcases h.2 i with d | emp
  · exact d
  rw [mem_served, emp]
  exact inactive_empty hv hp hi

theorem canServe_active (hv : Normal e v) (hp : Normal e p) :
    CanServe m e v p (active v p) ↔ ∃ a, Clears m v p a := by
  constructor
  · rintro ⟨a, ha, ok⟩
    refine ⟨a, ha.1, fun i => mem_served.mp ?_⟩
    by_cases h : i ∈ active v p
    · exact ok h
    · exact ha.inactive hv hp h
  · rintro ⟨a, ha, d⟩
    exact ⟨a, ⟨ha, fun i => .inl (mem_served.mpr (d i))⟩, fun i _ => mem_served.mpr (d i)⟩

theorem Overdemand.strict (hv : Normal e v) (hp : Normal e p) (h : Overdemand m e v p) :
    value m v univ < bound m v p :=
  (weak _ hv hp).lt_of_ne fun e' => h.2 ((canServe_active hv hp).mpr
    ((clears_iff hv hp).mpr e'.symm))

variable [DecidableEq I]

/-- At prices supported only on demanded bundles, discarding unwanted
bundles from any revenue maximizer preserves revenue and all satisfied buyers. -/
theorem compatible_supply (d : Discardable m e) (hp : Normal e p) (f : Fresh v p)
    (h : Supplies m p a) : ∃ z, Compatible m e v p z ∧ served m v p a ⊆ served m v p z := by
  obtain ⟨z, hz⟩ := d a (served m v p a)
  have keep : served m v p a ⊆ served m v p z := by
    intro i hi
    rw [mem_served, hz, ite_eq_left hi]
    exact mem_served.mp hi
  refine ⟨z, ⟨?_, ?_⟩, keep⟩
  · have eq : sales m p z = sales m p a := by
      apply sum_congr rfl
      intro i _
      rw [hz]
      split
      · rfl
      · rename_i miss
        rw [hp.empty]
        exact le_antisymm (hp.nonneg _ _)
          (not_lt.mp fun pos => miss (mem_served.mpr (f _ _ pos)))
    exact eq.trans h
  · intro i
    by_cases hi : i ∈ served m v p a
    · exact .inl (keep hi)
    · exact .inr ((hz i).trans (ite_eq_right hi))

theorem compatible_exists (d : Discardable m e) (hp : Normal e p) (f : Fresh v p) :
    CanServe m e v p ∅ := by
  obtain ⟨a, h⟩ := supply_exists m p
  obtain ⟨z, hz, _⟩ := compatible_supply d hp f h
  exact ⟨z, hz, empty_subset _⟩

structure MinimalShortage (m : A → I → B) (e : B) (v p : I → B → ℝ) (K : Finset I) : Prop where
  active : K ⊆ Ascending.active v p
  short : ¬CanServe m e v p K
  erase : ∀ i ∈ K, CanServe m e v p (K.erase i)

/-- Checking all one-bidder deletions is equivalent to checking all
proper subsets of an undersupplied coalition. -/
theorem minimal_iff :
    MinimalShortage m e v p K ↔ K ⊆ active v p ∧ ¬CanServe m e v p K ∧
      ∀ T ⊂ K, CanServe m e v p T := by
  constructor
  · intro h
    refine ⟨h.active, h.short, ?_⟩
    intro T ht
    obtain ⟨i, hi, miss⟩ := (ssubset_iff_of_subset ht.1).mp ht
    exact (h.erase i hi).mono (subset_erase.mpr ⟨ht.1, miss⟩)
  · rintro ⟨sub, bad, ok⟩
    exact ⟨sub, bad, fun _ hi => ok _ (erase_ssubset hi)⟩

/-- Every undersupplied set of active bidders contains a minimally
undersupplied set, which is nonempty if a compatible assignment exists. -/
theorem exists_minimal (sub : T ⊆ active v p) (no : ¬CanServe m e v p T) :
    ∃ K ⊆ T, MinimalShortage m e v p K := by
  classical
  let L := T.powerset.filter fun S => ¬CanServe m e v p S
  have ne : L.Nonempty := ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl T), no⟩⟩
  obtain ⟨K, h, least⟩ := exists_min_image L card ne
  obtain ⟨sub', bad⟩ := mem_filter.mp h
  have k := mem_powerset.mp sub'
  refine ⟨K, k, minimal_iff.mpr ⟨k.trans sub, bad, ?_⟩⟩
  intro S hs
  by_contra miss
  exact (card_lt_card hs).not_ge (least S
    (mem_filter.mpr ⟨mem_powerset.mpr (hs.1.trans k), miss⟩))

/-- With finitely many buyers, bundles and assignments and real personalized prices, if some
revenue maximizer gives each buyer a best bundle by value minus price or nothing but none serves
all buyers with positive surplus, some group of these buyers cannot be served together even
though each proper subgroup can. -/
theorem Overdemand.minimal (h : Overdemand m e v p) : ∃ K, MinimalShortage m e v p K := by
  obtain ⟨K, _, ok⟩ := exists_minimal (Subset.refl _) h.2
  exact ⟨K, ok⟩

theorem MinimalShortage.nonempty (h : MinimalShortage m e v p K) (ok : CanServe m e v p ∅) :
    K.Nonempty := ne_empty_iff_nonempty.mp fun eq => h.short (eq.symm ▸ ok)

theorem MinimalShortage.overdemand (h : MinimalShortage m e v p K) (ok : CanServe m e v p ∅) :
    Overdemand m e v p := ⟨ok, fun all => h.short (all.mono h.active)⟩

theorem MinimalShortage.witness (h : MinimalShortage m e v p K) (hi : i ∈ K) :
    ∃ a, Compatible m e v p a ∧ K.erase i ⊆ served m v p a ∧ i ∉ served m v p a := by
  obtain ⟨a, ha, sub⟩ := h.erase i hi
  refine ⟨a, ha, sub, fun h' => h.short ⟨a, ha, ?_⟩⟩
  intro j hj
  by_cases t : j = i
  · exact t.symm ▸ h'
  · exact sub (mem_erase.mpr ⟨t, hj⟩)

def count (m : A → I → B) (v p : I → B → ℝ) (K : Finset I) (a : A) :=
  (K ∩ served m v p a).card

theorem count_lt (bad : ¬CanServe m e v p K) (h : Compatible m e v p a) :
    count m v p K a < K.card := by
  apply card_lt_card
  exact ⟨inter_subset_left, fun sub => bad ⟨a, h, sub.trans inter_subset_right⟩⟩

/-- For every minimally undersupplied coalition and each member to be
omitted, a compatible seller optimum serves exactly the other members. -/
theorem MinimalShortage.exact (h : MinimalShortage m e v p K) (hi : i ∈ K) :
    ∃ a, Compatible m e v p a ∧ count m v p K a + 1 = K.card := by
  obtain ⟨a, ha, sub, miss⟩ := h.witness hi
  have eq : K ∩ served m v p a = K.erase i := by
    ext j
    rw [mem_inter, mem_erase]
    exact ⟨fun ⟨hj, ok⟩ => ⟨fun e' => miss (e' ▸ ok), hj⟩,
      fun ⟨ne, hj⟩ => ⟨hj, sub (mem_erase.mpr ⟨ne, hj⟩)⟩⟩
  exact ⟨a, ha, by rw [count, eq, card_erase_add_one hi]⟩

end
end Vohra.Ascending
