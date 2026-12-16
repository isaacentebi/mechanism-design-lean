module

public import Vohra.Efficiency.Ascending

@[expose] public section

/-! Page 108. Equation 5.6 compares both profiles at the prices on
the first profile's entire path. This definition puts no sign restriction
on those prices. The class D can be the whole domain or just two profiles. -/

namespace Vohra.PriceDiscovery
open Efficiency.TwoGoods Efficiency.Packages Finset
noncomputable section

variable {I : Type}

def sameReports (P : Auction I) (v v' : Profile I) :=
  ∀ t i x, Demand (v i) (P v t i) x ↔ Demand (v' i) (P v t i) x

structure PathOn (D : Set (Profile I)) (P : Auction I) : Prop where
  increases : ∀ v ∈ D, ∀ i x, Monotone fun t => P v t i x
  observed : ∀ v ∈ D, ∀ v' ∈ D, sameReports P v v' → P v' = P v

def start : Time := ⟨0, le_rfl, zero_le_one⟩

/-- The auction algorithm on page 91 uses nonnegative prices with zero price for receiving
nothing. -/
def Page91Prices (D : Set (Profile I)) (P : Auction I) :=
  ∀ v ∈ D, ∀ t i, P v t i noneB = 0 ∧ ∀ x, 0 ≤ P v t i x

/-- Step 1 on page 103 initializes all personalized bundle prices at zero. -/
def StartsAtZero (D : Set (Profile I)) (P : Auction I) :=
  ∀ v ∈ D, ∀ i x, P v start i x = 0

variable [DecidableEq I] [Fintype I]

/-- At the final prices the efficient assignment gives everyone a demanded bundle and charges
the posted price, which must be the VCG pivot charge. -/
def PostedVCG (P : Auction I) (v : Profile I) (r : Allocation I) :=
  EfficientAt v r ∧ ∀ i, Demand (v i) (P v finish i) (bundle r i) ∧
    P v finish i (bundle r i) = charge v r i

def Implements (P : Auction I) (v : Profile I) := ∃ r, PostedVCG P v r

/-- A terminal VCG outcome with demanded bundles in particular achieves the efficient sale and
correct charges used in the earlier impossibility proof. -/
theorem Implements.reproduces {P : Auction I} {v : Profile I} (h : Implements P v) :
    Reproduces P v := by
  obtain ⟨r,hr,hi⟩ := h
  exact ⟨r,hr,fun i => (hi i).2⟩

def sellerChoice (p : Profile I) : Allocation I := Classical.choose (attains bundle p univ)

/-- A maximum of total posted charges exists for any finite population, and the seller’s rule
selects such a maximum from the quoted prices alone. -/
theorem sellerChoice_efficient (p : Profile I) : EfficientAt p (sellerChoice p) := by
  intro r
  exact (assignment_le bundle p univ r).trans_eq (Classical.choose_spec (attains bundle p univ))

/-- An efficient assignment attains the full welfare maximum for a finite set of two-good
buyers. -/
theorem efficient_sum {v : Profile I} {r : Allocation I} (h : EfficientAt v r) :
    value bundle v univ = ∑ i, v i (bundle r i) := by
  obtain ⟨s,hs⟩ := attains bundle v univ
  exact le_antisymm (hs.trans_le (h s)) (assignment_le bundle v univ r)

/-- At any efficient sale the VCG charge equals the delivered bundle’s value less the buyer’s
welfare contribution. -/
theorem efficient_charge {v : Profile I} {r : Allocation I} (h : EfficientAt v r) (i : I) :
    charge v r i = v i (bundle r i) - marginal bundle v i := by
  rw [charge, marginal, efficient_sum h]
  linarith [sum_erase_add univ (fun j => v j (bundle r j)) (mem_univ i)]

end
end Vohra.PriceDiscovery
