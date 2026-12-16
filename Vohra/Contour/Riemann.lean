module

public import Vohra.Contour.Characterization
public import Vohra.Contour.Density
public import Mathlib.Analysis.BoxIntegral.Integrability

@[expose] public section

/-! Ordinary tagged Riemann integration on the one-dimensional unit box.
The bridge to the interval integral uses uniqueness of the common
generalized box integral. -/

namespace Vohra.Contour
open IC IC.Geometry Set MeasureTheory BoxIntegral
noncomputable section

def unitBox : Box Unit := ⟨0, 1, fun _ => zero_lt_one⟩

/-- Tagged Riemann sums on the unit interval converge to v as the mesh tends to zero. -/
def HasRiemannIntegral (f : ℝ → ℝ) (v : ℝ) : Prop :=
  HasIntegral unitBox .Riemann (fun t => f (t ()))
    (volume : Measure (Unit → ℝ)).toBoxAdditive.toSMul v

variable {f : ℝ → ℝ} {v : ℝ}

/-- If a real function has both a tagged Riemann integral and a Lebesgue integral on [0,1],
those two integrals agree. -/
theorem HasRiemannIntegral.eq_intervalIntegral (h : HasRiemannIntegral f v)
    (hi : IntervalIntegrable f volume 0 1) : v = ∫ r in (0 : ℝ)..1, f r := by
  let e := MeasurableEquiv.funUnique Unit ℝ
  have he := volume_preserving_funUnique Unit ℝ
  have J : (unitBox : Set (Unit → ℝ)) = e ⁻¹' Ioc (0 : ℝ) 1 := by
    ext x
    exact ⟨fun hx => hx (), fun hx i => by cases i; exact hx⟩
  have ii : IntegrableOn (fun t : Unit → ℝ => f (t ())) unitBox volume := by
    rw [J]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hi.1
  have eq : (∫ t in (unitBox : Set (Unit → ℝ)), f (t ())) = ∫ r in (0 : ℝ)..1, f r := by
    rw [J, intervalIntegral.integral_of_le zero_le_one]
    exact he.setIntegral_preimage_emb e.measurableEmbedding f _
  exact ((HasIntegral.mono h bot_le).unique (ii.hasBoxIntegral ⊥ rfl)).trans eq

/-- A bounded Lebesgue-integrable real function on [0,1] that is continuous at almost every
point there has a tagged Riemann integral equal to its Lebesgue integral. -/
theorem hasRiemannIntegral_of_ae_continuous (hi : IntervalIntegrable f volume 0 1)
    (hb : ∃ C : ℝ, ∀ r ∈ Icc (0 : ℝ) 1, ‖f r‖ ≤ C)
    (hc : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) 1 → ContinuousAt f r) :
    HasRiemannIntegral f (∫ r in (0 : ℝ)..1, f r) := by
  obtain ⟨C, hC⟩ := hb
  have int : Integrable unitBox .Riemann (fun t => f (t ()))
      (volume : Measure (Unit → ℝ)).toBoxAdditive.toSMul := by
    apply integrable_of_bounded_and_ae_continuousWithinAt
    · exact ⟨C, fun t ht => hC _ ⟨ht.1 (), ht.2 ()⟩⟩
    rw [ae_restrict_iff' unitBox.isCompact_Icc.isClosed.measurableSet]
    filter_upwards [(volume_preserving_funUnique Unit ℝ).quasiMeasurePreserving.ae hc] with t ht hs
    exact ((ht ⟨hs.1 (), hs.2 ()⟩).comp (continuous_apply ()).continuousAt).continuousWithinAt
  obtain ⟨z, hz⟩ := int
  rw [← HasRiemannIntegral.eq_intervalIntegral hz hi]
  exact hz

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
    {g : (K → ℝ) → K → ℝ} {p : (K → ℝ) → ℝ} {x : ℝ → K → ℝ}

/-- For one quasilinear agent with finite-dimensional private dot-product values and truthful
prices, if allocations stay bounded along a continuous piecewise C¹ path of types, tagged Riemann
sums of the allocation dotted with the path’s velocity converge to the change in truthful
utility. -/
theorem riemann_envelope (hp : Obeys S dot g p) (hx : PiecewiseC1 x 0 1)
    (hs : MapsTo x (Icc (0 : ℝ) 1) S) {M : ℝ}
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k, |g (x r) k| ≤ M) :
    HasRiemannIntegral (density g x) (rent dot g p (x 1) - rent dot g p (x 0)) := by
  have h := subgradients_iff.mpr (supports_iff.mp hp)
  obtain ⟨hi, e⟩ := envelope hp (by rwa [uIcc_of_le zero_le_one]) hx.ac
    (M := M) (by rwa [uIcc_of_le zero_le_one])
  rw [← e]
  exact hasRiemannIntegral_of_ae_continuous hi (density_bounded hx hb)
    (density_ae_continuous h hx hs hb)

/-- For one quasilinear agent with private dot-product values on a convex finite-dimensional type
set and allocations bounded on compact subsets, real prices make truth optimal exactly when swapping
any two types’ allocations never raises their combined value and the allocation’s tagged Riemann
line integral along every continuous piecewise C¹ path exists and equals the change in one common
potential. -/
theorem riemann_iff (hS : Convex ℝ S) (hb : BoundedOnCompacts S g) :
    Implementable (restricted S dot g) ↔ Pairwise S dot g ∧
      ∃ u : (K → ℝ) → ℝ, ∀ x, PiecewiseC1 x 0 1 → MapsTo x (Icc (0 : ℝ) 1) S →
        HasRiemannIntegral (density g x) (u (x 1) - u (x 0)) := by
  constructor
  · intro hi
    obtain ⟨p, hp⟩ := implements_iff.mp hi
    refine ⟨hp.pairwise, rent dot g p, fun x hx hs => ?_⟩
    obtain ⟨M, hM⟩ := hb _ hs.image_subset (isCompact_Icc.image_of_continuousOn hx.continuousOn)
    exact riemann_envelope hp hx hs (M := M) fun r hr => hM _ ⟨r, hr, rfl⟩
  · rintro ⟨pairs, u, hu⟩
    refine (path_iff hS (dot_affine S)).mpr ⟨pairs, u, fun s hs t ht => ?_⟩
    have hc : PiecewiseC1 (line s t) 0 1 := .smooth zero_le_one (by unfold line; fun_prop)
    have h := hu _ hc (fun _ hr => line_mem hS hs ht hr)
    rw [line_zero, line_one] at h
    rw [← lineIntegral_line]
    apply Eq.symm
    apply h.eq_intervalIntegral
    rw [density_line]
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact pairs.monotone hS (dot_affine S) hs ht

end
end Vohra.Contour
