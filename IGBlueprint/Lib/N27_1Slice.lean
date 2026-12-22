import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1AmbientCollarEquiv
import IGBlueprint.Lib.N22_1GroundedHarmonic

/-! Node 27.1 (board draft, igc-c2), interface I-b assembled from Lib. At an exit stop, the conditional
law of the field given the stopped prefix, restricted to the slit window `U \ trace`, is the
zero-boundary GFF there plus a harmonic mean. The pieces:
- `N22_1.greenGiven_condDistrib_full`: the conditional law is a zero-boundary extension plus `M`;
- `N22_1.grounded_represents_harmonic`: the grounded mean represents a harmonic function on the slit;
- `N22_1.ambient_restrict_gffLaw`: restricting gives `gffLaw`.
The hypotheses are those of H22's `ExitPrescription`, plus compactness of the stopped trace and
admissibility of the slit window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- **I-b at an exit stop.** -/
theorem ae_slice_gffLaw {U : Window} (hU : LQGMetric.ZBAdmissible U) {J : Measure (ExitPair U)}
    [IsProbabilityMeasure J] {p : Seed} {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    {τ : PlaneRay → ℝ} {Rd : Type} [MeasurableSpace Rd] {H : ExitPair U → Rd} (hH : Measurable H)
    {M : ExitPair U → Fld U} (hgr : ∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x))
    (hGG : GreenGiven J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1)))
    (hgeo : ∀ᵐ x ∂J, IsCompact (x.1.trace (τ x.1)) ∧ x.1.trace (τ x.1) ⊆ points U ∧
      LQGMetric.ZBAdmissible (win (points U \ x.1.trace (τ x.1)))) :
    ∀ᵐ x ∂J, ∃ g : ℂ → ℝ, Harmonic (points (win (points U \ x.1.trace (τ x.1)))) g ∧
      (condDistrib Prod.snd H J (H x)).map
        (InteractingSLE.GFF.restrictDist (win (points U \ x.1.trace (τ x.1)))) =
        gffLaw (win (points U \ x.1.trace (τ x.1))) g := by
  have hA : ∀ᵐ x ∂J, IsOpen (points U \ x.1.trace (τ x.1)) ∧
      points U \ x.1.trace (τ x.1) ⊆ points U := by
    filter_upwards [hgeo] with x hx
    exact ⟨U.isOpen.sdiff hx.1.isClosed, diff_subset⟩
  have hfull := N22_1.greenGiven_condDistrib_full hU measurable_snd.aemeasurable hH hA hGG
  filter_upwards [hfull, hgr, hgeo, hA] with x hx hxg hxgeo hxA
  obtain ⟨ν, hν, hZ, hcd⟩ := hx
  have hDpts : points (win (points U \ x.1.trace (τ x.1))) = points U \ x.1.trace (τ x.1) :=
    hxA.1.interior_eq
  have hDU : win (points U \ x.1.trace (τ x.1)) ≤ U := by
    intro z hz
    exact hxA.2 (interior_subset hz)
  obtain ⟨g, hg, hrep⟩ :=
    N22_1.grounded_represents_harmonic p (τ x.1) hU hDU hDpts hm hxgeo.1 hxgeo.2.1 hxg
  refine ⟨g, hg, ?_⟩
  haveI := hν
  rw [hcd, Measure.map_map (InteractingSLE.GFF.measurable_restrictDist _)
    (N25_2.measurable_add_fld (M x))]
  exact N22_1.ambient_restrict_gffLaw hDU hxgeo.2.2 hZ hg hrep

end IGBlueprint.Lib.N27_1
