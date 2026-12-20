import IGBlueprint.Lib.N62_4NormFields
import IGBlueprint.Lib.N2_3Couple

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE QuantumZipper

/-- Transport the actual optional hull coupling across a change of the
finite force labels when the driver, lifetime, field, driving filtration
and both initial and live boundary step readings are preserved. -/
theorem optionalCoupling_same_driver {k : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F F' : Filtration ℝ≥0 mΩ} {nL nR mL mR : ℕ}
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {xL' ρL' : Fin mL → ℝ} {xR' ρR' : Fin mR → ℝ}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {VL' : Fin mL → ℝ≥0 → Ω → ℝ} {VR' : Fin mR → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} {H₀ : Ω → HField}
    (hC : IsOptionalHullCoupling k xL xR ρL ρR P F W VL VR B ζ H₀)
    (hE' : IsIntegratedSLEEvolution k xL' xR' ρL' ρR' P F' W VL' VR' B ζ)
    (hX' : IsMeasurableKilledDriving W VL' VR' ζ)
    (hfiltration : ∀ hX : IsMeasurableKilledDriving W VL VR ζ,
      drivingFiltration P hX=drivingFiltration P hX')
    (hinitial : EqOn (forceBoundaryData k ρL ρR xL xR) (forceBoundaryData k ρL' ρR' xL' xR')
      (forceJumpSet xL xR ∪ forceJumpSet xL' xR')ᶜ)
    (hreading : ∀ᵐ ω ∂P,∀ t : ℝ≥0,(t:ℝ≥0∞)<ζ ω →
      let aL := fun i=>VL i t ω-W t ω
      let aR := fun j=>VR j t ω-W t ω
      let aL' := fun i=>VL' i t ω-W t ω
      let aR' := fun j=>VR' j t ω-W t ω
      EqOn (forceBoundaryData k ρL ρR aL aR) (forceBoundaryData k ρL' ρR' aL' aR')
        (forceJumpSet aL aR ∪ forceJumpSet aL' aR')ᶜ) :
    IsOptionalHullCoupling k xL' xR' ρL' ρR' P F' W VL' VR' B ζ H₀ := by
  have hp := hC.1.2.2.2.2
  obtain ⟨_,hHm,hgff,hX,hstop⟩ := hC
  have hfinite {nL nR : ℕ} (vL : Fin nL → ℝ) (vR : Fin nR → ℝ) :
      (forceJumpSet vL vR).Finite := ((finite_range vL).union (finite_range vR)).insert 0
  refine ⟨hE',hHm,?_,hX',?_⟩
  · intro u' hu'
    obtain ⟨u,hu,-⟩ := Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      (κ := k) (ρL := ρL) (ρR := ρR) (vL := xL) (vR := xR)
    have he := bhe_eq_of_same_steps (hfinite xL xR) (hfinite xL' xR') hinitial hu hu'
    have hEq : (fun φ ω=>H₀ ω φ-∫ z,u' z*φ z)=(fun φ ω=>H₀ ω φ-∫ z,u z*φ z) := by
      funext φ ω
      rw [integral_bhe_eq he φ]
    rw [hEq]
    exact hgff u hu
  · intro τ hτ hτζ
    have hf := hfiltration hX
    have hτ₀ : IsStoppingTime (drivingFiltration P hX) τ := by rw [hf]; exact hτ
    have hσ : hτ₀.measurableSpace=hτ.measurableSpace := Exist.measurableSpace_congr hf hτ₀ hτ
    obtain ⟨hloc,hform⟩ := hstop τ hτ₀ hτζ
    refine ⟨hloc,?_⟩
    intro u' hu' φ
    let T (ω : Ω) := (τ ω).untopD 0
    let aL (ω : Ω) := fun i=>VL i (T ω) ω-W (T ω) ω
    let aR (ω : Ω) := fun j=>VR j (T ω) ω-W (T ω) ω
    let aL' (ω : Ω) := fun i=>VL' i (T ω) ω-W (T ω) ω
    let aR' (ω : Ω) := fun j=>VR' j (T ω) ω-W (T ω) ω
    let u (ω : Ω) := (Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      (κ := k) (ρL := ρL) (ρR := ρR) (vL := aL ω) (vR := aR ω)).choose
    have hu (ω : Ω) : IsBoundedHarmonicExtension (forceBoundaryData k ρL ρR (aL ω) (aR ω))
        (forceJumpSet (aL ω) (aR ω)) (u ω) :=
      (Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
        (κ := k) (ρL := ρL) (ρR := ρR) (vL := aL ω) (vR := aR ω)).choose_spec.1
    have hh := hform u hu φ
    rw [hσ] at hh
    filter_upwards [hh,hreading,hτζ,hp] with ω hω hread hlt hpath hdisj
    have hT : (T ω:ℝ≥0∞)<ζ ω := by
      change (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞)<ζ ω
      rw [Exist.Staged.coe_untopD_of_lt hlt]
      exact hlt
    have he := bhe_eq_of_same_steps (hfinite (aL ω) (aR ω)) (hfinite (aL' ω) (aR' ω))
      (hread (T ω) hT) (hu ω) (hu' ω)
    have hw : ContinuousOn (fun s : ℝ=>W s.toNNReal ω) (Icc 0 (T ω:ℝ)) :=
      hpath.isForcePath.continuousOn_w.comp continuous_real_toNNReal.continuousOn fun s hs=>
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt hT
    rw [hω hdisj,←integral_stopped_bhe_eq he (T ω).coe_nonneg hw φ hdisj]

end IGBlueprint.Lib.N62_4
