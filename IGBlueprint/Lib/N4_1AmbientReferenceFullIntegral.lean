import IGBlueprint.Lib.N4_1AmbientReferenceSumRead
import IGBlueprint.Lib.N4_1AmbientBrownianStop
import IGBlueprint.Lib.N4_1AmbientReferenceLimitRead

/-! The full finite reference observation has a tested stochastic
integral which is a Borel function of its normalized stopped driver. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand
variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q : ℝ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {Z : Ω → Y} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}

theorem ambient_reference_full_integral (hq : 0<q)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hW : ∀ t, Measurable[F t] (drvW X t)) (hWc : ∀ ω, Continuous (drvW X · ω))
    (hW0 : ∀ ω, (X ω).W 0=0)
    (hgen : ∀ ω, IsGeneratingTrace (X ω).W (X ω).life (X ω).η)
    (hσ : IsStoppingTime F (stopE σ)) (hle : ∀ ω, (σ ω:ℝ≥0∞)≤(X ω).life)
    (hR : Measurable R) (hRc : ∀ c, Continuous (R c).2) (hZ : Measurable Z)
    (hread : ∀ᵐ ω ∂P, R (Z ω)=((σ ω:ℝ≥0∞),fun t => (X ω).W (min t (σ ω))))
    (hpath : ∀ᵐ ω ∂P, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
        (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life ∧
      Continuous (X ω).W ∧ Continuous (B · ω) ∧
      (∀ i, Continuous ((X ω).toDrive.left w i)) ∧ (∀ i, Continuous ((X ω).toDrive.right w i)) ∧
      0<σ ω ∧ (σ ω:ℝ≥0∞)≤(X ω).life)
    (φ : HTest) :
    ∃ J : Ω → ℝ, ∃ j : Y → ℝ, Measurable j ∧ MemLp J 2 P ∧ J=ᵐ[P] j∘Z ∧
      TendstoInMeasure P (predSum (stoppedProcess B (stopE σ)) (ambientTestedPoisson (drvW X) σ φ)) atTop J ∧
      TendstoInMeasure (P.map Z) (ambientReferenceSum q w R φ) atTop j := by
  have hg := ambient_tested_poisson_data hW hWc hW0 hgen hσ hle φ
  have hX := ambient_continuous_brownian_sqMart hB hBc hσ
  obtain ⟨J,hJ,_,hlim⟩ := hX.exists_limit_predSum hσ.measurable' hg
  have hsum : TendstoInMeasure P (fun n => ambientReferenceSum q w R φ n ∘ Z) atTop J :=
    hlim.congr_left (ambient_reference_sum_read hq hR hRc hread hpath φ)
  obtain ⟨j,hj,hJj,_⟩ := ambient_reference_limit_read hZ hZ (Measure.AbsolutelyContinuous.rfl)
    (ambient_reference_sum_measurable hR hRc q w φ) hsum hsum
  have hmap := (N21_2.tendstoInMeasure_map_iff_ae hZ
    (fun n => (ambient_reference_sum_measurable hR hRc q w φ n).aemeasurable) hj.aemeasurable).2
    (hsum.congr_right hJj)
  exact ⟨J,j,hj,hJ,hJj,hlim,hmap⟩

end IGBlueprint.Lib.N4_1
