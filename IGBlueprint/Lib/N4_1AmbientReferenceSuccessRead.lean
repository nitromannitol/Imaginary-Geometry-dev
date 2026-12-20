import IGBlueprint.Lib.N4_1AmbientReferenceLimitRead

/-! A successful local reference comparison reads the full common
reference scalar even if its event has only absolutely continuous law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Adapt
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {Q : Measure Ω} [IsFiniteMeasure Q] {ν : Measure Y} [IsFiniteMeasure ν]
    {q : ℝ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {Z : Ω → Y} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} {E : Set Ω}

theorem ambient_reference_success_read (hq : 0<q) (hR : Measurable R) (hRc : ∀ c, Continuous (R c).2)
    (hZ : Measurable Z) (hE : MeasurableSet E) (hAC : (Q.restrict E).map Z≪ν)
    (hread : ∀ᵐ ω ∂Q.restrict E, R (Z ω)=((σ ω:ℝ≥0∞),fun t => (X ω).W (min t (σ ω))))
    (hpath : ∀ᵐ ω ∂Q, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
        (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life ∧
      Continuous (X ω).W ∧ Continuous (B · ω) ∧
      (∀ i, Continuous ((X ω).toDrive.left w i)) ∧ (∀ i, Continuous ((X ω).toDrive.right w i)) ∧
      0<σ ω ∧ (σ ω:ℝ≥0∞)≤(X ω).life)
    (φ : HTest) {J : Ω → ℝ} {j : Y → ℝ} (hj : Measurable j)
    (hlim : TendstoInMeasure Q (predSum (stoppedProcess B (stopE σ)) (ambientTestedPoisson (drvW X) σ φ)) atTop J)
    (hν : TendstoInMeasure ν (ambientReferenceSum q w R φ) atTop j) :
    ∀ᵐ ω ∂Q, ω∈E → J ω=j (Z ω) := by
  let Q' := Q.restrict E
  have hQ' := ambient_tendstoInMeasure_of_le (ν:=Q') Measure.restrict_le_self hlim
  have hread' := ambient_reference_sum_read (P:=Q') hq hR hRc hread (ae_mono Measure.restrict_le_self hpath) φ
  have hJ : TendstoInMeasure Q' (fun n => ambientReferenceSum q w R φ n ∘ Z) atTop J :=
    hQ'.congr_left hread'
  have hfm := ambient_reference_sum_measurable hR hRc q w φ
  have hmap := ambient_tendstoInMeasure_of_ac hAC (fun n => (hfm n).aestronglyMeasurable) hν
  have hmap' := (N21_2.tendstoInMeasure_map_iff_ae hZ (fun n => (hfm n).aemeasurable) hj.aemeasurable).1 hmap
  exact (ae_restrict_iff' hE).1 (tendstoInMeasure_ae_unique hJ hmap')

end IGBlueprint.Lib.N4_1
