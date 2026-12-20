import IGBlueprint.Lib.N4_1AmbientReferenceDilationCompare
import IGBlueprint.Lib.N4_1AmbientReferenceSuccessRead
import IGBlueprint.Lib.N61_1S

/-! A local reference integral agrees on successful observations with
the common scalar in a differently dilated normalization. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand N61_1 InteractingSLE.Sec7.Dilation
variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {ν : Measure Y} [IsFiniteMeasure ν]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F Q]
    {q : ℝ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {Z : Ω → Y} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} {E : Set Ω}

set_option maxHeartbeats 1000000 in
theorem ambient_reference_scaled_success {c : ℝ≥0} (hc : c≠0) (hq : 0<q)
    (hE : Evolves q w Q F (Stage.toDrive ∘ X) B)
    (hBc : ∀ ω, Continuous (B · ω))
    (hW : ∀ t, Measurable[F t] (drvW X t))
    (hg : ∀ ω, (X ω).generated ∧ (X ω).toDrive.frozen w ∧ (X ω).W 0=0)
    (hσ : IsStoppingTime F (stopE σ)) (hle : ∀ ω, (σ ω:ℝ≥0∞)≤(X ω).life)
    (hσpos : ∀ ω, 0<σ ω)
    {T : ℝ≥0} (hT : ∀ ω, σ ω≤T) {K : ℝ} (hK : 0≤K)
    (hBK : ∀ ω t, |B (min t (σ ω)) ω|≤K)
    (hR : Measurable R) (hRc : ∀ y, Continuous (R y).2) (hZ : Measurable Z)
    (hEm : MeasurableSet E) (hAC : (Q.restrict E).map Z≪ν)
    (hread : ∀ᵐ ω ∂Q.restrict E,
      R (Z ω)=(((σ ω/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c (X ω)).W (min t (σ ω/c))))
    (ξ ξ' : HTest)
    (hpush : ∀ f, against f ξ'=against (fun z => f (z/(√(c:ℝ):ℂ))) ξ)
    {J : Ω → ℝ} {j : Y → ℝ} (hj : Measurable j)
    (hlim : TendstoInMeasure Q (predSum (stoppedProcess B (stopE σ)) (ambientTestedPoisson (drvW X) σ ξ)) atTop J)
    (hν : TendstoInMeasure ν (ambientReferenceSum q (wdil (√(c:ℝ))⁻¹ w) R ξ') atTop j) :
    ∀ᵐ ω ∂Q, ω∈E → J ω=j (Z ω) := by
  let X' (ω : Ω) := sdil c (X ω)
  let v := wdil (√(c:ℝ))⁻¹ w
  let σ' (ω : Ω) := σ ω/c
  have hcpos : 0<c := pos_iff_ne_zero.2 hc
  have hE' : Evolves q v Q (dilFiltration c F) (Stage.toDrive ∘ X') (dilProc c B) :=
    evolves_sdil hc hE
  have hσ' : IsStoppingTime (dilFiltration c F) (stopE σ') := by
    intro t
    change MeasurableSet[F (c*t)] {ω | ((σ' ω:ℝ≥0):ℝ≥0∞)≤t}
    have he : {ω | ((σ' ω:ℝ≥0):ℝ≥0∞)≤t}={ω | stopE σ ω≤(c*t:ℝ≥0)} := by
      ext ω
      simp only [mem_setOf_eq,stopE,ENNReal.coe_le_coe,σ']
      rw [div_le_iff₀ hcpos,mul_comm t]
    rw [he]
    exact hσ (c*t)
  have hle' (ω : Ω) : (σ' ω:ℝ≥0∞)≤(X' ω).life := by
    change ((σ ω/c:ℝ≥0):ℝ≥0∞)≤(X ω).life/(c:ℝ≥0∞)
    rw [ENNReal.coe_div hc]
    exact ENNReal.div_le_div_right (hle ω) _
  have hgen (ω : Ω) : (X' ω).generated ∧ (X' ω).toDrive.frozen v ∧ (X' ω).W 0=0 :=
    ⟨generated_sdil hc (hg ω).1,frozen_sdil hc (hg ω).2.1,by simp [X',sdil,dilPath,(hg ω).2.2]⟩
  have hW' (t : ℝ≥0) : Measurable[dilFiltration c F t] (drvW X' t) :=
    measurable_const.mul (hW (c*t))
  have hWc' (ω : Ω) : Continuous (drvW X' · ω) := (hgen ω).2.1.1
  have hp := ambient_tested_poisson_data hW' hWc' (fun ω => (hgen ω).2.2)
    (fun ω => (hgen ω).1.1) hσ' hle' ξ'
  have hBc' (ω : Ω) : Continuous (dilProc c B · ω) := continuous_dil c (hBc ω)
  obtain ⟨I,hI,hOld,hNew⟩ := ambient_reference_dilation_compare hc hE.2.1 hBc hW
    (fun ω => (hg ω).2.1.1) hσ hT hK hBK ξ ξ' hpush hp
  have hJ : J=ᵐ[Q]I := tendstoInMeasure_ae_unique hlim hOld
  have hpath : ∀ᵐ ω ∂Q, IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR (X' ω).W
        (fun i t => (X' ω).toDrive.left v i t) (fun i t => (X' ω).toDrive.right v i t) (dilProc c B · ω) (X' ω).life ∧
      Continuous (X' ω).W ∧ Continuous (dilProc c B · ω) ∧
      (∀ i, Continuous ((X' ω).toDrive.left v i)) ∧ (∀ i, Continuous ((X' ω).toDrive.right v i)) ∧
      0<σ' ω ∧ (σ' ω:ℝ≥0∞)≤(X' ω).life := by
    filter_upwards [hE'.2.2.2.2.2] with ω hh
    exact ⟨hh,hWc' ω,hBc' ω,fun i => (hgen ω).2.1.2.1 .left i,fun i => (hgen ω).2.1.2.1 .right i,
      div_pos (hσpos ω) hcpos,hle' ω⟩
  have hSuc := ambient_reference_success_read hq hR hRc hZ hEm hAC hread hpath ξ' hj hNew hν
  filter_upwards [hJ,hSuc] with ω h1 h2 hω
  exact h1.trans (h2 hω)

end IGBlueprint.Lib.N4_1
