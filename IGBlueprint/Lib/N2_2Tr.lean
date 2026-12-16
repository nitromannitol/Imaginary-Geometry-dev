import IGBlueprint.Lib.N2_2RefC
import InteractingSLE.Spec.Sec7.DeterminationGraph
import InteractingSLE.Spec.Exist.Param12Kernel
import InteractingSLE.Spec.Sec5.Aux61CptThm
import InteractingSLE.Spec.Sec5.CrossRestartKernelLifeAe

/-!
# Node 2.2, item 6: transfer of the reference kernel to the signed coupling

Theorems 1.2–1.3 of IG I (proved in Leo's library) give one joint law of the field and the killed driving history for
every optional hull coupling of an ordered word (`Determination.map_field_killedHistory_eq`). The reference coupling
`refμ` is one (`isOptionalHullCoupling_ref`), and events of the driving filtration at a stop are, almost surely, events
of the killed history (`isAeGen_stopped_killedHistory`). Hence on every event `E` of the driving filtration at a stop
`τ` (`setIntegral_cexp_field_eq`):

  `∫_E e^{i h(φ)} dP = ∫_E charGaussian (m(φ) − I_τ(φ)) (G_τ(φ, φ)) dP`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

section Hist

variable {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {nL nR : ℕ} {W : ℝ≥0 → Ω₀ → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω₀ → ℝ} {VR : Fin nR → ℝ≥0 → Ω₀ → ℝ} {ζ : Ω₀ → ℝ≥0∞}

theorem measurable_life_of (hX : IsMeasurableKilledDriving W VL VR ζ) : Measurable ζ := by
  refine measurable_of_Ioi fun x => ?_
  induction x using ENNReal.recTopCoe with
  | top =>
    have e : ζ ⁻¹' Ioi ⊤ = ∅ := by ext ω; simp
    rw [e]; exact MeasurableSet.empty
  | coe r =>
    have h1 := hX r univ MeasurableSet.univ
    simp only [mem_univ, and_true] at h1
    exact h1

/-- **The killed history is measurable.** -/
theorem measurable_killedHistory' (hX : IsMeasurableKilledDriving W VL VR ζ) :
    Measurable (Determination.killedHistory W VL VR ζ) := by
  refine (measurable_life_of hX).prodMk (measurable_pi_iff.2 fun t => ?_)
  intro A hA
  have e : (fun ω => if (t : ℝ≥0∞) < ζ ω then (W t ω, (fun i => VL i t ω), fun i => VR i t ω) else 0) ⁻¹' A =
      {ω | (t : ℝ≥0∞) < ζ ω ∧ (W t ω, (fun i => VL i t ω), fun i => VR i t ω) ∈ A} ∪
        ({ω | (t : ℝ≥0∞) < ζ ω ∧ (W t ω, (fun i => VL i t ω), fun i => VR i t ω) ∈ univ}ᶜ ∩
          {_ω | (0 : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)) ∈ A}) := by
    ext ω
    by_cases h : (t : ℝ≥0∞) < ζ ω <;> simp [h]
  rw [e]
  exact (hX t A hA).union ((hX t univ MeasurableSet.univ).compl.inter (MeasurableSet.const _))

/-- **Events of the killed driving filtration are events of the killed history.** -/
theorem isAeGen_killedDrivingFiltration (hX : IsMeasurableKilledDriving W VL VR ζ) (P₀ : Measure Ω₀)
    (t : ℝ≥0) : IsAeGen P₀ (Determination.killedHistory W VL VR ζ) (killedDrivingFiltration hX t) := by
  refine Sec5.CrossRestart.isAeGen_generateFrom fun E hE => ?_
  obtain ⟨r, -, A, hA, rfl⟩ := hE
  refine ⟨{x | (r : ℝ≥0∞) < x.1 ∧ x.2 r ∈ A}, (measurableSet_lt measurable_const measurable_fst).inter
    (hA.preimage ((measurable_pi_apply r).comp measurable_snd)), Eventually.of_forall fun ω => ?_⟩
  show (ω ∈ {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, fun i => VL i r ω, fun i => VR i r ω) ∈ A}) =
    (ω ∈ Determination.killedHistory W VL VR ζ ⁻¹' {x | (r : ℝ≥0∞) < x.1 ∧ x.2 r ∈ A})
  simp only [mem_setOf_eq, mem_preimage, Determination.killedHistory]
  apply propext
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [if_pos h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [if_pos h1] at h2; exact h2⟩

/-- **Events of the driving filtration at a stop are, almost surely, events of the killed history.** -/
theorem isAeGen_stopped_killedHistory (hX : IsMeasurableKilledDriving W VL VR ζ) {P₀ : Measure Ω₀}
    {τ : Ω₀ → WithTop ℝ≥0} (hτ : IsStoppingTime (drivingFiltration P₀ hX) τ) :
    IsAeGen P₀ (Determination.killedHistory W VL VR ζ) hτ.measurableSpace :=
  Sec5.CrossRestart.isAeGen_stopped
    (IsAeGen.usualAugmentation (fun t => isAeGen_killedDrivingFiltration hX P₀ t)) hτ

end Hist

/-- The space of killed histories of a word. -/
abbrev HistT (w : Word) := ℝ≥0∞ × (ℝ≥0 → ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ))

/-- The killed history of the signed coupling. -/
def khist (w : Word) (X : Ω → Stage) :=
  Determination.killedHistory (drvW X) (drvL w X) (drvR w X) (drvζ X)

/-- **One joint law of field and killed history** for the signed coupling and the reference coupling. -/
theorem map_field_khist_eq (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered) :
    P.map (fun ω => (h ω, khist w X ω)) =
      (refμ hC).map (fun p : Ω × HField => (p.2, khist w X p.1)) := by
  have : IsProbabilityMeasure P := hC.1
  have hdet : LP.HasFieldDeterminedHistories.{0} q w.xL w.xR w.ρL w.ρR :=
    Exist.Param12.hasFieldDeterminedHistories Sec5.Aux61Cpt.theorem12Statement_of_cptCover.{0}
    Sec5.Aux61Cpt.theorem13Statement_of_cptCover.{0} hq hw
  exact Determination.map_field_killedHistory_eq hdet hC.2.1 (isOptionalHullCoupling_ref hC hq)

theorem measurable_khist (hC : SignedCoupling q w P F X B h) : Measurable (khist w X) :=
  measurable_killedHistory' hC.2.1.2.2.2.1

/-- **The field integrals over history events agree.** -/
theorem setIntegral_khist_eq (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    {C : Set (HistT w)}
    (hCm : MeasurableSet C) {f : HField → ℂ} (hf : Measurable f) :
    ∫ ω in khist w X ⁻¹' C, f (h ω) ∂P = ∫ p in (khist w X ∘ Prod.fst) ⁻¹' C, f p.2 ∂(refμ hC) := by
  have hkm := measurable_khist hC
  have hhm : Measurable h := hC.2.1.2.1
  have hS : MeasurableSet (univ ×ˢ C : Set (HField × HistT w)) := MeasurableSet.univ.prod hCm
  have hg : Measurable fun y : HField × HistT w => f y.1 := hf.comp measurable_fst
  have h1 := setIntegral_map (μ := P) hS hg.aestronglyMeasurable (hhm.prodMk hkm).aemeasurable
  have h2 := setIntegral_map (μ := refμ hC) (g := fun p : Ω × HField => (p.2, khist w X p.1)) hS
    hg.aestronglyMeasurable (measurable_snd.prodMk (hkm.comp measurable_fst)).aemeasurable
  rw [map_field_khist_eq hC hq hw] at h1
  rw [h1] at h2
  have e1 : (fun ω => (h ω, khist w X ω)) ⁻¹' (univ ×ˢ C) = khist w X ⁻¹' C := by ext; simp
  have e2 : (fun p : Ω × HField => (p.2, khist w X p.1)) ⁻¹' (univ ×ˢ C) =
      (khist w X ∘ Prod.fst) ⁻¹' C := by ext; simp
  rw [e1, e2] at h2
  exact h2

/-- A stop of the recorded driving filtration is a stop of the coupling filtration. -/
theorem isStoppingTime_filt (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P w X r) τ) : IsStoppingTime (filt F P) τ :=
  Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hC.2.1.1 r hτ

/-- **The transfer identity.** On every event of the driving filtration at a stop `τ`, the field's characteristic
function integrates as the reference kernel. -/
theorem setIntegral_cexp_field_eq (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) {E : Set Ω}
    (hE : MeasurableSet[hτ.measurableSpace] E) (φ : HTest) :
    ∫ ω in E, Complex.exp (Complex.I * (h ω φ : ℂ)) ∂P =
      ∫ ω in E, kexp P X (meanD w q φ) τ (ilimF hC (isStoppingTime_filt hC r hτ) φ) φ ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  have hτF := isStoppingTime_filt hC r hτ
  obtain ⟨C, hCm, hEC⟩ := isAeGen_stopped_killedHistory r hτ E hE
  replace hEC : E =ᵐ[P] khist w X ⁻¹' C := hEC
  have hkm := measurable_khist hC
  have hEF : MeasurableSet[hτF.measurableSpace] E :=
    Ito.measurableSpace_le_of_filtration_le (Ito.drivingFiltration_le_usualAugmentation hC.2.1.1 r) hτ hτF
      E hE
  have hcm : Measurable fun x : HField => Complex.exp (Complex.I * (x φ : ℂ)) := measurable_cexp_apply φ
  rw [setIntegral_congr_set hEC, setIntegral_khist_eq hC hq hw hCm hcm]
  have e : ((khist w X ∘ Prod.fst) ⁻¹' C : Set (Ω × HField)) = Prod.fst ⁻¹' (khist w X ⁻¹' C) := rfl
  rw [e, setIntegral_refμ hC (hkm hCm) hcm, ← setIntegral_href hC hτF hEF φ]
  refine setIntegral_congr_set ?_
  rw [Set.prod_univ, Set.prod_univ]
  exact (Measure.quasiMeasurePreserving_fst.preimage_ae_eq hEC).symm

end IGBlueprint.Lib.N2_2Integrand
