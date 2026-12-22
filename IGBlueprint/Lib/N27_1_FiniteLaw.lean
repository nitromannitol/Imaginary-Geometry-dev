import IGBlueprint.Lib.N27_1_WallLink
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N24_3Proper
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1ProperFieldMarginal
import IGBlueprint.Lib.N25_6WindowReadMeas

/-! The two wall kernels of a cap chart can be joined in one coupling on which the marked
turns agree, at almost every wall field (Node 27.1, piece 12h). -/

set_option autoImplicit false
-- products of several ray codes and fields exceed the default instance size
set_option synthInstance.maxSize 1000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefScale RefSucc
open N4_6FieldCompose N21_2 N22_1

namespace Items
namespace Transfer

variable {k : ℝ} {e : Side}

/-- The law of the field only reads the mean on the window. -/
private theorem gffLaw_eqOn {U : Window} {m m' : ℂ → ℝ} (h : EqOn m m' (points U)) :
    gffLaw U m = gffLaw U m' := by
  have e : ∀ φ : Test U, ∫ z, m z * φ z = ∫ z, m' z * φ z := fun φ => by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points U
    · change m z * φ z = m' z * φ z
      rw [h hz]
    · have h0 : φ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht => hz (φ.tsupport_subset ht)
      change m z * φ z = m' z * φ z
      rw [h0, mul_zero, mul_zero]
  unfold gffLaw GFF
  simp only [e]

/-- A kernel which has the right values on rectangles is a version of any kernel which
disintegrates the same joint law. -/
private theorem kernel_version {Ω B C : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace.CountableOrCountablyGenerated B C]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → B} (hY : Measurable Y)
    {V : Ω → C} (hV : Measurable V) (κ N : Kernel B C) [IsMarkovKernel κ] [IsMarkovKernel N]
    (hκ : ∀ S T, MeasurableSet S → MeasurableSet T →
      P {ω | Y ω ∈ S ∧ V ω ∈ T} = ∫⁻ ω in Y ⁻¹' S, κ (Y ω) T ∂P)
    (hN : (P.map Y) ⊗ₘ N = P.map (fun ω => (Y ω, V ω))) :
    ∀ᵐ y ∂P.map Y, κ y = N y := by
  have h : (P.map Y) ⊗ₘ κ = (P.map Y) ⊗ₘ N := by
    rw [hN]
    refine Measure.ext_prod fun {S T} hS hT => ?_
    rw [Measure.compProd_apply_prod hS hT, setLIntegral_map hS (κ.measurable_coe hT) hY,
      ← hκ S T hS hT, Measure.map_apply (hY.prodMk hV) (hS.prod hT)]
    rfl
  exact Kernel.ae_eq_of_compProd_eq h

/-- An assertion on the first coordinate descends to the first marginal. -/
private theorem ae_marginal {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (R : Measure (X × Y)) [IsFiniteMeasure R] (p : X → Prop) (h : ∀ᵐ r ∂R, p r.1) :
    ∀ᵐ a ∂R.map Prod.fst, p a :=
  ae_map_pred_sigmaFinite (p := p) measurable_fst h

set_option maxHeartbeats 1000000 in
theorem finiteLaw (hk : flowing k) (eleven : I11 k)
    {U : Window} {z : ℂ} {g a L} (h : capOK U k e z g a L)
    {B O : Window} (hB : exitWindow B O)
    (hO : insideCompactly O (capChart z g a).U)
    {K : Kernel (Fld O) PlaneRay}
    {D : Kernel (Fld ((capChart z g a).image O)) PlaneRay}
    (hK : seam k B O K)
    (hD : seam k ((capChart z g a).image B) ((capChart z g a).image O) D) :
    let C := capChart z g a
    ∃ A, MeasurableSet[nearFld trialDisk] A ∧
      (gffLaw hWin (fun _ => e.sign * lam k)) Aᶜ = 0 ∧
      ∀ H ∈ A, let Y := moveField (C.image O) Complex.I 0 H
               joined C B L (K (inverseField C k O Y)) (D Y) := by
  intro C
  have h22 : H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hp : (Seed.flow k 0 0).good := flow_good' hk
  obtain ⟨-, -, -, -, -, -, hgood0, hUm0, hanch0⟩ := h
  have hgood : C.good := hgood0
  have hUm : properData C.U (physMean k e C) := hUm0
  have hanch : anchored (points C.V) C.g C.a (centerL L) := hanch0
  have hK' : seam k B O K := hK
  have hD' : seam k (C.image B) (C.image O) D := hD
  have hO0 : insideCompactly O C.U := hO
  -- the chart and the windows
  have hOU : points O ⊆ points C.U := subset_closure.trans hO0.2
  have hOC : O ≤ C.U := hOU
  have hBU : exitWindow B C.U :=
    ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.trans (subset_closure.trans hO0.2)⟩
  obtain ⟨himg, hgbij, hsubV⟩ := N24_3.image_points hgood hOC
  have hfbij := (N24_3.chart_bijections hgood).1
  have hgbij' := (N24_3.chart_bijections hgood).2
  have hfg : ∀ w ∈ points C.U, C.g (C.f w) = w := fun w hw => hgood.2.2.2.2.2.1.1 hw
  have hgf : ∀ w ∈ points C.V, C.f (C.g w) = w := fun w hw => hgood.2.2.2.2.2.1.2 hw
  have hV : points C.V = {w : ℂ | w + Complex.I ∈ trialDisk} := points_capV z g a
  have hOI : ∀ w ∈ points (C.image O), w + Complex.I ∈ trialDisk := by
    intro w hw
    have h1 : w ∈ points C.V := hsubV hw
    rw [hV] at h1
    exact h1
  have hO' : insideCompactly (C.image O) C.V := by
    have hKc : IsCompact (C.f '' closure (points O)) :=
      hO0.1.image_of_continuousOn (hfbij.1.continuousOn.mono hO0.2)
    have hcl : closure (points (C.image O)) ⊆ C.f '' closure (points O) := by
      refine closure_minimal ?_ hKc.isClosed
      rw [himg]
      exact image_mono subset_closure
    exact ⟨hKc.of_isClosed_subset isClosed_closure hcl,
      hcl.trans (image_subset_iff.2 fun w hw => hfbij.2.mapsTo (hO0.2 hw))⟩
  have hfO : MapsTo C.f (points O) (points (C.image O)) := by
    intro w hw
    rw [himg]
    exact mem_image_of_mem _ hw
  have ha1 : ContinuousOn (fun y => -chi k * C.a y) (points (C.image O)) :=
    continuousOn_const.mul (hanch.2.1.1.mono hsubV)
  have ha2 : ContinuousOn (fun z => -chi k * -C.a (C.f z)) (points O) :=
    continuousOn_const.mul
      (hanch.2.1.1.comp (hfbij.1.continuousOn.mono hOU) (hfbij.2.mapsTo.mono_left hOU)).neg
  have hca : ContinuousOn (fun y => -chi k * C.a y) (points C.V) :=
    continuousOn_const.mul hanch.2.1.1
  obtain ⟨F, hFdef⟩ : ∃ F : Fld O → Fld (C.image O),
      F = pullAdd (C.image O) C.g (fun y => -chi k * C.a y) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hFdef]
    exact measurable_pullAdd_window hgbij.1 hgbij.2.injOn hgbij.2.mapsTo ha1
  have hGm : Measurable (inverseField C k O) :=
    measurable_pullAdd_window (hfbij.1.mono hOU) (hfbij.2.injOn.mono hOU) hfO ha2
  -- changing chart commutes with restriction
  have hF : ∀ x : Fld C.U,
      restrictField (C.image O) (C.write k x) = F (restrictField O x) := by
    intro x
    rw [hFdef, ← pullAdd_id_restrict hsubV, ← pullAdd_id_restrict hOC]
    change pullAdd (C.image O) id (fun _ => 0)
        (pullAdd C.V C.g (fun y => -chi k * C.a y) x) =
      pullAdd (C.image O) C.g (fun y => -chi k * C.a y) (pullAdd O id (fun _ => 0) x)
    rw [pullAdd_comp (U := C.U) (V := C.V) (W := C.image O) hgbij'.1 hgbij'.2.injOn
        hgbij'.2.mapsTo hca differentiableOn_id (injOn_id _) hsubV continuousOn_const,
      pullAdd_comp (U := C.U) (V := O) (W := C.image O) differentiableOn_id (injOn_id _) hOC
        continuousOn_const hgbij.1 hgbij.2.injOn hgbij.2.mapsTo ha1]
    refine N4_6FieldRead.pullAdd_congr_on x (fun w _ => rfl) (fun w _ => ?_)
    simp
  have hG : ∀ x : Fld C.U,
      inverseField C k O (restrictField (C.image O) (C.write k x)) = restrictField O x := by
    intro x
    rw [hF x, hFdef, ← pullAdd_id_restrict hOC x]
    change pullAdd O C.f (fun z => -chi k * -C.a (C.f z))
        (pullAdd (C.image O) C.g (fun y => -chi k * C.a y)
          (pullAdd O id (fun _ => 0) x)) = pullAdd O id (fun _ => 0) x
    rw [pullAdd_comp (U := O) (V := C.image O) (W := O) hgbij.1 hgbij.2.injOn hgbij.2.mapsTo
      ha1 (hfbij.1.mono hOU) (hfbij.2.injOn.mono hOU) hfO ha2]
    have h1 : pullAdd (U := O) O (C.g ∘ C.f)
        (fun z => -chi k * C.a (C.f z) + -chi k * -C.a (C.f z))
        (pullAdd O id (fun _ => 0) x) =
        pullAdd (U := O) O id (fun _ => 0) (pullAdd O id (fun _ => 0) x) := by
      refine N4_6FieldRead.pullAdd_congr_on _ (fun w hw => hfg w (hOU hw)) (fun w _ => ?_)
      ring
    rw [h1, pullAdd_comp (U := C.U) (V := O) (W := O) differentiableOn_id (injOn_id _) hOC
      continuousOn_const differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on x (fun w _ => rfl) (fun w _ => ?_)
    simp
  -- the coupling of the two exit laws
  have hVm : properData C.V (C.imageMean k (physMean k e C)) :=
    N24_3.image_properData hgood hUm k
  have hBV : exitWindow (C.image B) C.V := N24_3.image_exitWindow hgood hBU
  have hGiv1 := hK'.2 C.U (physMean k e C) hUm hO0
  have hGiv2 := hD'.2 C.V (C.imageMean k (physMean k e C)) hVm hO'
  obtain ⟨P, hPc, hae, -, -⟩ := eleven e C B (centerL L) hgood hUm hBU hanch
  obtain ⟨J, hJ⟩ : ∃ J, J = exitJoint (Seed.flow k 0 0) (physMean k e C) B C.U := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = exitJoint (Seed.flow k 0 0)
      (C.imageMean k (physMean k e C)) (C.image B) C.V := ⟨_, rfl⟩
  rw [← hJ, ← hW] at hPc
  rw [← hJ] at hGiv1
  rw [← hW] at hGiv2
  have hPrJ : ExitPrescription (Seed.flow k 0 0) (physMean k e C) B J := by
    rw [hJ]
    exact Classical.epsilon_spec
      ((h22 (Seed.flow k 0 0) C.U (physMean k e C) hp hUm).1 B hBU).1.exists
  have hPrW : ExitPrescription (Seed.flow k 0 0) (C.imageMean k (physMean k e C))
      (C.image B) W := by
    rw [hW]
    exact Classical.epsilon_spec
      ((h22 (Seed.flow k 0 0) C.V _ hp hVm).1 (C.image B) hBV).1.exists
  have : IsProbabilityMeasure J := hPrJ.1.1
  have hPp : IsProbabilityMeasure P := by
    constructor
    have h1 := congrArg (fun μ : Measure (ExitPair C.U) => μ univ) hPc.1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h1
    rw [h1, measure_univ]
  have hWfld : W.map Prod.snd = gffLaw C.V (C.imageMean k (physMean k e C)) :=
    proper_field_marginal
      ((N25_2.continuousOn_of_harmonic hVm.2.2.2.2).locallyIntegrableOn C.V.isOpen.measurableSet)
      hVm.1.2 hPrW.1
  have hcontJ := exit_continuous hPrJ
  have hcontW := exit_continuous hPrW
  have hcont : ∀ᵐ ω ∂P, ω.1.1 ∈ N20_0.planeCont ∧ ω.2.1 ∈ N20_0.planeCont := by
    have h1 : ∀ᵐ ω ∂P, ω.1.1 ∈ N20_0.planeCont := by
      rw [← hPc.1] at hcontJ
      exact ae_of_ae_map measurable_fst.aemeasurable hcontJ
    have h2 : ∀ᵐ ω ∂P, ω.2.1 ∈ N20_0.planeCont := by
      rw [← hPc.2] at hcontW
      exact ae_of_ae_map measurable_snd.aemeasurable hcontW
    exact h1.and h2
  -- the conditioning field
  obtain ⟨Y, hYdef⟩ : ∃ Y : ExitPair C.U × ExitPair C.V → Fld (C.image O),
      Y = fun ω => restrictField (C.image O) ω.2.2 := ⟨_, rfl⟩
  have hrm : Measurable (restrictField (U := C.V) (C.image O)) :=
    N2_3R.measurable_restrictField hsubV
  have hrO : Measurable (restrictField (U := C.U) O) := N2_3R.measurable_restrictField hOC
  have hYm : Measurable Y := by
    rw [hYdef]
    exact hrm.comp (measurable_snd.comp measurable_snd)
  have hwrite : ∀ᵐ ω ∂P, Y ω = F (restrictField O ω.1.2) ∧
      inverseField C k O (Y ω) = restrictField O ω.1.2 := by
    refine hae.mono fun ω h => ?_
    rw [hYdef]
    dsimp only
    rw [h.1]
    exact ⟨hF _, hG _⟩
  have hidA : ∀ S : Set (Fld (C.image O)), ∀ T : Set PlaneRay, MeasurableSet S →
      MeasurableSet T → P {ω | Y ω ∈ S ∧ ω.1.1 ∈ T} =
        ∫⁻ ω in Y ⁻¹' S, K (inverseField C k O (Y ω)) T ∂P := by
    intro S T hS hT
    have hAm : MeasurableSet ((fun x => F (restrictField O x)) ⁻¹' S) := (hFm.comp hrO) hS
    have hsetm : MeasurableSet
        {x : ExitPair C.U | F (restrictField O x.2) ∈ S ∧ x.1 ∈ T} :=
      (((hFm.comp hrO).comp measurable_snd) hS).inter (measurable_fst hT)
    have hKm : Measurable fun x : ExitPair C.U => K (restrictField O x.2) T :=
      (K.measurable_coe hT).comp (hrO.comp measurable_snd)
    have h1 : P {ω | Y ω ∈ S ∧ ω.1.1 ∈ T} =
        J {x | F (restrictField O x.2) ∈ S ∧ x.1 ∈ T} := by
      rw [← hPc.1, Measure.map_apply measurable_fst hsetm]
      refine measure_congr (Filter.eventuallyEq_set.2 (hwrite.mono fun ω h => ?_))
      change (Y ω ∈ S ∧ ω.1.1 ∈ T) ↔ (F (restrictField O ω.1.2) ∈ S ∧ ω.1.1 ∈ T)
      rw [h.1]
    have h2 : J {x | F (restrictField O x.2) ∈ S ∧ x.1 ∈ T} =
        ∫⁻ x in Prod.snd ⁻¹' ((fun x => F (restrictField O x)) ⁻¹' S),
          K (restrictField O x.2) T ∂J :=
      hGiv1.2.2.2.2 ((fun x => F (restrictField O x)) ⁻¹' S) T hAm hT
    rw [h1, h2, ← hPc.1, setLIntegral_map (measurable_snd hAm) hKm measurable_fst]
    have hsets : Prod.fst ⁻¹' (Prod.snd ⁻¹' ((fun x => F (restrictField O x)) ⁻¹' S))
        =ᵐ[P] Y ⁻¹' S := by
      refine Filter.eventuallyEq_set.2 (hwrite.mono fun ω h => ?_)
      change F (restrictField O ω.1.2) ∈ S ↔ Y ω ∈ S
      rw [h.1]
    rw [setLIntegral_congr hsets]
    refine lintegral_congr_ae (ae_restrict_of_ae (hwrite.mono fun ω h => ?_))
    change K (restrictField O ω.1.2) T = K (inverseField C k O (Y ω)) T
    rw [h.2]
  have hidB : ∀ S : Set (Fld (C.image O)), ∀ T : Set PlaneRay, MeasurableSet S →
      MeasurableSet T → P {ω | Y ω ∈ S ∧ ω.2.1 ∈ T} =
        ∫⁻ ω in Y ⁻¹' S, D (Y ω) T ∂P := by
    intro S T hS hT
    have hAm : MeasurableSet (restrictField (U := C.V) (C.image O) ⁻¹' S) := hrm hS
    have hsetm : MeasurableSet
        {x : ExitPair C.V | restrictField (C.image O) x.2 ∈ S ∧ x.1 ∈ T} :=
      ((hrm.comp measurable_snd) hS).inter (measurable_fst hT)
    have hKm : Measurable fun x : ExitPair C.V => D (restrictField (C.image O) x.2) T :=
      (D.measurable_coe hT).comp (hrm.comp measurable_snd)
    have h1 : P {ω | Y ω ∈ S ∧ ω.2.1 ∈ T} =
        W {x | restrictField (C.image O) x.2 ∈ S ∧ x.1 ∈ T} := by
      rw [← hPc.2, Measure.map_apply measurable_snd hsetm, hYdef]
      rfl
    have h2 : W {x | restrictField (C.image O) x.2 ∈ S ∧ x.1 ∈ T} =
        ∫⁻ x in Prod.snd ⁻¹' (restrictField (U := C.V) (C.image O) ⁻¹' S),
          D (restrictField (C.image O) x.2) T ∂W :=
      hGiv2.2.2.2.2 (restrictField (U := C.V) (C.image O) ⁻¹' S) T hAm hT
    rw [h1, h2, ← hPc.2, setLIntegral_map (measurable_snd hAm) hKm measurable_snd, hYdef]
    rfl
  -- the law of the conditioning field and its transfer to the wall window
  have hlaw : P.map Y =
      (gffLaw C.V (fun _ => e.sign * lam k)).map (restrictField (C.image O)) := by
    have h1 : P.map Y = (W.map Prod.snd).map (restrictField (C.image O)) := by
      rw [Measure.map_map hrm measurable_snd, ← hPc.2,
        Measure.map_map (hrm.comp measurable_snd) measurable_snd, hYdef]
      rfl
    have h2 : EqOn (C.imageMean k (physMean k e C)) (fun _ => e.sign * lam k)
        (points C.V) := by
      intro w hw
      change e.sign * lam k + chi k * C.a (C.f (C.g w)) - chi k * C.a w = e.sign * lam k
      rw [hgf w hw]
      ring
    rw [h1, hWfld, gffLaw_eqOn h2]
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have hHne : (hWin : Window) ≠ ⊤ := by
    intro h0
    have h1 : (0 : ℂ) ∈ points hWin := by rw [h0]; trivial
    have h2 : (0 : ℂ) ∈ QuantumZipper.H := h1
    exact lt_irrefl (0 : ℝ) (by simpa [QuantumZipper.H] using h2)
  have hDW : points C.V ⊆ points WallU := by
    intro w hw
    rw [hV] at hw
    change w ∈ points (around hWin Complex.I)
    unfold around
    rw [if_neg hHne]
    have ho : IsOpen {u : ℂ | u + Complex.I ∈ trialDisk} :=
      isOpen_trialDisk.preimage (continuous_id.add continuous_const)
    exact interior_maximal (s := {u : ℂ | u + Complex.I ∈ points hWin})
      (fun u hu => hu.1) ho hw
  have hCVh : Harmonic (points C.V) (fun _ => e.sign * lam k) :=
    fun w hw => hU.2.2.2.2 w (hDW hw)
  have hne : (points C.V).Nonempty := ⟨0, hVm.2.2.1⟩
  have hac : (gffLaw WallU (fun _ => e.sign * lam k)).map (restrictField (C.image O)) ≪
      P.map Y := by
    have e1 := N25_2.proper_equiv_ref (U := WallU) (m := fun _ => e.sign * lam k)
      (W := C.V) (V := C.image O) hU.1.2 hU.2.2.2.2 hDW hO'.1 hO'.2 hne
    have e2 := N25_2.proper_equiv_ref (U := C.V) (m := fun _ => e.sign * lam k)
      (W := C.V) (V := C.image O) hVm.1.2 hCVh le_rfl hO'.1 hO'.2 hne
    rw [hlaw]
    exact e1.1.trans e2.2
  -- disintegration of the two rays over the conditioning field
  obtain ⟨Z, hZdef⟩ : ∃ Z : ExitPair C.U × ExitPair C.V → PlaneCode × PlaneCode,
      Z = fun ω => (encodePlane ω.1.1, encodePlane ω.2.1) := ⟨_, rfl⟩
  have hZm : Measurable Z := by
    rw [hZdef]
    exact (measurable_encodePlane.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_encodePlane.comp (measurable_fst.comp measurable_snd))
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  obtain ⟨M, hMdef⟩ : ∃ M : Kernel (Fld (C.image O)) (PlaneCode × PlaneCode),
      M = condDistrib Z Y P := ⟨_, rfl⟩
  have hMk : IsMarkovKernel M := by rw [hMdef]; infer_instance
  have hMm : (P.map Y) ⊗ₘ M = P.map (fun ω => (Y ω, Z ω)) := by
    rw [hMdef]
    exact compProd_map_condDistrib (μ := P) hYm.aemeasurable hZm.aemeasurable
  have : IsMarkovKernel K := hK'.1
  have : IsMarkovKernel D := hD'.1
  obtain ⟨κ1, hκ1⟩ : ∃ κ : Kernel (Fld (C.image O)) PlaneCode,
      κ = (K.comap (inverseField C k O) hGm).map encodePlane := ⟨_, rfl⟩
  obtain ⟨κ2, hκ2⟩ : ∃ κ : Kernel (Fld (C.image O)) PlaneCode,
      κ = D.map encodePlane := ⟨_, rfl⟩
  have hκ1k : IsMarkovKernel κ1 := by
    rw [hκ1]; exact Kernel.IsMarkovKernel.map _ measurable_encodePlane
  have hκ2k : IsMarkovKernel κ2 := by
    rw [hκ2]; exact Kernel.IsMarkovKernel.map _ measurable_encodePlane
  have hκ1a : ∀ y T, MeasurableSet T →
      κ1 y T = K (inverseField C k O y) (encodePlane ⁻¹' T) := by
    intro y T hT
    rw [hκ1, Kernel.map_apply' _ measurable_encodePlane _ hT, Kernel.comap_apply]
  have hκ2a : ∀ y T, MeasurableSet T → κ2 y T = D y (encodePlane ⁻¹' T) := by
    intro y T hT
    rw [hκ2, Kernel.map_apply' _ measurable_encodePlane _ hT]
  have hNfst : IsMarkovKernel (M.map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  have hNsnd : IsMarkovKernel (M.map Prod.snd) := Kernel.IsMarkovKernel.map _ measurable_snd
  have hv1 : ∀ᵐ y ∂P.map Y, κ1 y = (M.map Prod.fst) y := by
    refine kernel_version (P := P) hYm
      (V := fun ω => encodePlane ω.1.1)
      (measurable_encodePlane.comp (measurable_fst.comp measurable_fst)) κ1 (M.map Prod.fst)
      (fun S T hS hT => ?_) ?_
    · have h1 := hidA S (encodePlane ⁻¹' T) hS (measurable_encodePlane hT)
      refine h1.trans (lintegral_congr fun ω => ?_)
      rw [hκ1a _ _ hT]
    · rw [Measure.compProd_map measurable_fst, hMm,
        Measure.map_map (measurable_id.prodMap measurable_fst) (hYm.prodMk hZm), hZdef]
      rfl
  have hv2 : ∀ᵐ y ∂P.map Y, κ2 y = (M.map Prod.snd) y := by
    refine kernel_version (P := P) hYm
      (V := fun ω => encodePlane ω.2.1)
      (measurable_encodePlane.comp (measurable_fst.comp measurable_snd)) κ2 (M.map Prod.snd)
      (fun S T hS hT => ?_) ?_
    · have h1 := hidB S (encodePlane ⁻¹' T) hS (measurable_encodePlane hT)
      refine h1.trans (lintegral_congr fun ω => ?_)
      rw [hκ2a _ _ hT]
    · rw [Measure.compProd_map measurable_snd, hMm,
        Measure.map_map (measurable_id.prodMap measurable_snd) (hYm.prodMk hZm), hZdef]
      rfl
  -- the marked turns agree
  have hturn : ∀ᵐ c ∂P.map Z,
      finalTurn C B (centerL L) (decodePlane c.1) (decodePlane c.2) := by
    obtain ⟨R, hR⟩ : ∃ R : Measure ((PlaneCode × PlaneCode) × (Fld C.U × Fld C.V)),
        R = P.map (fun ω => (Z ω, (ω.1.2, ω.2.2))) := ⟨_, rfl⟩
    have hZR : Measurable fun ω : ExitPair C.U × ExitPair C.V => (Z ω, (ω.1.2, ω.2.2)) :=
      hZm.prodMk ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
    have : IsProbabilityMeasure R := by
      rw [hR]
      exact (Measure.isProbabilityMeasure_map_iff hZR.aemeasurable).2 inferInstance
    obtain ⟨dec1, hdec1⟩ : ∃ d : (PlaneCode × PlaneCode) × (Fld C.U × Fld C.V) →
        ExitPair C.U × ExitPair C.V,
        d = fun r => ((decodePlane r.1.1, r.2.1), (decodePlane r.1.2, r.2.2)) := ⟨_, rfl⟩
    have hdm : Measurable dec1 := by
      rw [hdec1]
      exact ((measurable_decodePlane.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_decodePlane.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
    obtain ⟨M0, hM0m, hM0full, hM0sub⟩ : ∃ M0 : Set (ExitPair C.U × ExitPair C.V),
        MeasurableSet M0 ∧ (∀ᵐ ω ∂P, ω ∈ M0) ∧
          ∀ ω ∈ M0, finalTurn C B (centerL L) ω.1.1 ω.2.1 := by
      have h0 : P {ω | ¬finalTurn C B (centerL L) ω.1.1 ω.2.1} = 0 :=
        ae_iff.1 (hae.mono fun ω h => h.2.2)
      obtain ⟨T, hTs, hTm, hT0⟩ := exists_measurable_superset_of_null h0
      refine ⟨Tᶜ, hTm.compl, measure_eq_zero_iff_ae_notMem.1 hT0, fun ω hω => ?_⟩
      by_contra h1
      exact hω (hTs h1)
    have hD1 : ∀ᵐ r ∂R, dec1 r ∈ M0 := by
      rw [hR]
      refine (ae_map_iff hZR.aemeasurable (hdm hM0m)).2 ?_
      filter_upwards [hM0full, hcont] with ω h1 h2
      have h3 : dec1 (Z ω, (ω.1.2, ω.2.2)) = ω := by
        rw [hdec1, hZdef]
        dsimp only
        rw [decodePlane_encode h2.1, decodePlane_encode h2.2]
      change dec1 (Z ω, (ω.1.2, ω.2.2)) ∈ M0
      rw [h3]
      exact h1
    have hR1 : ∀ᵐ r ∂R, finalTurn C B (centerL L) (decodePlane r.1.1)
        (decodePlane r.1.2) := by
      refine hD1.mono fun r h => ?_
      have h1 := hM0sub _ h
      rw [hdec1] at h1
      exact h1
    have hRf : R.map Prod.fst = P.map Z := by
      rw [hR, Measure.map_map measurable_fst hZR]
      rfl
    have : SigmaFinite (R.map Prod.fst) := by
      have : IsProbabilityMeasure (R.map Prod.fst) :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
      infer_instance
    have : Nonempty ((PlaneCode × PlaneCode) × (Fld C.U × Fld C.V)) :=
      ⟨(default, (0, 0))⟩
    rw [← hRf]
    exact ae_marginal R
      (fun c => finalTurn C B (centerL L) (decodePlane c.1) (decodePlane c.2)) hR1
  obtain ⟨Bad, hBs, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 hturn)
  have hMB : ∀ᵐ y ∂P.map Y, M y Bad = 0 := by
    have h1 : ((P.map Y) ⊗ₘ M) (univ ×ˢ Bad) = 0 := by
      rw [hMm, Measure.map_apply (hYm.prodMk hZm) (MeasurableSet.univ.prod hBm)]
      rw [Measure.map_apply hZm hBm] at hB0
      exact measure_mono_null (fun ω hω => hω.2) hB0
    rw [Measure.compProd_apply_prod MeasurableSet.univ hBm, Measure.restrict_univ] at h1
    exact (lintegral_eq_zero_iff (M.measurable_coe hBm)).1 h1
  -- the kernels live on continuous rays
  have hbad : MeasurableSet N20_0.planeContᶜ := N20_0.measurableSet_planeCont.compl
  have hKc : ∀ᵐ y ∂P.map Y, K (inverseField C k O y) N20_0.planeContᶜ = 0 := by
    have hm : Measurable fun y => K (inverseField C k O y) N20_0.planeContᶜ :=
      (K.measurable_coe hbad).comp hGm
    refine (lintegral_eq_zero_iff hm).1 ?_
    rw [lintegral_map hm hYm]
    have h1 := hidA univ _ MeasurableSet.univ hbad
    rw [preimage_univ, Measure.restrict_univ] at h1
    rw [← h1]
    refine measure_mono_null ?_ (ae_iff.1 hcont)
    exact fun ω (hω : Y ω ∈ univ ∧ ω.1.1 ∈ N20_0.planeContᶜ) h2 => hω.2 h2.1
  have hDc : ∀ᵐ y ∂P.map Y, D y N20_0.planeContᶜ = 0 := by
    have hm : Measurable fun y => D y N20_0.planeContᶜ := D.measurable_coe hbad
    refine (lintegral_eq_zero_iff hm).1 ?_
    rw [lintegral_map hm hYm]
    have h1 := hidB univ _ MeasurableSet.univ hbad
    rw [preimage_univ, Measure.restrict_univ] at h1
    rw [← h1]
    refine measure_mono_null ?_ (ae_iff.1 hcont)
    exact fun ω (hω : Y ω ∈ univ ∧ ω.2.1 ∈ N20_0.planeContᶜ) h2 => hω.2 h2.2
  -- the good conditioning fields
  have hgood' : ∀ᵐ y ∂P.map Y, κ1 y = (M.map Prod.fst) y ∧ κ2 y = (M.map Prod.snd) y ∧
      M y Bad = 0 ∧ K (inverseField C k O y) N20_0.planeContᶜ = 0 ∧
      D y N20_0.planeContᶜ = 0 := by
    filter_upwards [hv1, hv2, hMB, hKc, hDc] with y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨S0, hS0s, hS0m, hS00⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood')
  have hmv := measurable_moveNear (O := C.image O) hOI
  refine ⟨(fun H => moveField (C.image O) Complex.I 0 H) ⁻¹' S0ᶜ, hmv hS0m.compl, ?_,
    fun H hH => ?_⟩
  · have hOH : MapsTo (fun w : ℂ => w + Complex.I) (points (C.image O)) (points hWin) :=
      fun w hw => (hOI w hw).1
    have hOW : C.image O ≤ WallU := fun w hw => hDW (hsubV hw)
    have hle : nearFld trialDisk ≤ (inferInstance : MeasurableSpace (Fld hWin)) :=
      nearFld_le trialDisk
    have hmv' : Measurable fun H => moveField (C.image O) Complex.I 0 H :=
      hmv.mono hle le_rfl
    have hwall : IsProbabilityMeasure (wallLaw k e) := isProb_maximal h22 hp hU
    have hE : Exhausts WallU (exhauster WallU) := exhausts_exhauster h22 hp hU
    have hsnd : (wallLaw k e).map Prod.snd = gffLaw WallU (fun _ => e.sign * lam k) := by
      have hm0 := hasLawOn_maximal h22 hp hU 0
      have hPr0 : ExitPrescription (Seed.flow k 0 0) (fun _ => e.sign * lam k)
          (exhauster WallU 0)
          (exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k) (exhauster WallU 0) WallU) :=
        Classical.epsilon_spec
          ((h22 (Seed.flow k 0 0) WallU _ hp hU).1 _ (hE.1 0).1).1.exists
      have h1 : (exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k)
          (exhauster WallU 0) WallU).map Prod.snd = gffLaw WallU (fun _ => e.sign * lam k) :=
        proper_field_marginal
          ((N25_2.continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn WallU.isOpen.measurableSet)
          hU.1.2 hPr0.1
      rw [← h1, ← hm0.2,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm0.1]
      rfl
    have hrW : Measurable (restrictField (U := WallU) (C.image O)) :=
      N2_3R.measurable_restrictField hOW
    have hpre : MeasurableSet ((fun H => moveField (C.image O) Complex.I 0 H) ⁻¹' S0) :=
      hmv' hS0m
    rw [preimage_compl, compl_compl, ← map_wallLaw h22 hk e,
      Measure.map_apply measurable_moveI_snd hpre]
    have h2 : (moveI ∘ (Prod.snd : Ray × Fld WallU → Fld WallU)) ⁻¹' ((fun H => moveField (C.image O) Complex.I 0 H) ⁻¹' S0) =
        (Prod.snd : Ray × Fld WallU → Fld WallU) ⁻¹'
          (restrictField (U := WallU) (C.image O) ⁻¹' S0) := by
      ext x
      change moveField (C.image O) Complex.I 0 (moveI x.2) ∈ S0 ↔
        restrictField (C.image O) x.2 ∈ S0
      rw [move_moveI hOH hOW]
    rw [h2, ← Measure.map_apply measurable_snd (hrW hS0m), hsnd,
      ← Measure.map_apply hrW hS0m]
    exact hac hS00
  intro y
  change joined C B L (K (inverseField C k O y)) (D y)
  have hy : y ∉ S0 := hH
  have hg : κ1 y = (M.map Prod.fst) y ∧ κ2 y = (M.map Prod.snd) y ∧
      M y Bad = 0 ∧ K (inverseField C k O y) N20_0.planeContᶜ = 0 ∧
      D y N20_0.planeContᶜ = 0 := by
    by_contra h0
    exact hy (hS0s h0)
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have hround : ∀ ν : Measure PlaneRay, ν N20_0.planeContᶜ = 0 →
      (ν.map encodePlane).map decodePlane = ν := by
    intro ν hν
    have hν' : ∀ᵐ b ∂ν, b ∈ N20_0.planeCont := ae_iff.2 hν
    rw [Measure.map_map measurable_decodePlane measurable_encodePlane]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    exact Measure.map_congr (hν'.mono fun b hb => decodePlane_encode hb)
  have hm1 : (M y).map Prod.fst = (K (inverseField C k O y)).map encodePlane := by
    rw [← Kernel.map_apply M measurable_fst, ← g1, hκ1,
      Kernel.map_apply _ measurable_encodePlane, Kernel.comap_apply]
  have hm2 : (M y).map Prod.snd = (D y).map encodePlane := by
    rw [← Kernel.map_apply M measurable_snd, ← g2, hκ2,
      Kernel.map_apply _ measurable_encodePlane]
  have hdd : Measurable fun c : PlaneCode × PlaneCode =>
      (decodePlane c.1, decodePlane c.2) :=
    (measurable_decodePlane.comp measurable_fst).prodMk
      (measurable_decodePlane.comp measurable_snd)
  refine ⟨(M y).map (fun c => (decodePlane c.1, decodePlane c.2)), ⟨?_, ?_⟩, ?_⟩
  · have h1 : ((M y).map (fun c => (decodePlane c.1, decodePlane c.2))).map Prod.fst =
        ((M y).map Prod.fst).map decodePlane := by
      rw [Measure.map_map measurable_fst hdd,
        Measure.map_map measurable_decodePlane measurable_fst]
      rfl
    rw [h1, hm1]
    exact hround _ g4
  · have h1 : ((M y).map (fun c => (decodePlane c.1, decodePlane c.2))).map Prod.snd =
        ((M y).map Prod.snd).map decodePlane := by
      rw [Measure.map_map measurable_snd hdd,
        Measure.map_map measurable_decodePlane measurable_snd]
      rfl
    rw [h1, hm2]
    exact hround _ g5
  · obtain ⟨E, hE⟩ : ∃ E : Set PlaneCode,
        E = {b | encodePlane (decodePlane b) ≠ b} := ⟨_, rfl⟩
    have hEm : MeasurableSet E := by
      rw [hE]
      exact (measurableSet_eq_fun (measurable_encodePlane.comp measurable_decodePlane)
        measurable_id).compl
    have hE0 : ∀ ν : Measure PlaneRay, ν N20_0.planeContᶜ = 0 → ν.map encodePlane E = 0 := by
      intro ν hν
      rw [Measure.map_apply measurable_encodePlane hEm]
      refine measure_mono_null (t := N20_0.planeContᶜ) (fun b hb h1 => ?_) hν
      rw [hE] at hb
      exact hb (by rw [decodePlane_encode h1])
    have h1 : M y (Prod.fst ⁻¹' E) = 0 := by
      rw [← Measure.map_apply measurable_fst hEm, hm1]
      exact hE0 _ g4
    have h2 : M y (Prod.snd ⁻¹' E) = 0 := by
      rw [← Measure.map_apply measurable_snd hEm, hm2]
      exact hE0 _ g5
    obtain ⟨N, hN⟩ : ∃ N : Set (PlaneRay × PlaneRay), N =
        Prod.fst ⁻¹' N20_0.planeContᶜ ∪ Prod.snd ⁻¹' N20_0.planeContᶜ ∪
          (fun u => (encodePlane u.1, encodePlane u.2)) ⁻¹' Bad := ⟨_, rfl⟩
    have hNm : MeasurableSet N := by
      rw [hN]
      exact ((measurable_fst hbad).union (measurable_snd hbad)).union
        (((measurable_encodePlane.comp measurable_fst).prodMk
          (measurable_encodePlane.comp measurable_snd)) hBm)
    have hN0 : (M y).map (fun c => (decodePlane c.1, decodePlane c.2)) N = 0 := by
      rw [Measure.map_apply hdd hNm]
      refine measure_mono_null (t := Bad ∪ Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E) (fun c hc => ?_)
        (measure_union_null (measure_union_null g3 h1) h2)
      rw [hN] at hc
      rcases hc with (hc | hc) | hc
      · exact absurd (decodePlane_cont c.1) hc
      · exact absurd (decodePlane_cont c.2) hc
      by_cases hc1 : c.1 ∈ E
      · exact Or.inl (Or.inr hc1)
      by_cases hc2 : c.2 ∈ E
      · exact Or.inr hc2
      rw [hE] at hc1 hc2
      have e1 : encodePlane (decodePlane c.1) = c.1 := not_not.1 hc1
      have e2 : encodePlane (decodePlane c.2) = c.2 := not_not.1 hc2
      refine Or.inl (Or.inl ?_)
      change (encodePlane (decodePlane c.1), encodePlane (decodePlane c.2)) ∈ Bad at hc
      rwa [e1, e2] at hc
    refine (measure_eq_zero_iff_ae_notMem.1 hN0).mono fun u hu => ?_
    rw [hN, mem_union, mem_union, not_or, not_or] at hu
    have c1 : u.1 ∈ N20_0.planeCont := not_not.1 hu.1.1
    have c2 : u.2 ∈ N20_0.planeCont := not_not.1 hu.1.2
    have h3 : finalTurn C B (centerL L) (decodePlane (encodePlane u.1))
        (decodePlane (encodePlane u.2)) := by
      by_contra h4
      exact hu.2 (hBs h4)
    rwa [decodePlane_encode c1, decodePlane_encode c2] at h3

end Transfer
end Items

end IGBlueprint.Lib.N27_1.Q025
