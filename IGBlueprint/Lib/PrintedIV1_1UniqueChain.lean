import IGBlueprint.Lib.N22_1AbsoluteCenterMarginal
import IGBlueprint.Lib.N22_1AbsoluteCompletedCenterCut
import IGBlueprint.Lib.N22_1AbsoluteCompletedGap
import IGBlueprint.Lib.N22_1AbsoluteCompletedGapRead
import IGBlueprint.Lib.N22_1AbsoluteCompletedRayLaw
import IGBlueprint.Lib.N22_1AbsoluteCompletedRestartData
import IGBlueprint.Lib.N22_1AbsoluteExitFuture
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1AbsoluteForce
import IGBlueprint.Lib.N22_1AbsoluteRayUniqueness
import IGBlueprint.Lib.N22_1AbsoluteRayUniquenessActive
import IGBlueprint.Lib.N22_1AbsoluteRayUniquenessPassive
import IGBlueprint.Lib.N22_1AbsoluteSampleCode
import IGBlueprint.Lib.N22_1AbsoluteSlabCharComparison
import IGBlueprint.Lib.N22_1AbsoluteSlabExpCompletion
import IGBlueprint.Lib.N22_1AbsoluteSlabForce
import IGBlueprint.Lib.N22_1AbsoluteSlabKernel
import IGBlueprint.Lib.N22_1AbsoluteSlabMeanZero
import IGBlueprint.Lib.N22_1CanonicalMarkedClock
import IGBlueprint.Lib.N22_1CompletedCenterRestart
import IGBlueprint.Lib.N22_1CompletedCenterRestartSlab
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N22_1ProperRetainedReconstruct
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N22_1ReverseExitCertificates
import IGBlueprint.Lib.N22_1SlabMeanProcessData
import IGBlueprint.Lib.N22_1LocalUniquenessTransfer
import IGBlueprint.Lib.N22_1AbsoluteExitLaw

/-!
# Uniqueness of the compact-exit law from the prescription at clock times

The uniqueness part of the local exit theorem reads the conditional field law of a prescription only at
the exit time, at a deterministic time truncated at the exit, and at a deterministic time. The statements
below are those of the files of that proof with this weaker hypothesis. The proofs are theirs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1

/-- The exit time, a deterministic time truncated at the exit, or a deterministic time. -/
def clockStop (V : Window) (τ : PlaneRay → ℝ) : Prop :=
  τ = (fun e => e.exitTime V) ∨ (∃ s : ℝ, τ = fun e => min s (e.exitTime V)) ∨ ∃ s : ℝ, τ = fun _ => s

/-- `AbsoluteExitLaw` at clock times only. -/
def AbsoluteExitLawClock (p : Seed) (V : Window) (J : Measure (PlaneRay × PlaneField)) : Prop :=
  SigmaFinite J ∧
  (∀ᵐ x ∂J, x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
    (p.ρ = 0 → x.1.passiveTo (x.1.exitTime V))) ∧
  ∀ τ : PlaneRay → ℝ, clockStop V τ → RecordStop (J.map Prod.fst) PlaneRay.absolute τ →
    (∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V) →
    let R := markedObservation τ
    SigmaFinite (J.map R) ∧
    ∃ K : Kernel MarkedHistory PlaneField, ∃ _ : IsMarkovKernel K,
    ∃ M : MarkedHistory → PlaneField, Measurable M ∧ Given J R Prod.snd K ∧
      (∀ φ : PlaneTest, ∀ᵐ x ∂J, (K (R x)).map (fun g => g φ) = gaussianReal (M (R x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x ∂J, x.1.hasBanks p (τ x.1) ∧ Represents (M (R x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1))

/-- `ExitPrescription` at clock times only. -/
def ExitPrescriptionClock {U : Window} (p : Seed) (m : ℂ → ℝ) (V : Window) (J : Measure (ExitPair U)) :
    Prop :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V
    x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ : PlaneRay → ℝ, clockStop V τ → exitStop V J τ →
    let H := fun x : ExitPair U => (τ x.1, x.1.absolute (τ x.1))
    ∃ M : ExitPair U → Fld U,
      (∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x)) ∧
      GreenGiven J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical
open IGBlueprint IGBlueprint.Lib N20_0

theorem exit_continuous_clk {p : Seed} {U V : Window} {m : ℂ→ℝ} {J : Measure (ExitPair U)}
    (hJ : ExitPrescriptionClock p m V J) : ∀ᵐ x∂J,x.1∈planeCont := by
  filter_upwards [hJ.2.1] with x hx
  exact continuous_stopped_plane hx.1 hx.2.1

end

section
set_option maxHeartbeats 1200000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Every finite early-center restriction retains the full conditional
field law at every later truncated capacity. -/
theorem absolute_slab_kernel_clk {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLawClock p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    {a b : ℝ} (hab : a<b) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    IsProbabilityMeasure P ∧ P≪J ∧
    ∀ t : ℝ≥0,
      let τ (e : PlaneRay) := min (s+t) (e.exitTime V)
      let H := markedObservation τ
      ∃ R : PlaneRay×PlaneField→MarkedHistory,Measurable R ∧ R=ᵐ[P] H ∧
        ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
          Measurable M ∧ Given P R Prod.snd K ∧
          (∀ φ : PlaneTest,∀ᵐ x∂P,(K (R x)).map (fun g=>g φ)=gaussianReal (M (R x) φ)
            (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
          ∀ᵐ x∂P,x.1.hasBanks p (τ x.1) ∧ Represents (M (R x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
  intro C P
  have hCm : Measurable C := (measurable_centerValue p s).comp measurable_fst
  have hP : IsProbabilityMeasure P := by
    constructor
    have hmass : J (C ⁻¹' Icc a b)=ENNReal.ofReal (b-a) := by
      rw [←Measure.map_apply hCm measurableSet_Icc,hCenter,Real.volume_Icc]
    rw [show P=(ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b) from rfl,
      Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,hmass,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 hab)) ENNReal.ofReal_ne_top
  have hPac : P≪J := Measure.AbsolutelyContinuous.smul_left (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) _
  refine ⟨hP,hPac,?_⟩
  intro t τ H
  have hJc : ∀ᵐ x∂J,x.1∈planeCont := hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  -- Descend arbitrary path predicates by the continuous code of the
  -- joint law before forgetting the field.
  let E (x : PlaneRay×PlaneField) : PlaneCode×PlaneField := (encodePlane x.1,x.2)
  let D (x : PlaneCode×PlaneField) : PlaneRay×PlaneField := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D=J := by
    have hDE : D∘E=ᵐ[J] id := hJc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : SigmaFinite J := hJ.1
  haveI : SigmaFinite B := by apply SigmaFinite.of_map _ hD.aemeasurable;rw [hBD];infer_instance
  have hRay : B.map (Prod.fst∘D)=J.map Prod.fst := by rw [←Measure.map_map measurable_fst hD,hBD]
  have hGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hRay]
    exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc))
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ.2.1.mono fun x hx=>hx.1))))
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.absolute τ := exit_clock_recordStop hGeom (s+t)
  obtain ⟨_,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 τ (Or.inr (Or.inl ⟨s+t, rfl⟩)) hτ (ae_of_all _ fun _=>min_le_right _ _)
  letI := hK
  let R := hGiven.1.mk H
  have hR := hGiven.1.measurable_mk
  have hHR : H=ᵐ[J] R := hGiven.1.ae_eq_mk
  have hGiven' : Given J R Prod.snd K := RMk.given_congr hGiven hHR EventuallyEq.rfl
  let g (z : MarkedHistory) := centerValue z.2 p s
  have hg : Measurable g := (measurable_centerValue p s).comp measurable_snd
  have hCg : C=ᵐ[J] g∘R := by
    filter_upwards [hs,hHR] with x hx he
    change H x=R x at he
    change C x=g (R x)
    rw [←he]
    change centerValue x.1 p s=centerValue (x.1.absolute (τ x.1)) p s
    have ht : s≤τ x.1 := le_min (le_add_of_nonneg_right t.2) hx
    simp [centerValue_explicit,PlaneRay.absolute,PlaneRay.V,Function.comp_apply,min_eq_right ht]
  obtain ⟨_,hPG,_⟩ := given_center_slab hR measurable_snd K hGiven' hCm hCenter hg hCg hab
  refine ⟨R,hR,hPac.ae_le hHR.symm,K,hK,M,hM,hPG,?_,?_⟩
  · intro φ
    filter_upwards [hPac.ae_le (hChar φ),hPac.ae_le hHR] with x hx hr
    change H x=R x at hr
    rwa [←hr]
  · filter_upwards [hPac.ae_le hRep,hPac.ae_le hHR] with x hx hr
    change H x=R x at hr
    rwa [←hr]

end

section
set_option maxHeartbeats 1500000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- The center at any sufficiently early deterministic capacity has
Lebesgue intensity under an arbitrary full absolute exit prescription. -/
theorem absolute_center_marginal_clk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : Measurable h)
    {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    (hField : J.map Prod.snd=(P.prod volume).map (model 1 h))
    (hV : 0∈points V) {B r δ s : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hvar : 0<greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s) :
    J.map (fun x=>centerValue x.1 p s)=volume := by
  have hCont : ∀ᵐ x∂J,x.1∈planeCont := hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  -- The fixed time is a record stop even on an infinite intensity.
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.absolute (fun _=>s) := by
    refine ⟨aemeasurable_const,?_⟩
    intro t
    by_cases hst : s≤t
    · exact ⟨univ,MeasurableSet.univ,ae_of_all _ fun _=>by simp [hst]⟩
    · exact ⟨∅,@MeasurableSet.empty PlaneRay (observed (fun e : PlaneRay=>e.absolute t)),ae_of_all _ fun _=>by simp [hst]⟩
  obtain ⟨_,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 _ (Or.inr (Or.inr ⟨s, rfl⟩)) hτ hs
  letI := hK
  let H := markedObservation (fun _=>s)
  let N (x : PlaneRay×PlaneField) := centerValue x.1 p s
  let Y (x : PlaneRay×PlaneField) := x.2 (planeTest ψ)
  have hGeom : ∀ᵐ x∂J,x.1.trace s⊆closedBall 0 B ∧ IsClosed (x.1.trace s) ∧
      reciprocalDisk (x.1.trace s) s (x.1.inv s) := by
    filter_upwards [hJ.2.1,hs] with x hx hxs
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hxs
    exact ⟨(stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hxs,
      isClosed_trace _ _ hg.1 hg.2.2.1,(hg.2.2.2 _ le_rfl).2.1.1⟩
  obtain ⟨hGY,hLaw⟩ := given_absolute_center p hB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hGeom hGiven (hChar (planeTest ψ)) (hRep.mono fun _ hx=>hx.2)
  let C (z : MarkedHistory) := centerValue z.2 p s
  have hC : Measurable C := (measurable_centerValue p s).comp measurable_snd
  have hN : N=ᵐ[J] C∘H := ae_of_all _ fun x=>by
    change centerValue x.1 p s=centerValue (x.1.absolute s) p s
    simp [centerValue_explicit,PlaneRay.absolute,PlaneRay.V,Function.comp_apply]
  let L := K.map (fun T=>T (planeTest ψ))
  haveI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _)
  have hGivenN := center_given_coarsen L hGY hC hN hLaw
  have hY : J.map Y=volume := by
    change J.map ((fun g : PlaneField=>g (planeTest ψ))∘Prod.snd)=_
    rw [←Measure.map_map (measurable_distOn_apply _) measurable_snd,hField]
    exact unpinned_mass_one hh ((mass_planeTest ψ).trans hψ1)
  exact center_intensity_of_gaussian ((measurable_centerValue p s).comp measurable_fst)
    ((measurable_distOn_apply _).comp measurable_snd) (ne_of_gt (Real.toNNReal_pos.2 hvar)) hGivenN hY

end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Use the same record function on any absolute law. The original
conditional kernels and means apply to this canonical version. -/
theorem absolute_slab_canonical_kernel_clk {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLawClock p V J) {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    {a b : ℝ} (hab : a<b) :
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict
      ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)
    IsProbabilityMeasure P ∧ P≪J ∧
    ∀ t : ℝ≥0,∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,
      ∃ M : MarkedHistory→PlaneField,Measurable M ∧
        Given P (canonicalMarkedClock V s t ∘ Prod.fst) Prod.snd K ∧
        (∀ φ : PlaneTest,∀ᵐ x∂P,(K (canonicalMarkedClock V s t x.1)).map (fun g=>g φ)=
          gaussianReal (M (canonicalMarkedClock V s t x.1) φ)
            (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) φ φ).toNNReal) ∧
        ∀ᵐ x∂P,x.1.hasBanks p (min (s+t) (x.1.exitTime V)) ∧
          Represents (M (canonicalMarkedClock V s t x.1)) (x.1.outside (min (s+t) (x.1.exitTime V)))
            (x.1.mean p (min (s+t) (x.1.exitTime V))) := by
  intro P
  obtain ⟨hP,hPac,hK⟩ := absolute_slab_kernel_clk hJ hs hCenter hab
  refine ⟨hP,hPac,?_⟩
  intro t
  obtain ⟨A,hA,hObs,K,hK,M,hM,hGiven,hChar,hRep⟩ := hK t
  have hEq : A=ᵐ[P] canonicalMarkedClock V s t∘Prod.fst := by
    filter_upwards [hObs,hPac.ae_le hJ.2.1] with x hx hg
    change A x=canonicalMarkedClock V s t x.1
    rw [canonicalMarkedClock_eq V s t (continuous_stopped_plane hg.1 hg.2.1)]
    exact hx
  refine ⟨K,hK,M,hM,RMk.given_congr hGiven hEq EventuallyEq.rfl,?_,?_⟩
  · intro φ
    filter_upwards [hEq,hChar φ] with x hx hc
    change A x=canonicalMarkedClock V s t x.1 at hx
    rwa [←hx]
  · filter_upwards [hEq,hRep] with x hx hc
    change A x=canonicalMarkedClock V s t x.1 at hx
    rwa [←hx]

end

section
set_option maxHeartbeats 1800000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- On each finite early-center slab the actual stopped absolute
center is Brownian in the marked filtration, with a continuation
independent of the initial marked observation. -/
theorem absolute_slab_exp_completion_clk {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLawClock p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {a b : ℝ} (hab : a<b)
    {Ξ : Type} [mΞ : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {𝓦 : Filtration ℝ≥0 mΞ} {β : ℝ≥0→Ξ→ℝ}
    (hβ : IsFilteredPreBrownian β 𝓦 Q)
    (hβc : ∀ x,Continuous (β · x)) (hβ0 : ∀ x,β 0 x=0) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    let hPc : ∀ᵐ x∂P,x.1∈planeCont := (absolute_slab_kernel_clk hJ hs hCenter hab).2.1.ae_le
      (hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1)
    let F₀ := absoluteExitFiltration P Prod.fst hPc
    let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
      ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
    let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
    let N (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
    IsFilteredBrownianReal (prodFiltration F 𝓦)
      (complNoise (fun t x=>N t x-N 0 x) (fun t x=>min t (T x)) β) (P.prod Q) := by
  intro C P hPc F₀ F T N
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_kernel_clk hJ hs hCenter hab
  letI := hP
  have hGood : ∀ᵐ x∂P,x.1∈planeCont ∧ x.1.stoppedAt V ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx hxs
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,hxs⟩)
  obtain ⟨hℓ,hN,hNc,hNe⟩ := stopped_center_read measurable_fst V p s hGood
  choose A hA hAR K hK M hM hGiven hChar hRep using hKernel
  have hF (t : ℝ≥0) : F t=readSigma P (A t) := by
    have hEq := exit_clock_readSigma (P:=P) (R:=Prod.fst) (V:=V)
      (hGood.mono fun _ hx=>⟨hx.1,hx.2.1⟩) (s+t)
    change readSigma P (fun x : PlaneRay×PlaneField=>x.1.absolute (s+t))=_
    rw [←hEq]
    exact (N21_1Pair.disk_readSigma_congr (hAR t)).symm
  let D₀ := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s
  let Y (x : PlaneRay×PlaneField) := x.2 (planeTest ψ)
  have hCap (t : ℝ≥0) : ∀ᵐ x∂P,s+((min t (T x):ℝ≥0):ℝ)=min (s+t) (x.1.exitTime V) := by
    filter_upwards [hGood] with x hx
    change s+((min t ((planeContinuous x.1).exitTime V-s).toNNReal:ℝ≥0):ℝ)=_
    rw [planeContinuous,if_pos hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2),add_min,add_sub_cancel]
  have hGeom (t : ℝ≥0) : ∀ᵐ x∂P,
      let u := min (s+t) (x.1.exitTime V)
      x.1.trace u⊆closedBall 0 B ∧ IsClosed (x.1.trace u) ∧ reciprocalDisk (x.1.trace u) u (x.1.inv u) := by
    filter_upwards [hPac.ae_le hJ.2.1] with x hx
    dsimp
    let u := min (s+t) (x.1.exitTime V)
    have hu : u≤x.1.exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hu
    exact ⟨(stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hu,
      isClosed_trace _ _ hg.1 hg.2.2.1,(hg.2.2.2 _ le_rfl).2.1.1⟩
  have hVar (t : ℝ≥0) : ∀ᵐ x∂P,0≤D₀-((min t (T x):ℝ≥0):ℝ) := by
    filter_upwards [hGeom t,hCap t,hPac.ae_le hJ.2.1] with x hx hcap hg
    let u := min (s+t) (x.1.exitTime V)
    have hgu := N30_1PastGeometry.geometricTo_mono hg.2.1.1 (min_le_right (s+t) (x.1.exitTime V))
    let W : Window := ⟨x.1.outside u,hx.2.1.isOpen_compl⟩
    have hZ : ZBAdmissible W := trace_zbAdmissible_to hgu
    have hpos : 0≤greenCov (x.1.outside u) (planeTest ψ) (planeTest ψ) := by
      change 0≤greenCov (points W) (planeTest ψ) (planeTest ψ)
      rw [plane_ambient_cov_eq_inner hZ]
      exact real_inner_self_nonneg
    rw [center_variance hB hr hrB hδ hδr hx.1 hx.2.1 hx.2.2 ψ hψ0 hψ1 hsupp hrad] at hpos
    dsimp [D₀]
    linarith
  have hScalar (t : ℝ≥0) : ∃ L : Kernel MarkedHistory ℝ,∃ _ : IsMarkovKernel L,Given P (A t) Y L ∧
      ∀ᵐ x∂P,L (A t x)=gaussianReal (N t x) (D₀-((min t (T x):ℝ≥0):ℝ)).toNNReal := by
    letI := hK t
    obtain ⟨hL,hLaw⟩ := given_absolute_center p hB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      (hGeom t) (hGiven t) (hChar t (planeTest ψ)) ((hRep t).mono fun _ hx=>hx.2)
    let L := (K t).map (fun g=>g (planeTest ψ))
    refine ⟨L,Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _),hL,?_⟩
    filter_upwards [hLaw,hNe,hCap t] with x hx hn hc
    rw [hx,←hn t]
    congr 1
    apply congrArg Real.toNNReal
    dsimp [D₀]
    linarith
  have hCbound : ∀ᵐ x∂P,|N 0 x| ≤ max (|a|) (|b|) := by
    have hSlab : ∀ᵐ x∂P,C x∈Icc a b :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (((measurable_centerValue p s).comp measurable_fst) measurableSet_Icc))
    filter_upwards [hSlab,hGood] with x hx hg
    change |centerValue (planeContinuous x.1) p (s+min (0:ℝ≥0) (T x))|≤_
    rw [planeContinuous,if_pos hg.1,min_eq_left (by positivity : (0:ℝ≥0)≤T x),NNReal.coe_zero,add_zero]
    exact abs_le.2 ⟨by linarith [neg_abs_le a,le_max_left |a| |b|,hx.1],by linarith [le_abs_self b,le_max_right |a| |b|,hx.2]⟩
  have hi (a₀ : ℝ) : Integrable (fun x=>Real.exp (a₀*Y x)) P := by
    obtain ⟨K₀,hK₀,hG₀,hGauss⟩ := hScalar 0
    letI := hK₀
    exact exp_integrable_of_bounded_gaussian_given (hA 0) K₀ hG₀
      (le_trans (abs_nonneg a) (le_max_left _ _)) hvar
      (v:=fun _=>D₀.toNNReal)
      (by filter_upwards [hGauss] with x hx; simpa only [min_eq_left (by positivity : (0:ℝ≥0)≤T x),NNReal.coe_zero,sub_zero] using hx)
      (hCbound.mono fun x hx=>⟨hx,by change (D₀.toNNReal:ℝ)≤D₀; rw [Real.coe_toNNReal _ hvar]⟩) a₀
  have hExp := center_exp_martingale F A hA hF
    ((measurable_distOn_apply _).comp measurable_snd) hi N hN
    (fun t x=>min t (T x)) hℓ D₀ hVar hScalar
  have hNa : StronglyAdapted F N := hN
  have hM := fun a₀=>center_exp_normalize hNa hℓ hCbound a₀ (hExp a₀)
  exact stopped_center_exp_completion (fun x=>(hNc x).sub continuous_const)
    (fun x=>sub_self _) (fun t x=>by
      change centerValue _ _ (s+min (min t (T x)) (T x))-N 0 x=
        centerValue _ _ (s+min t (T x))-N 0 x
      rw [min_assoc,min_self]) hℓ hM hβ hβc hβ0

end

section
set_option maxHeartbeats 1200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar LQGMetric
attribute [local irreducible] completedAbsoluteCenter

/-- The normalized actual center-slab law has the independent completed
Brownian future jointly with its two initial angular coordinates. -/
theorem completed_center_restart_slab_clk {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLawClock p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) {l b : ℝ} (hlb : l<b) :
    let P₀ := (ENNReal.ofReal (b-l))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc l b)
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      (centerValue z.1.1 p s,z.1.1.X s)
    let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
    let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
      ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
        (continuous_const.add NNReal.continuous_coe)).sub continuous_const
    let H := toCPath F hFc
    (P₀.prod ν).map (fun z=>(A z,H z))=((P₀.prod ν).map A).prod W := by
  intro P₀ C A F hFc H
  obtain ⟨hP₀,hPac,_⟩ := absolute_slab_kernel_clk hJ hs hCenter hlb
  letI := hP₀
  have hGood : ∀ᵐ x∂P₀,x.1∈planeCont ∧ x.1.stoppedAt V ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx ht
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,ht⟩)
  let F₀ := absoluteExitFiltration P₀ Prod.fst (hGood.mono fun _ hx=>hx.1)
  let G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
    ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
  let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
  let N (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
  let β := entranceFuture bilateralNoise s
  have hβm (t : ℝ≥0) : Measurable (β t) := (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
  have hβc (w : CPath×CPath) : Continuous (β · w) :=
    ((continuous_bilateralNoise w).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hβ0 (w : CPath×CPath) : β 0 w=0 := by simp [β,entranceFuture]
  let 𝓦 := Filtration.natural β (fun t=>(hβm t).stronglyMeasurable)
  have hβ := InteractingSLE.ZhanGT4.A1RefCD.isFilteredBrownianReal_natural
    (isBrownianReal_entranceFuture hν s) hβm
  let B₀ := complNoise (fun t x=>N t x-N 0 x) (fun t x=>min t (T x)) β
  have hBrown : IsFilteredBrownianReal (prodFiltration G 𝓦) B₀ (P₀.prod ν) :=
    absolute_slab_exp_completion_clk hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      hvar hlb (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hβ) hβc hβ0
  obtain ⟨hℓ,hN,hNc,hNe⟩ := stopped_center_read measurable_fst V p s hGood
  have hBc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (B₀ · z) :=
    (((hNc z.1).sub continuous_const).add (hβc z.2)).sub
      ((hβc z.2).comp (continuous_id.min continuous_const))
  obtain ⟨_,hX,_,_,hXeq⟩ := stopped_angles_read measurable_fst s (hGood.mono fun _ hx=>hx.1)
  let A₀ (z : (PlaneRay×PlaneField)×(CPath×CPath)) := (N 0 z.1,(planeContinuous z.1.1).X s)
  have hA₀m : Measurable[prodFiltration G 𝓦 0] A₀ := by
    have hm : Measurable[G 0] (fun x : PlaneRay×PlaneField=>(planeContinuous x.1).X s) := by
      simpa only [NNReal.coe_zero,add_zero] using (hX 0).measurable
    exact (((hN 0).measurable.prodMk hm).comp (measurable_fst : @Measurable
      ((PlaneRay×PlaneField)×(CPath×CPath)) (PlaneRay×PlaneField)
      (prodFiltration G 𝓦 0) (G 0) Prod.fst))
  have hJoint := filtered_wiener_joint hBrown hBc hA₀m hW hW0
  have hAeq : A₀=ᵐ[P₀.prod ν] A := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood,Measure.quasiMeasurePreserving_fst.ae hNe] with z hg hn
    change (N 0 z.1,(planeContinuous z.1.1).X s)=(centerValue z.1.1 p s,z.1.1.X s)
    simp [N,planeContinuous,hg.1]
  have hHeq : toCPath B₀ hBc=ᵐ[P₀.prod ν] H := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz
    apply Subtype.ext
    funext t
    have h := completedAbsoluteCenter_increment p V hz.1 hz.2.2 z.2 t
    change B₀ t z=C (s+t) z-C s z
    rw [h]
    simp [B₀,complNoise,N,T,planeContinuous,hz.1,β,min_eq_left (by positivity : (0:ℝ≥0)≤(z.1.1.exitTime V-s).toNNReal)]
  rw [←Measure.map_congr (hAeq.prodMk hHeq),←Measure.map_congr hAeq]
  exact hJoint

end

section
set_option maxHeartbeats 1200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar LQGMetric
attribute [local irreducible] completedAbsoluteCenter

/-- The common completed center has an independent full Brownian
innovation at every uniformly early deterministic cut, jointly with
the center and initial sided gap at that cut. -/
theorem completed_center_restart_clk {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLawClock p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      (centerValue z.1.1 p s,z.1.1.X s)
    let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
    let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
      ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
        (continuous_const.add NNReal.continuous_coe)).sub continuous_const
    let H := toCPath F hFc
    Measurable H ∧ P.map (fun z=>(A z,H z))=(P.map A).prod W := by
  intro P C A F hFc H
  letI := hJ.1
  have hAm : Measurable A := ((measurable_centerValue p s).comp measurable_fst.fst).prodMk
    (((measurable_pi_apply s).comp measurable_planeX).comp measurable_fst.fst)
  have hCm (t : ℝ) : Measurable (C t) :=
    (measurable_completedAbsoluteCenter p V t).comp (measurable_fst.fst.prodMk measurable_snd)
  have hHm : Measurable H := measurable_toCPath (fun u=>(hCm _).sub (hCm _)) hFc
  refine ⟨hHm,?_⟩
  have hCM : Measurable (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) :=
    (measurable_centerValue p s).comp measurable_fst
  have hvol : P.map (Prod.fst∘A)=volume := by
    change (J.prod ν).map ((fun x : PlaneRay×PlaneField=>centerValue x.1 p s)∘Prod.fst)=_
    rw [←Measure.map_map hCM measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,hCenter]
  apply joint_product_of_normalized_slabs hAm hHm measurable_fst hvol W
  intro n
  let l := -(n+1:ℝ)
  let b : ℝ := n+1
  have hlb : l<b := by dsimp [l,b]; linarith [show (0:ℝ)≤(n:ℝ) by positivity]
  let S := (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) ⁻¹' Icc l b
  let P₀ := (ENNReal.ofReal (b-l))⁻¹ • J.restrict S
  obtain ⟨hP₀,hPac,_⟩ := absolute_slab_kernel_clk hJ hs hCenter hlb
  letI := hP₀
  have hmass : J S=ENNReal.ofReal (b-l) := by
    rw [←Measure.map_apply hCM measurableSet_Icc,hCenter,Real.volume_Icc]
  have hR : MeasurableSet S := ((measurable_centerValue p s).comp measurable_fst) measurableSet_Icc
  have he : (P ((Prod.fst∘A) ⁻¹' Icc l b))⁻¹ • P.restrict ((Prod.fst∘A) ⁻¹' Icc l b)=P₀.prod ν := by
    change ((J.prod ν) (Prod.fst ⁻¹' S))⁻¹ • (J.prod ν).restrict (Prod.fst ⁻¹' S)=
      (((ENNReal.ofReal (b-l))⁻¹ • J.restrict S).prod ν)
    have hSprod : Prod.fst ⁻¹' S=S×ˢ(univ : Set (CPath×CPath)) := by
      ext z
      simp
    rw [←Measure.map_apply measurable_fst hR,Measure.map_fst_prod,measure_univ,one_smul,hmass,
      hSprod,←Measure.restrict_prod_eq_prod_univ,Measure.prod_smul_left]
  change (((P ((Prod.fst∘A) ⁻¹' Icc l b))⁻¹ • P.restrict ((Prod.fst∘A) ⁻¹' Icc l b)).map
    (fun z=>(A z,H z)))=(((P ((Prod.fst∘A) ⁻¹' Icc l b))⁻¹ • P.restrict ((Prod.fst∘A) ⁻¹' Icc l b)).map A).prod W
  rw [he]
  exact completed_center_restart_slab_clk hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hvar hν hW hW0 hlb

end

section
set_option maxHeartbeats 2500000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Every center slab satisfies the actual force equation and reciprocal
integrability through its compact exit, by localization of the
conditional Gaussian first-mode martingales. -/
theorem absolute_slab_force_clk {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hδ : 0≤δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0) {l r : ℝ} (hlr : l<r) :
    let P := (ENNReal.ofReal (r-l))⁻¹ • J.restrict
      ((fun x=>centerValue x.1 p s) ⁻¹' Icc l r)
    ∀ᵐ x∂P,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→
        x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t := by
  intro P
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_kernel_clk hJ hs hCenter hlr
  letI := hP
  have hGood : ∀ᵐ x∂P,x.1∈planeCont ∧ x.1.stoppedAt V ∧
      x.1.admissibleTo (x.1.exitTime V) ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx ht
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,hx.2.1,ht⟩)
  choose A hA hObs K hK M hM hGiven hEval hRep using hKernel
  obtain ⟨g₀,hg₀,hgEq⟩ := absolute_initial_record_read
    (hGood.mono fun x hx=>⟨hx.1,hx.2.2.2⟩) A hObs
  let φ (i : Fin 3) := planeTest (![a,f,g] i)
  letI := hK 0
  obtain ⟨E,hE,hUnion,hBound⟩ := initial_mode_localization (P:=P) (K:=K 0) (hA 0) (hM 0) φ
  let S (n : ℕ) := A 0 ⁻¹' E n
  have hSm (n : ℕ) : MeasurableSet (S n) := hA 0 (hE n)
  have hSU : ⋃ n,S n=univ := by
    change (⋃ n,A 0 ⁻¹' E n)=univ
    rw [←preimage_iUnion,hUnion,preimage_univ]
  have hCov (i j : Fin 3) : ∀ᵐ x∂P,kernelEvalCov (K 0) (M 0) (φ i) (φ j) (A 0 x)=
      greenCov (x.1.outside s) (φ i) (φ j) := by
    filter_upwards [hGood,hEval 0 (φ i),hEval 0 (φ j),hEval 0 (φ i+φ j)] with x hx ha hb hc
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hx.2.2.2
    let W : Window := ⟨x.1.outside s,(isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl⟩
    have hW : ZBAdmissible W := trace_zbAdmissible_to hg
    have hWne : (points W).Nonempty := by
      refine ⟨((B+1:ℝ):ℂ),?_⟩
      intro hz
      have hh := (stopped_capacity_upper hV hx.2.1 hx.2.2.1 hB hVB).2 _ hx.2.2.2 hz
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<B+1)] at hh
      linarith
    have hPos (ζ : PlaneTest) : 0≤greenCov (points W) ζ ζ := by
      rw [plane_ambient_cov_eq_inner hW]
      exact real_inner_self_nonneg
    simp only [NNReal.coe_zero,add_zero,min_eq_left hx.2.2.2] at ha hb hc
    unfold kernelEvalCov
    rw [kernelEvalVar_eq _ _ _ (hPos _) hc,kernelEvalVar_eq _ _ _ (hPos _) ha,kernelEvalVar_eq _ _ _ (hPos _) hb]
    have h := plane_cov_linear_combination hW hWne (φ i) (φ j) 1 1
    simp only [one_smul,one_pow,one_mul,mul_one] at h
    change _/2=greenCov (points W) (φ i) (φ j)
    rw [h]
    ring
  have hCovAll := ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hCov i j
  apply ae_of_normalized_exhaustion hSm hSU
  intro n hn
  let Q := (P (S n))⁻¹ • P.restrict (S n)
  have hQ (t : ℝ≥0) : IsProbabilityMeasure Q ∧ Q≪P ∧ Given Q (A t) Prod.snd (K t) := by
    letI := hK t
    exact given_normalized_initial_record (hA 0) (hA t) measurable_snd (K t) (hGiven t)
      hg₀ (hgEq t) (hE n) hn
  letI := (hQ 0).1
  have hQac := (hQ 0).2.1
  have hBnd : ∀ᵐ x∂Q,∀ i j : Fin 3,
      |M 0 (A 0 x) (φ i)|≤(n:ℝ) ∧
      |greenCov (x.1.outside s) (φ i) (φ j)|≤(n:ℝ) := by
    filter_upwards [Measure.smul_absolutelyContinuous.ae_le (hBound n),hQac.ae_le hCovAll] with x hb hc
    intro i j
    rw [←hc i j]
    exact hb i j
  obtain ⟨E₀,hE₀,hEa,hEg,N,hNc,hNread,hMart,hBracket⟩ :=
    absolute_mode_processes (P:=Q) measurable_fst measurable_snd p hV s (hQac.ae_le hGood)
      hB hVB hδ hδB a f g ha has har hfr hgi A hA
      (fun t=>hQac.ae_le (hObs t)) K hK M hM (fun t=>(hQ t).2.2)
      (fun t ζ=>hQac.ae_le (hEval t ζ)) (fun t=>hQac.ae_le ((hRep t).mono fun _ h=>h.2))
      (Nat.cast_nonneg n) hBnd
  have hForce := modes_force_localization (P:=Q) measurable_fst hp hu hV s hB hVB hC
    (hQac.ae_le hGood) E₀ hE₀ hEa hEg N hNc hNread hMart hBracket
  filter_upwards [hForce,hQac.ae_le hGood] with x hx hg
  simpa only [planeContinuous,if_pos hg.1] using hx

end

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The force equation on normalized center slabs is an almost-sure
equation of the full sigma-finite absolute intensity. -/
theorem absolute_force_clk {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hδ : 0≤δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0) :
    ∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→
        x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t := by
  let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
  let E (n : ℕ) := C ⁻¹' Icc (-(n+1:ℝ)) (n+1)
  have hCmeas : Measurable C := (measurable_centerValue p s).comp measurable_fst
  have hE (n : ℕ) : MeasurableSet (E n) := hCmeas measurableSet_Icc
  have hU : ⋃ n,E n=univ := by
    ext x
    simp only [mem_iUnion,mem_preimage,mem_Icc,mem_univ,iff_true,E]
    obtain ⟨n,hn⟩ := exists_nat_gt |C x|
    exact ⟨n,by linarith [neg_abs_le (C x)],by linarith [le_abs_self (C x)]⟩
  rw [←Measure.restrict_univ (μ:=J),←hU,ae_restrict_iUnion_iff]
  intro n
  let c := ENNReal.ofReal ((n+1:ℝ)-(-(n+1:ℝ)))
  have hn : (0:ℝ)≤(n:ℝ) := by positivity
  have hc0 : c≠0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hct : c≠∞ := ENNReal.ofReal_ne_top
  have h := absolute_slab_force_clk hp hu hJ hs hCenter hV hB hVB hδ hδB a f g ha has har hfr hgi hC
    (show -(n+1:ℝ)<n+1 by linarith)
  have hEq : J.restrict (E n)=c • (c⁻¹ • J.restrict (E n)) := by
    rw [smul_smul,ENNReal.mul_inv_cancel hc0 hct,one_smul]
  rw [hEq]
  exact Measure.smul_absolutelyContinuous.ae_le h

end

section
set_option maxHeartbeats 1200000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS
attribute [local irreducible] gapPath

/-- The independent future of the bilateral sample at the actual exit
has the canonical gap certificate for the actual exit angle. -/
theorem absolute_exit_future_clk {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν) :
    ∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
      (∀ z u,canonBM0 u (H z)=entranceFuture bilateralNoise ((planeContinuous z.1.1).exitTime V) u z.2) ∧
      ∀ᵐ z∂J.prod ν,((planeContinuous z.1.1).X ((planeContinuous z.1.1).exitTime V),H z)
        ∈canonicalGapEvent p.q p.ρ p.μ := by
  letI := hJ.1
  let R (x : PlaneRay×PlaneField) := planeContinuous x.1
  have hR : Measurable R := measurable_planeContinuous.comp measurable_fst
  let T (x : PlaneRay×PlaneField) := (R x).exitTime V
  have hT : Measurable T := (measurable_exitTime_version V).comp measurable_fst
  let Z (x : PlaneRay×PlaneField) := (R x).X (T x)
  have hZ : Measurable Z := (measurable_planeEval hR (fun _=>planeContinuous_cont _) hT).2.1
  obtain ⟨W,hW,H,hH,hWB,hHread,hPair⟩ := random_future_cpath (P:=J) (Q:=ν)
    measurable_bilateralNoise continuous_bilateralNoise hν hT
  letI := hW
  have hProd : (J.prod ν).map (fun z=>(Z z.1,H z))=(J.map Z).prod W := by
    have hm : Measurable (Prod.map Z id : (PlaneRay×PlaneField)×CPath→ℝ×CPath) :=
      (hZ.comp measurable_fst).prodMk measurable_snd
    have h := congrArg (fun m : Measure ((PlaneRay×PlaneField)×CPath)=>m.map (Prod.map Z id)) hPair
    rw [Measure.map_map hm (measurable_fst.prodMk hH),←Measure.map_prod_map _ _ hZ measurable_id,Measure.map_id] at h
    exact h
  have hZrange : ∀ᵐ x∂J,Z x∈Icc 0 (2*π) := by
    filter_upwards [hJ.2.1] with x hx
    simp only [Z,T,R,planeContinuous,if_pos (continuous_stopped_plane hx.1 hx.2.1)]
    simpa [fullTurn] using (hx.2.1.1.2.2.2 _ le_rfl).1
  refine ⟨H,hH,hHread,?_⟩
  have hS := measurableSet_canonicalGapEvent (μ:=p.μ) hp.1 hp.2
  apply (ae_map_iff ((hZ.comp measurable_fst).prodMk hH).aemeasurable hS).1
  change ∀ᵐ z∂(J.prod ν).map (fun z=>(Z z.1,H z)),z∈canonicalGapEvent p.q p.ρ p.μ
  rw [hProd,Measure.ae_prod_mem_iff_ae_ae_mem hS]
  filter_upwards [(ae_map_iff hZ.aemeasurable measurableSet_Icc).2 hZrange] with x hx
  filter_upwards [ae_fin_eq (q:=p.q) (μ:=p.μ) hWB measurable_canonBM0 continuous_canonBM0 hp.2 hx] with w hw
  have hh := goodGap_gapPath continuous_canonBM0 hp.2 hw.1 hw.2
  exact ⟨hw.1,fun r=>hh.2.2.2 (r:ℝ).toNNReal⟩

end

section
set_option maxHeartbeats 600000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS
attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter gapPath

/-- All canonical completions retain the actual pre-exit angles. -/
theorem absolute_completed_gap_prefix_clk {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath) :
    ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      canonicalExtendedGap p V z.1.1 (H z) t=z.1.1.X t ∧
      extendedDriver p (completedAbsoluteCenter p V z.1.1 z.2) (canonicalExtendedGap p V z.1.1 (H z)) t=z.1.1.U t := by
  letI := hJ.1
  have hPGood : ∀ᵐ z∂J.prod ν,z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) :=
    Measure.quasiMeasurePreserving_fst.ae hJ.2.1
  filter_upwards [hPGood] with z hz t ht
  exact canonical_extended_gap_prefix hp (continuous_stopped_plane hz.1 hz.2.1) z.2 (H z) ht

end

section
set_option maxHeartbeats 600000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS
attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter gapPath

/-- The actual exit-future certificate and pre-exit integral
identify the entire continued gap at any earlier admissible cut. -/
theorem absolute_completed_gap_good_clk {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath)
    (hNoise : ∀ z u,canonBM0 u (H z)=entranceFuture bilateralNoise ((planeContinuous z.1.1).exitTime V) u z.2)
    (hEvent : ∀ᵐ z∂J.prod ν,((planeContinuous z.1.1).X ((planeContinuous z.1.1).exitTime V),H z)
      ∈canonicalGapEvent p.q p.ρ p.μ)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hForce : ∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t) :
    ∀ᵐ z∂J.prod ν,GoodGap p.q p.ρ p.μ (canonicalExtendedGap p V z.1.1 (H z) s)
      (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
      (fun u=>canonicalExtendedGap p V z.1.1 (H z) (s+u)) := by
  letI := hJ.1
  have hPGood : ∀ᵐ z∂J.prod ν,z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) :=
    Measure.quasiMeasurePreserving_fst.ae hJ.2.1
  have hPS : ∀ᵐ z∂J.prod ν,s≤z.1.1.exitTime V := Measure.quasiMeasurePreserving_fst.ae hs
  have hPF : ∀ᵐ z∂J.prod ν,noCollisionTime (fun t=>z.1.1.X (s+t)) (z.1.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(z.1.1.exitTime V-s).toNNReal→z.1.1.V (s+t)-z.1.1.V s=
        cotInt (fun u=>z.1.1.X (s+u)) t := Measure.quasiMeasurePreserving_fst.ae hForce
  filter_upwards [hPGood,hPS,hPF,hEvent] with z hz hs hf he
  have hc := continuous_stopped_plane hz.1 hz.2.1
  have hEvent' : (z.1.1.X (z.1.1.exitTime V),H z)∈canonicalGapEvent p.q p.ρ p.μ := by
    simpa only [planeContinuous,if_pos hc] using he
  have hNoise' (u : ℝ≥0) : canonBM0 u (H z)=entranceFuture bilateralNoise (z.1.1.exitTime V) u z.2 := by
    simpa only [planeContinuous,if_pos hc] using hNoise z u
  have hRange (t : ℝ) (ht : t≤z.1.1.exitTime V) : z.1.1.X t∈Icc 0 (2*π) := by
    simpa [fullTurn] using (hz.2.1.1.2.2.2 t ht).1
  have hN (t : ℝ≥0) (ht : t≤(z.1.1.exitTime V-s).toNNReal) :
      noCollisionTime (fun u=>z.1.1.X (s+u)) t := noCollisionTime_mono hf.1 ht
  exact canonical_extended_gap_equation hp hc z.2 (H z) hs hRange hN hf.2 hEvent' hNoise'

end

section
set_option maxHeartbeats 900000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS
attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter

/-- Continue the actual stopped gap using the same bilateral sample
as the completed center, preserving every genuine early-cut equation. -/
theorem exists_absolute_completed_gap_clk {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ t,Measurable (X t)) ∧ (∀ z,Continuous (fun t=>X t z)) ∧
      (∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→X t z=z.1.1.X t ∧
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t) ∧
      ∀ s : ℝ,(∀ᵐ x∂J,s≤x.1.exitTime V)→
        (∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
          ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=
            cotInt (fun u=>x.1.X (s+u)) t)→
        ∀ᵐ z∂P,GoodGap p.q p.ρ p.μ (X s z)
          (fun u=>C (s+u) z-C s z) (fun u=>X (s+u) z) := by
  intro P C
  letI := hJ.1
  obtain ⟨H,hH,hNoise,hEvent⟩ := absolute_exit_future_clk hp hJ hν
  let X (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := canonicalExtendedGap p V z.1.1 (H z) t
  have hXm (t : ℝ) : Measurable (X t) :=
    (measurable_canonicalExtendedGap p hp V t).comp (measurable_fst.fst.prodMk hH)
  have hXc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>X t z) :=
    continuous_canonicalExtendedGap p hp V z.1.1 (H z)
  refine ⟨X,hXm,hXc,absolute_completed_gap_prefix_clk hp hJ H,?_⟩
  intro s hs hForce
  exact absolute_completed_gap_good_clk hp hJ H hNoise hEvent hs hForce

end

section
set_option maxHeartbeats 2500000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS
open InteractingSLE InteractingSLE.WholeField LQGMetric

/-- Use the common bilateral continuation to obtain the actual
Brownian restart of each center-gap pair at every early cut. -/
theorem absolute_completed_restart_data_clk {p : Seed} (hp : p.good)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hForce : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    (∀ s : ℝ,s ≤ base→P.map (C s)=volume) ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ t,Measurable (X t)) ∧ (∀ z,Continuous (fun t=>X t z)) ∧
      (∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→X t z=z.1.1.X t ∧
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t) ∧
      ∀ s : ℝ,s ≤ base→∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
        P.map (fun z=>((C s z,X s z),H z))=(P.map (fun z=>(C s z,X s z))).prod W ∧
        ∀ᵐ z∂P,(∀ u : ℝ≥0,C (s+u) z=C s z+canonBM0 u (H z)) ∧
          GoodGap p.q p.ρ p.μ (X s z) (fun u=>canonBM0 u (H z)) (fun u=>X (s+u) z) := by
  intro P C
  letI := hJ.1
  have hCont : ∀ᵐ x∂J,x.1∈planeCont :=
    hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  have hInit (s : ℝ) (h : s≤base) : C s=ᵐ[P] fun z=>centerValue z.1.1 p s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCont,
      Measure.quasiMeasurePreserving_fst.ae (hs s h)] with z hz hsz
    simp [C,completedAbsoluteCenter,extendedCenter,planeContinuous,hz,min_eq_left hsz]
  refine ⟨?_,?_⟩
  · intro s h
    rw [Measure.map_congr (hInit s h)]
    change (J.prod ν).map ((fun x : PlaneRay×PlaneField=>centerValue x.1 p s)∘Prod.fst)=_
    have hCM : Measurable (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) :=
      (measurable_centerValue p s).comp measurable_fst
    rw [←Measure.map_map hCM measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,hCenter s h]
  obtain ⟨X,hX,hXc,hPre,hGap⟩ := exists_absolute_completed_gap_clk hp hJ hν
  refine ⟨X,hX,hXc,hPre,?_⟩
  intro s h
  have hvar' : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s := by linarith
  let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
  let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
    ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  let H := toCPath F hFc
  obtain ⟨hHm,hLaw⟩ := completed_center_restart_clk hJ (hs s h) (hCenter s h)
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar' hν hW hW0
  have hPair : (fun z=> (C s z,X s z))=ᵐ[P] fun z=>(centerValue z.1.1 p s,z.1.1.X s) := by
    filter_upwards [hInit s h,hPre,Measure.quasiMeasurePreserving_fst.ae (hs s h)] with z hz hp hs
    exact Prod.ext hz (hp s hs).1
  have hJoint : (fun z=>((C s z,X s z),H z))=ᵐ[P]
      fun z=>((centerValue z.1.1 p s,z.1.1.X s),H z) := hPair.prodMk EventuallyEq.rfl
  refine ⟨H,hHm,?_,?_⟩
  · rw [Measure.map_congr hJoint,Measure.map_congr hPair]
    exact hLaw
  · filter_upwards [hGap s (hs s h) (hForce s h)] with z hz
    have hRead (u : ℝ≥0) : canonBM0 u (H z)=C (s+u) z-C s z := by
      change F u z-F 0 z=C (s+u) z-C s z
      simp [F]
    refine ⟨fun u=>by rw [hRead];ring,?_⟩
    have he : (fun u=>canonBM0 u (H z))=fun u : ℝ≥0=>C (s+u) z-C s z := funext hRead
    rw [he]
    exact hz

end

section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Encode the actual ray while retaining the entire sampled plane
field. Decoding is an exact sigma-finite realization of the original
joint law in a standard Borel space. -/
theorem absolute_sample_code_clk {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLawClock p V J) {s : ℝ}
    (hvol : J.map (fun x=>centerValue x.1 p s)=volume) :
    let Q := J.map (fun x=>(encodePlane x.1,x.2))
    SigmaFinite Q ∧ Q.map (fun x=>(decodePlane x.1,x.2))=J := by
  intro Q
  let D (x : PlaneCode×PlaneField) := (decodePlane x.1,x.2)
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hE : Measurable (fun x : PlaneRay×PlaneField=>(encodePlane x.1,x.2)) :=
    (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hDecode : Q.map D=J := by
    rw [show Q=J.map (fun x=>(encodePlane x.1,x.2)) from rfl,Measure.map_map hD hE]
    conv_rhs => rw [←Measure.map_id (μ:=J)]
    apply Measure.map_congr
    filter_upwards [hJ.2.1] with x hx
    exact Prod.ext (decodePlane_encode (continuous_stopped_plane hx.1 hx.2.1)) rfl
  have hRead : Q.map (((fun e=>centerValue e p s)∘Prod.fst)∘D)=volume := by
    rw [←Measure.map_map ((measurable_centerValue p s).comp measurable_fst) hD,hDecode]
    exact hvol
  refine ⟨?_,hDecode⟩
  apply SigmaFinite.of_map _ (((measurable_centerValue p s).comp measurable_fst).comp hD).aemeasurable
  rw [hRead]
  infer_instance

end

section
set_option maxHeartbeats 1400000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 QuantumZipper.RS
open InteractingSLE.Sec2.Assembly (PCode)

/-- Use the standard Borel continuous-ray code to couple the common
completed center and gap law and identify the actual ray marginal. -/
theorem absolute_completed_ray_law_clk {p : Seed} {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J) (hJ' : AbsoluteExitLawClock p V J')
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    {s : ℝ} (hvol : J'.map (fun x=>centerValue x.1 p s)=volume)
    {C X D Y : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hC : ∀ t,Measurable (C t)) (hX : ∀ t,Measurable (X t))
    (hD : ∀ t,Measurable (D t)) (hY : ∀ t,Measurable (Y t))
    (hCc : ∀ z,Continuous (fun t=>C t z)) (hXc : ∀ z,Continuous (fun t=>X t z))
    (hDc : ∀ z,Continuous (fun t=>D t z)) (hYc : ∀ z,Continuous (fun t=>Y t z))
    (hRpre : ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t ∧ (p.ρ≠0→X t z=z.1.1.X t))
    (hSpre : ∀ᵐ z∂J'.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>D u z) (fun u=>Y u z) t=z.1.1.U t ∧ (p.ρ≠0→Y t z=z.1.1.X t))
    (hLaw : (J.prod ν).map (fun x t=>(C t x,X t x))=(J'.prod ν).map (fun x t=>(D t x,Y t x)))
    (hDvol : (J'.prod ν).map (D s)=volume) :
    J.map Prod.fst=J'.map Prod.fst := by
  letI := hJ.1
  letI := hJ'.1
  let Q := J'.map (fun x=>(encodePlane x.1,x.2))
  let d (z : PlaneCode×PlaneField) := (decodePlane z.1,z.2)
  let enc (z : CPath×CPath) := (codeCPath z.1,codeCPath z.2)
  let dec (z : PCode×PCode) := (decodeCPath z.1,decodeCPath z.2)
  let νc := ν.map enc
  have henc : Measurable enc := (measurable_codeCPath.comp measurable_fst).prodMk (measurable_codeCPath.comp measurable_snd)
  have hdec : Measurable dec := (measurable_decodeCPath.comp measurable_fst).prodMk (measurable_decodeCPath.comp measurable_snd)
  haveI : IsProbabilityMeasure νc := (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 inferInstance
  have hνc : νc.map dec=ν := by
    rw [show νc=ν.map enc from rfl,Measure.map_map hdec henc]
    conv_rhs => rw [←Measure.map_id (μ:=ν)]
    apply Measure.map_congr
    exact ae_of_all _ fun z=>Prod.ext (decodeCPath_codeCPath _) (decodeCPath_codeCPath _)
  let E (z : (PlaneCode×PlaneField)×(PCode×PCode)) := (d z.1,dec z.2)
  have hd : Measurable d := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hE : Measurable E := (hd.comp measurable_fst).prodMk (hdec.comp measurable_snd)
  obtain ⟨hQ,hDecode⟩ := absolute_sample_code_clk hJ' hvol
  letI : SigmaFinite Q := hQ
  have hEJ : (Q.prod νc).map E=J'.prod ν := by
    change (Q.prod νc).map (Prod.map d dec)=_
    rw [←Measure.map_prod_map _ _ hd hdec,hνc]
    exact congrArg (fun m : Measure (PlaneRay×PlaneField)=>m.prod ν) hDecode
  let R (z : (PlaneRay×PlaneField)×(CPath×CPath)) := z.1.1
  let S := R∘E
  have hR : Measurable R := measurable_fst.fst
  have hS : Measurable S := hR.comp hE
  have hRG : ∀ᵐ z∂J.prod ν,R z∈planeCont ∧ (R z).stoppedAt V ∧
      (R z).admissibleTo ((R z).exitTime V) ∧ (p.ρ=0→(R z).passiveTo ((R z).exitTime V)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ.2.1] with z hz
    exact ⟨continuous_stopped_plane hz.1 hz.2.1,hz⟩
  have hSG' : ∀ᵐ z∂J'.prod ν,R z∈planeCont ∧ (R z).stoppedAt V ∧
      (R z).admissibleTo ((R z).exitTime V) ∧ (p.ρ=0→(R z).passiveTo ((R z).exitTime V)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ'.2.1] with z hz
    exact ⟨continuous_stopped_plane hz.1 hz.2.1,hz⟩
  have hSG : ∀ᵐ z∂Q.prod νc,S z∈planeCont ∧ (S z).stoppedAt V ∧
      (S z).admissibleTo ((S z).exitTime V) ∧ (p.ρ=0→(S z).passiveTo ((S z).exitTime V)) :=
    ae_of_ae_map hE.aemeasurable (hEJ.symm ▸ hSG')
  have hSp : ∀ᵐ z∂Q.prod νc,∀ t : ℝ,t≤(S z).exitTime V→
      extendedDriver p (fun u=>D u (E z)) (fun u=>Y u (E z)) t=(S z).U t ∧
        (p.ρ≠0→Y t (E z)=(S z).X t) :=
    ae_of_ae_map hE.aemeasurable (hEJ.symm ▸ hSpre)
  have hPath : (J.prod ν).map (fun x t=>(C t x,X t x))=
      (Q.prod νc).map (fun x t=>(D t (E x),Y t (E x))) := by
    rw [hLaw,←hEJ,Measure.map_map (Measurable.of_eval fun t=>(hD t).prodMk (hY t)) hE]
    rfl
  have hVol : (Q.prod νc).map (D s∘E)=volume := by
    rw [←Measure.map_map (hD s) hE,hEJ,hDvol]
  have hra := ray_law_of_completed_angles hR hS hC hX
    (fun t=>(hD t).comp hE) (fun t=>(hY t).comp hE)
    (ae_of_all _ fun x=>⟨hCc x,hXc x⟩) (ae_of_all _ fun x=>⟨hDc (E x),hYc (E x)⟩)
    hRG hSG hRpre hSp hPath hVol
  have hPMap (J₀ : Measure (PlaneRay×PlaneField)) : (J₀.prod ν).map R=J₀.map Prod.fst := by
    change (J₀.prod ν).map (Prod.fst∘Prod.fst)=_
    rw [←Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have hSMap : (Q.prod νc).map S=J'.map Prod.fst := by
    change (Q.prod νc).map (R∘E)=_
    rw [←Measure.map_map hR hE,hEJ,hPMap]
  rw [hPMap,hSMap] at hra
  exact hra

end

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer

/-- Forgetting the initial gap in the actual independent restart
gives the common completed center path law at a deterministic cut. -/
theorem absolute_completed_center_cut_clk {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLawClock p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    P.map (C s)=volume ∧
    ∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
      P.map (fun z=>(C s z,H z))=volume.prod W ∧
      ∀ᵐ z∂P,∀ u : ℝ≥0,C (s+u) z=C s z+canonBM0 u (H z) := by
  intro P C
  letI := hJ.1
  let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
  let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
    ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  let H := toCPath F hFc
  obtain ⟨hHm,hLaw⟩ := completed_center_restart_clk hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hν hW hW0
  have hInit : C s=ᵐ[P] fun z=>centerValue z.1.1 p s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ.2.1,
      Measure.quasiMeasurePreserving_fst.ae hs] with z hz hsx
    simp [C,completedAbsoluteCenter,extendedCenter,planeContinuous,continuous_stopped_plane hz.1 hz.2.1,min_eq_left hsx]
  have hVol : P.map (C s)=volume := by
    rw [Measure.map_congr hInit]
    change (J.prod ν).map ((fun x : PlaneRay×PlaneField=>centerValue x.1 p s)∘Prod.fst)=_
    have hCM : Measurable (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) :=
      (measurable_centerValue p s).comp measurable_fst
    rw [←Measure.map_map hCM measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,hCenter]
  refine ⟨hVol,H,hHm,?_,?_⟩
  · let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) := (centerValue z.1.1 p s,z.1.1.X s)
    have hAm : Measurable A := ((measurable_centerValue p s).comp measurable_fst.fst).prodMk
      (((measurable_pi_apply s).comp measurable_planeX).comp measurable_fst.fst)
    have hh := congrArg (fun m : Measure ((ℝ×ℝ)×CPath)=>m.map (Prod.map Prod.fst id)) hLaw
    have hm : Measurable (Prod.map Prod.fst id : (ℝ×ℝ)×CPath→ℝ×CPath) :=
      measurable_fst.fst.prodMk measurable_snd
    rw [Measure.map_map hm (hAm.prodMk hHm),←Measure.map_prod_map _ _ measurable_fst measurable_id,
      Measure.map_id,Measure.map_map measurable_fst hAm] at hh
    change P.map (fun z=>(centerValue z.1.1 p s,H z))=(P.map (fun z=>centerValue z.1.1 p s)).prod W at hh
    rw [←Measure.map_congr hInit, hVol] at hh
    exact (Measure.map_congr (hInit.prodMk EventuallyEq.rfl)).trans hh
  · exact ae_of_all _ fun z u=>by
      change C (s+u) z=C s z+(F u z-F 0 z)
      simp [F]

end

section
set_option maxHeartbeats 2200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer
attribute [local irreducible] completedAbsoluteCenter

theorem absolute_ray_uniqueness_passive_clk {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J) (hJ' : AbsoluteExitLawClock p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hδ : 0<δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha0 : ∀ z,0≤a z) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0)
    (hvar : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) (hρ : p.ρ=0) :
    J.map Prod.fst=J'.map Prod.fst ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
          (p.ρ≠0→X t z=z.1.1.X t)) ∧
      ∀ s : ℝ,s ≤ base→∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
        (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
        (fun u=>X (s+u) z) := by
  letI := hJ.1
  letI := hJ'.1
  let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := completedAbsoluteCenter p V z.1.1 z.2 t
  let read (z : (PlaneRay×PlaneField)×(CPath×CPath)) : PlaneRay×(CPath×CPath) := (z.1.1,z.2)
  have hRead : Measurable read := measurable_fst.fst.prodMk measurable_snd
  have hCm (t : ℝ) : Measurable (C t) :=
    (measurable_completedAbsoluteCenter p V t).comp hRead
  have hCc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>C t z) :=
    continuous_completedAbsoluteCenter p V z.1.1 z.2
  have hr : 0<B⁻¹ := inv_pos.2 hB
  have hCut (s : ℝ) (h : s≤base) := absolute_completed_center_cut_clk hJ (hs s h) (hCenter s h)
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har (by linarith : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s) hν hW hW0
  have hCut' (s : ℝ) (h : s≤base) := absolute_completed_center_cut_clk hJ' (hs' s h) (hCenter' s h)
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har (by linarith : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s) hν hW hW0
  have hLaw := completed_center_path_law hCm hCm (fun s h=>(hCut s h).2) (fun s h=>(hCut' s h).2)
  let X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ := fun _ _=>0
  let F (c : ℝ→ℝ) (t : ℝ) := (c t,(0:ℝ))
  have hF : Measurable F := Measurable.of_eval fun t=>(measurable_pi_apply t).prodMk measurable_const
  have hPath := congrArg (fun m : Measure (ℝ→ℝ)=>m.map F) hLaw
  rw [Measure.map_map hF (Measurable.of_eval hCm),Measure.map_map hF (Measurable.of_eval hCm)] at hPath
  have hPre (J₀ : Measure (PlaneRay×PlaneField)) (hJ₀ : AbsoluteExitLawClock p V J₀) :
      ∀ᵐ z∂J₀.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t ∧ (p.ρ≠0→X t z=z.1.1.X t) := by
    letI := hJ₀.1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ₀.2.1] with z hz t ht
    have hh := extended_angles_prefix p hp z.1.1 (z.1.1.exitTime V) (fun u=>bilateralNoise u z.2) (fun _=>0) ht
    refine ⟨?_,fun hn=>False.elim (hn hρ)⟩
    have hu : uu p=0 := by simp [uu,hρ]
    have hcz : C t z=extendedCenter p z.1.1 (z.1.1.exitTime V) (fun u=>bilateralNoise u z.2) t := by
      simp [C,completedAbsoluteCenter,planeContinuous,continuous_stopped_plane hz.1 hz.2.1]
    have hangle := hh.1
    simp only [extendedDriver,hu,zero_mul,sub_zero,add_zero] at hangle ⊢
    rw [hcz]
    exact hangle
  refine ⟨absolute_completed_ray_law_clk hJ hJ' (hCenter' base le_rfl) hCm (fun _=>measurable_const)
    hCm (fun _=>measurable_const) hCc (fun _=>continuous_const) hCc (fun _=>continuous_const)
    (hPre J hJ) (hPre J' hJ') hPath (hCut' base le_rfl).1, X,hPre J hJ,?_⟩
  exact fun _ _=>ae_of_all _ fun _ hn=>False.elim (hn hρ)

end

section
set_option maxHeartbeats 2200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer
attribute [local irreducible] completedAbsoluteCenter

theorem absolute_ray_uniqueness_active_clk {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J) (hJ' : AbsoluteExitLawClock p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hδ : 0<δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha0 : ∀ z,0≤a z) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0)
    (hvar : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) (hρ : p.ρ≠0) :
    J.map Prod.fst=J'.map Prod.fst ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
          (p.ρ≠0→X t z=z.1.1.X t)) ∧
      ∀ s : ℝ,s ≤ base→∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
        (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
        (fun u=>X (s+u) z) := by
  letI := hJ.1
  letI := hJ'.1
  let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := completedAbsoluteCenter p V z.1.1 z.2 t
  let read (z : (PlaneRay×PlaneField)×(CPath×CPath)) : PlaneRay×(CPath×CPath) := (z.1.1,z.2)
  have hRead : Measurable read := measurable_fst.fst.prodMk measurable_snd
  have hCm (t : ℝ) : Measurable (C t) :=
    (measurable_completedAbsoluteCenter p V t).comp hRead
  have hCc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>C t z) :=
    continuous_completedAbsoluteCenter p V z.1.1 z.2
  have hr : 0<B⁻¹ := inv_pos.2 hB
  have hu : uu p≠0 := by unfold uu;exact div_ne_zero hρ (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 hp.1))
  have hForce (s : ℝ) (h : s≤base) := absolute_force_clk hp hu hJ (hs s h) (hCenter s h)
    hV hB hVB hδ.le hδB a f g ha has har hfr hgi hC
  have hForce' (s : ℝ) (h : s≤base) := absolute_force_clk hp hu hJ' (hs' s h) (hCenter' s h)
    hV hB hVB hδ.le hδB a f g ha has har hfr hgi hC
  obtain ⟨hVol,X,hX,hXc,hPre,hCut⟩ := absolute_completed_restart_data_clk hp hJ hs hCenter hForce
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har hvar hν hW hW0
  obtain ⟨hVol',Y,hY,hYc,hPre',hCut'⟩ := absolute_completed_restart_data_clk hp hJ' hs' hCenter' hForce'
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har hvar hν hW hW0
  have hRest := completed_stationary_restart hp.1 hp.2 hW hW0 hCm hX hVol hCut
  have hRest' := completed_stationary_restart hp.1 hp.2 hW hW0 hCm hY hVol' hCut'
  have hLaw := absolute_completed_path_law hp.1 hp.2 (c₀:=1) hCm hX hCm hY
    (fun s h=>by simpa only [one_mul] using hRest s h) (fun s h=>by simpa only [one_mul] using hRest' s h)
  refine ⟨absolute_completed_ray_law_clk hJ hJ' (hCenter' base le_rfl) hCm hX hCm hY hCc hXc hCc hYc
    (hPre.mono fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩)
    (hPre'.mono fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩) hLaw (hVol' base le_rfl),
    X,hPre.mono (fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩),?_⟩
  intro s hs₀
  obtain ⟨H,hH,hPair,hGood⟩ := hCut s hs₀
  filter_upwards [hGood,hPre,Measure.quasiMeasurePreserving_fst.ae (hs s hs₀)] with z hz hp hsx hn
  have hNoise : (fun u=>canonBM0 u (H z))=fun u : ℝ≥0=>C (s+u) z-C s z := by
    funext u
    have he : C (s+u) z=C s z+canonBM0 u (H z) := hz.1 u
    rw [he]
    ring
  have h := hz.2
  rw [(hp s hsx).1,hNoise] at h
  exact h

end

section
set_option maxHeartbeats 2200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer
attribute [local irreducible] completedAbsoluteCenter

/-- Every absolute compact-exit prescription with the common center
intensity has the same stopped ray law. Retain one complete angle
realization for the subsequent conditional field comparison. -/
theorem absolute_ray_uniqueness_clk {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J) (hJ' : AbsoluteExitLawClock p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hδ : 0<δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha0 : ∀ z,0≤a z) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0)
    (hvar : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    J.map Prod.fst=J'.map Prod.fst ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
          (p.ρ≠0→X t z=z.1.1.X t)) ∧
      ∀ s : ℝ,s ≤ base→∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
        (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
        (fun u=>X (s+u) z) := by
  by_cases hρ:p.ρ=0
  · exact absolute_ray_uniqueness_passive_clk hp hJ hJ' hs hs' hCenter hCenter' hV hB hVB hδ hδB a f g ha0 ha has har hfr hgi hC hvar hν hW hW0 hρ
  · exact absolute_ray_uniqueness_active_clk hp hJ hJ' hs hs' hCenter hCenter' hV hB hVB hδ hδB a f g ha0 ha has har hfr hgi hC hvar hν hW hW0 hρ

end

section
set_option maxHeartbeats 1800000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- On a finite slab the conditional center data and integrability
of every compact plane evaluation follow from the actual Gaussian law. -/
theorem slab_mean_process_data_clk {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P₀)
    {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {a b : ℝ} (hab : a<b) :
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)
    let A (t : ℝ≥0) := canonicalMarkedClock V s t
    let c (t : ℝ≥0) (e : PlaneRay) := centerValue e p (min (s+t) (e.exitTime V))
    let v (t : ℝ≥0) (e : PlaneRay) := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-min (s+t) (e.exitTime V)
    ∃ (K : ℝ≥0→Kernel MarkedHistory PlaneField) (M : ℝ≥0→MarkedHistory→PlaneField),
      (∀ t,IsMarkovKernel (K t)) ∧ (∀ t,Measurable (M t)) ∧
      (∀ t,Given P (A t∘Prod.fst) Prod.snd (K t)) ∧
      (∀ t φ,∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g φ)=
        gaussianReal (M t (A t x.1) φ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) φ φ).toNNReal) ∧
      (∀ t,∀ᵐ x∂P,Represents (M t (A t x.1)) (x.1.outside (min (s+t) (x.1.exitTime V)))
        (x.1.mean p (min (s+t) (x.1.exitTime V)))) ∧
      (∀ t,∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
        greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1 ∧ 0≤v t x.1) ∧
      ∀ φ : PlaneTest,Integrable (fun x=>x.2 φ) P := by
  intro P A c v
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_canonical_kernel_clk hJ hs hCenter hab
  letI := hP
  choose K hK M hM hGiven hChar hRep using hKernel
  have hData (t : ℝ≥0) : ∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
      greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1 ∧ 0≤v t x.1 := by
    filter_upwards [hPac.ae_le hJ.2.1,hRep t] with x hx hm
    let u := min (s+t) (x.1.exitTime V)
    have hu : u≤x.1.exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hu
    exact absolute_center_eval_data hg hm.2 hB hr hrB hδ hδr
      ((stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hu) ψ hψ0 hψ1 hsupp hrad
  refine ⟨K,M,hK,hM,hGiven,hChar,fun t=>(hRep t).mono fun _ hx=>hx.2,hData,?_⟩
  let α := planeTest ψ
  let L := (K 0).map (fun g=>g α)
  letI := hK 0
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply α)
  have hL : Given P (A 0∘Prod.fst) (fun x=>x.2 α) L :=
    N20_0.given_kernel_congr (N29_2.given_comp_output (hGiven 0) (measurable_distOn_apply α))
      (ae_of_all _ fun z=>(Kernel.map_apply _ (measurable_distOn_apply α) z).symm)
  let D₀ := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s
  have hGauss : ∀ᵐ x∂P,L (A 0 x.1)=gaussianReal (centerValue x.1 p s) D₀.toNNReal := by
    filter_upwards [hData 0,hChar 0 α,hPac.ae_le hs] with x hd hc hsx
    rw [show L (A 0 x.1)=(K 0 (A 0 x.1)).map (fun g=>g α) from Kernel.map_apply _ (measurable_distOn_apply α) _,
      hc,hd.1,hd.2.1]
    simp [c,v,D₀,min_eq_left hsx]
  have hSlab : ∀ᵐ x∂P,centerValue x.1 p s∈Icc a b :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (((measurable_centerValue p s).comp measurable_fst) measurableSet_Icc))
  have hBound : ∀ᵐ x∂P,|centerValue x.1 p s| ≤ max |a| |b| ∧ (D₀.toNNReal:ℝ)≤D₀ := by
    filter_upwards [hSlab] with x hx
    refine ⟨abs_le.2 ⟨by linarith [neg_abs_le a,le_max_left |a| |b|,hx.1],
      by linarith [le_abs_self b,le_max_right |a| |b|,hx.2]⟩,?_⟩
    rw [Real.coe_toNNReal _ hvar]
  have hY := memLp_of_bounded_gaussian_given ((measurable_canonicalMarkedClock V s 0).comp measurable_fst)
    L hL (le_trans (abs_nonneg a) (le_max_left _ _)) hvar hGauss hBound
  have hc : (ENNReal.ofReal (b-a))⁻¹≠∞ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 hab))
  have hDom : P≤(ENNReal.ofReal (b-a))⁻¹ • J := by
    apply Measure.le_iff.2
    intro S hS
    change ((ENNReal.ofReal (b-a))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)) S≤_
    rw [Measure.smul_apply,Measure.smul_apply]
    gcongr <;> exact Measure.restrict_le_self
  exact slab_all_tests_integrable hh hField hc hDom (mass_planeTest ψ |>.trans hψ1) hY

end

section
set_option maxHeartbeats 3000000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- Equal stopped ray laws with the actual conditional Gaussian field
data have the same tested conditional mean at each finite horizon
when the test was outside the initial hull. -/
theorem absolute_slab_mean_zero_clk {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {a b : ℝ} (hab : a<b)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hPre : ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
        (p.ρ≠0→X t z=z.1.1.X t))
    (hGap : ∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
      (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
      (fun u=>X (s+u) z))
    (φ : PlaneTest) (hSupport : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s)
    {Q : Measure (PlaneRay×PlaneField)} [IsProbabilityMeasure Q]
    (K L : ℝ≥0→Kernel MarkedHistory PlaneField) (M N : ℝ≥0→MarkedHistory→PlaneField)
    (hK : ∀ t,IsMarkovKernel (K t)) (hL : ∀ t,IsMarkovKernel (L t))
    (hM : ∀ t,Measurable (M t)) (hN : ∀ t,Measurable (N t)) :
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)
    let A (t : ℝ≥0) := canonicalMarkedClock V s t
    let c (t : ℝ≥0) (e : PlaneRay) := centerValue e p (min (s+t) (e.exitTime V))
    let v (t : ℝ≥0) (e : PlaneRay) := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-min (s+t) (e.exitTime V)
    P.map Prod.fst=Q.map Prod.fst→
    (∀ t,Given P (A t∘Prod.fst) Prod.snd (K t))→
    (∀ t,Given Q (A t∘Prod.fst) Prod.snd (L t))→
    (∀ t ζ,∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g ζ)=
      gaussianReal (M t (A t x.1) ζ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) ζ ζ).toNNReal)→
    (∀ t ζ,∀ᵐ x∂Q,(L t (A t x.1)).map (fun g=>g ζ)=
      gaussianReal (N t (A t x.1) ζ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) ζ ζ).toNNReal)→
    (∀ᵐ x∂P,Represents (M 0 (A 0 x.1)) (x.1.outside s) (x.1.mean p s))→
    (∀ᵐ x∂Q,Represents (N 0 (A 0 x.1)) (x.1.outside s) (x.1.mean p s))→
    (∀ t,∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
      greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1)→
    (∀ t,∀ᵐ x∂Q,N t (A t x.1) (planeTest ψ)=c t x.1)→
    Integrable (fun x=>x.2 φ) P→Integrable (fun x=>x.2 φ) Q→
    ∀ t,∀ᵐ x∂P,M t (A t x.1) φ=N t (A t x.1) φ := by
  intro P A c v hLaw hGivenP hGivenQ hCharP hCharQ hRepP hRepQ hCP hCQ hiP hiQ
  obtain ⟨hP,hPac,_⟩ := absolute_slab_kernel_clk hJ hs hCenter hab
  letI := hP
  have hGood : ∀ᵐ x∂P,x.1∈planeCont ∧ x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx hsx
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,hx.2.1,hx.2.2,hsx⟩)
  have hCont := hGood.mono fun _ hx=>hx.1
  let F₀ := absoluteExitFiltration P Prod.fst hCont
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
    ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
  let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
  let Y (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
  let D (t : ℝ≥0) (x : PlaneRay×PlaneField) := M t (A t x.1) φ-N t (A t x.1) φ
  let D₀ := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s
  have hA (t : ℝ≥0) : Measurable (A t) := measurable_canonicalMarkedClock V s t
  have hF (t : ℝ≥0) : F t=readSigma P (A t∘Prod.fst) := by
    have he := exit_clock_readSigma (hGood.mono fun _ hx=>⟨hx.1,hx.2.1⟩) (s+t)
    change readSigma P (fun x=>x.1.absolute (s+t))=_
    rw [←he]
    apply N21_1Pair.disk_readSigma_congr
    filter_upwards [hCont] with x hx
    exact (canonicalMarkedClock_eq V s t hx).symm
  obtain ⟨hℓ,hY,hYc,hYe⟩ := stopped_center_read measurable_fst V p s
    (hGood.mono fun _ hx=>⟨hx.1,hx.2.1,hx.2.2.2.2⟩)
  have hCap (t : ℝ≥0) : ∀ᵐ x∂P,s+((min t (T x):ℝ≥0):ℝ)=min (s+t) (x.1.exitTime V) := by
    filter_upwards [hGood] with x hx
    change s+((min t ((planeContinuous x.1).exitTime V-s).toNNReal:ℝ≥0):ℝ)=_
    rw [planeContinuous,if_pos hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2.2.2),add_min,add_sub_cancel]
  have hDi (t : ℝ≥0) : Integrable (D t) P := by
    letI := hK t
    letI := hL t
    have hp := conditional_field_mean ((hA t).comp measurable_fst) (K t) (hGivenP t) φ hiP (hCharP t φ)
    have hq := conditional_field_mean ((hA t).comp measurable_fst) (L t) (hGivenQ t) φ hiQ (hCharQ t φ)
    have hmi : Integrable (fun x=>M t (A t x.1) φ) P := integrable_condExp.congr hp
    have hni : Integrable (fun x=>N t (A t x.1) φ) Q := integrable_condExp.congr hq
    have hnm := ((measurable_distOn_apply φ).comp (hN t)).comp (hA t)
    have hni' := (integrable_map_measure hnm.aestronglyMeasurable measurable_fst.aemeasurable).2 hni
    rw [←hLaw] at hni'
    exact hmi.sub ((integrable_map_measure hnm.aestronglyMeasurable measurable_fst.aemeasurable).1 hni')
  let W (t : ℝ≥0) (e : PlaneRay) : Window :=
    if he : IsOpen (e.outside (min (s+t) (e.exitTime V))) then ⟨_,he⟩ else V
  have hW (t : ℝ≥0) : ∀ᵐ x∂P,points (W t x.1)=x.1.outside (min (s+t) (x.1.exitTime V)) ∧
      ZBAdmissible (W t x.1) ∧ (points (W t x.1)).Nonempty := by
    filter_upwards [hGood] with x hx
    let u := min (s+t) (x.1.exitTime V)
    have hu : u≤x.1.exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hu
    have he : IsOpen (x.1.outside u) := (isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl
    have hW' : W t x.1=⟨x.1.outside u,he⟩ := dif_pos he
    rw [hW']
    refine ⟨rfl,trace_zbAdmissible_to hg,⟨((B+1:ℝ):ℂ),?_⟩⟩
    intro hz
    have hh := (stopped_capacity_upper hV hx.2.1 hx.2.2.1 hB hVB).2 _ hu hz
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<B+1)] at hh
    linarith
  have hWQ (t : ℝ≥0) : ∀ᵐ x∂Q,points (W t x.1)=x.1.outside (min (s+t) (x.1.exitTime V)) ∧
      ZBAdmissible (W t x.1) ∧ (points (W t x.1)).Nonempty :=
    ae_transfer_ray_predicate hCont hLaw (A:=fun e=>points (W t e)=e.outside (min (s+t) (e.exitTime V)) ∧
      ZBAdmissible (W t e) ∧ (points (W t e)).Nonempty) (hW t)
  -- The remaining assembly uses the normalized clock, the actual
  -- independent continuation, and the deterministic innovation reader.
  have hTw' (a₀ : ℝ) (t : ℝ≥0) : ∃ (z : MarkedHistory→ℂ) (c' : MarkedHistory→ℝ),Measurable z ∧ Measurable c' ∧
      (∀ᵐ x∂P,z (A t x.1)=cis (a₀*Y t x)*(Real.exp (-(a₀^2*(D₀-(min t (T x):ℝ)))/2):ℂ)) ∧
      P[fun x=>cis (a₀*x.2 (planeTest ψ))*(I*(x.2 φ:ℂ))|readSigma P (A t∘Prod.fst)]=ᵐ[P]
        (fun x=>z (A t x.1)*(I*(M t (A t x.1) φ:ℂ)-(c' (A t x.1):ℂ))) ∧
      Q[fun x=>cis (a₀*x.2 (planeTest ψ))*(I*(x.2 φ:ℂ))|readSigma Q (A t∘Prod.fst)]=ᵐ[Q]
        fun x=>z (A t x.1)*(I*(N t (A t x.1) φ:ℂ)-(c' (A t x.1):ℂ)) := by
    letI := hK t
    letI := hL t
    have hGP (ζ : PlaneTest) : ∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g ζ)=
        gaussianReal (M t (A t x.1) ζ) (greenCov (points (W t x.1)) ζ ζ).toNNReal := by
      filter_upwards [hW t,hCharP t ζ] with x hx hh
      rwa [hx.1]
    have hGQ (ζ : PlaneTest) : ∀ᵐ x∂Q,(L t (A t x.1)).map (fun g=>g ζ)=
        gaussianReal (N t (A t x.1) ζ) (greenCov (points (W t x.1)) ζ ζ).toNNReal := by
      filter_upwards [hWQ t,hCharQ t ζ] with x hx hh
      rwa [hx.1]
    have hv : ∀ᵐ x∂P,greenCov (points (W t x.1)) (planeTest ψ) (planeTest ψ)=v t x.1 := by
      filter_upwards [hW t,hCP t] with x hx hh
      rw [hx.1]
      exact hh.2
    obtain ⟨z,c',hz,hc,hzP,htP,htQ⟩ := common_plane_twist_read hCont hLaw (hA t) (W t)
      ((hW t).mono fun _ hx=>hx.2) ((hWQ t).mono fun _ hx=>hx.2)
      (K t) (L t) (hGivenP t) (hGivenQ t) (hM t) (hN t) hGP hGQ
      φ (planeTest ψ) hiP hiQ (c t) (v t) ((hCP t).mono fun _ hx=>hx.1) (hCQ t) hv a₀
    refine ⟨z,c',hz,hc,?_,htP,htQ⟩
    filter_upwards [hzP,hYe,hCap t] with x hx hy hc
    have hy' : Y t x=c t x.1 := hy t
    rw [hx,hy']
    have hv' : v t x.1=D₀-(min t (T x):ℝ) := by
      dsimp only [v,D₀]
      rw [←hc]
      simp only [NNReal.coe_min]
      ring
    rw [hv']
  let z (a₀ : ℝ) (x : PlaneRay×PlaneField) := cis (a₀*x.2 (planeTest ψ))*(I*(x.2 φ:ℂ))
  have hzi (a₀ : ℝ) {R : Measure (PlaneRay×PlaneField)} (hi : Integrable (fun x=>x.2 φ) R) :
      Integrable (z a₀) R :=
    (hi.ofReal.const_mul I).bdd_mul
      (N21_2.continuous_cis.measurable.comp (((measurable_distOn_apply _).comp measurable_snd).const_mul a₀)).aestronglyMeasurable
      (c:=1) (ae_of_all _ fun x=>by rw [IGBlueprint.Lib.norm_cis])
  obtain ⟨hD,hDM⟩ := mean_difference_clock measurable_fst hLaw hA
    (fun u v huv=>observed_canonicalMarkedClock_mono V s huv) hF
    (fun t q=>M t q φ) (fun t q=>N t q φ)
    (fun t=>(measurable_distOn_apply φ).comp (hM t)) (fun t=>(measurable_distOn_apply φ).comp (hN t))
    hY hℓ (fun a₀=>hzi a₀ hiP) (fun a₀=>hzi a₀ hiQ) D₀ hTw' hDi
  have hzero : D 0=ᵐ[P] 0 := by
    have hContQ : ∀ᵐ x∂Q,x.1∈planeCont :=
      ae_transfer_ray_predicate hCont hLaw (A:=fun e=>e∈planeCont) hCont
    have h := ae_transfer_ray_predicate hContQ hLaw.symm
      (A:=fun e=>Represents (N 0 (A 0 e)) (e.outside s) (e.mean p s)) hRepQ
    filter_upwards [hRepP,h,hPac.ae_le hSupport] with x hp hq hsx
    exact sub_eq_zero.2 (early_mean_agreement φ hsx hp hq)
  let β := entranceFuture bilateralNoise s
  have hβm (t : ℝ≥0) : Measurable (β t) := (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
  have hβc (w : CPath×CPath) : Continuous (β · w) :=
    ((continuous_bilateralNoise w).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hβ0 (w : CPath×CPath) : β 0 w=0 := by simp [β,entranceFuture]
  let G := Filtration.natural β (fun t=>(hβm t).stronglyMeasurable)
  have hβ := InteractingSLE.ZhanGT4.A1RefCD.isFilteredBrownianReal_natural
    (isBrownianReal_entranceFuture hν s) hβm
  have hβpre := LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hβ
  let B₀ := complNoise (fun t x=>Y t x-Y 0 x) (fun t x=>min t (T x)) β
  have hBrown : IsFilteredBrownianReal (prodFiltration F G) B₀ (P.prod ν) :=
    absolute_slab_exp_completion_clk hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      hvar hab hβpre hβc hβ0
  have hBc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (B₀ · z) :=
    (((hYc z.1).sub continuous_const).add (hβc z.2)).sub ((hβc z.2).comp (continuous_id.min continuous_const))
  let C (u : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := completedAbsoluteCenter p V z.1.1 z.2 u
  have hInit : ∀ᵐ z∂P.prod ν,C s z=centerValue z.1.1 p s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz
    simp [C,completedAbsoluteCenter,extendedCenter,planeContinuous,hz.1,min_eq_left hz.2.2.2.2]
  have hRead : ∀ᵐ z∂P.prod ν,∀ u : ℝ≥0,B₀ u z-B₀ 0 z=C (s+u) z-C s z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz u
    change B₀ u z-B₀ 0 z=completedAbsoluteCenter p V z.1.1 z.2 (s+u)-
      completedAbsoluteCenter p V z.1.1 z.2 s
    rw [completedAbsoluteCenter_increment p V hz.1 hz.2.2.2.2]
    simp [B₀,complNoise,Y,T,planeContinuous,hz.1,β,hβ0]
  intro t
  have hProdAC := hPac.prod (Measure.AbsolutelyContinuous.rfl : ν≪ν)
  obtain ⟨f,hf,hfRead⟩ := absolute_innovation_reader hp
    (Measure.quasiMeasurePreserving_fst.ae hGood) hInit (hProdAC.ae_le hPre) (hProdAC.ae_le hGap)
    (fun u=>(hBrown.2.1 u).mono ((prodFiltration F G).le _) le_rfl) hBc hRead t
    (fun q=>M t q φ-N t q φ) (((measurable_distOn_apply φ).comp (hM t)).sub ((measurable_distOn_apply φ).comp (hN t)))
  let A₀ (z : (PlaneRay×PlaneField)×(CPath×CPath)) := encodePlane (A 0 z.1.1).2
  have hA₀ : Measurable[prodFiltration F G 0] A₀ := by
    have h : Measurable (fun q : MarkedHistory=>encodePlane q.2) := measurable_encodePlane.comp measurable_snd
    have hh : Measurable[F 0] (fun x : PlaneRay×PlaneField=>encodePlane (A 0 x.1).2) := by
      rw [hF]
      exact measurable_readSigma P h (h.comp ((hA 0).comp measurable_fst)) (fun _=>rfl)
    exact hh.comp (measurable_fst : @Measurable _ _ (prodFiltration F G 0) (F 0) Prod.fst)
  have h := completed_mean_difference_zero (fun u=>(hY u).sub ((hY 0).mono (F.mono bot_le))) hD hDi hℓ hβpre hβc
    hBrown hDM hzero hBc t hA₀ f hf hfRead
  exact h.mono fun x hx=>sub_eq_zero.1 hx

end

section
set_option maxHeartbeats 2000000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS

/-- The actual terminal characteristic over every ray event agrees
on each normalized finite center slab for an initially exterior test. -/
theorem absolute_slab_char_comparison_clk {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P₀)
    {p : Seed} (hp : p.good) {V : Window} {J J' : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLawClock p V J) (hJ' : AbsoluteExitLawClock p V J')
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    (hField' : J'.map Prod.snd=(P₀.prod volume).map (model 1 h))
    (hRay : J.map Prod.fst=J'.map Prod.fst)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hs' : ∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hPre : ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
        (p.ρ≠0→X t z=z.1.1.X t))
    (hGap : ∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
      (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
      (fun u=>X (s+u) z))
    (φ : PlaneTest) (hSupport : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s)
    {a b : ℝ} (hab : a<b) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    let Q := (ENNReal.ofReal (b-a))⁻¹ • J'.restrict (C ⁻¹' Icc a b)
    ∀ S : Set PlaneRay,MeasurableSet S→
      ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂P=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂Q := by
  intro C P Q S hS
  obtain ⟨hP,hPac,_⟩ := absolute_slab_kernel_clk hJ hs hCenter hab
  obtain ⟨hQ,hQac,_⟩ := absolute_slab_kernel_clk hJ' hs' hCenter' hab
  letI := hP
  letI := hQ
  have hLaw : P.map Prod.fst=Q.map Prod.fst := by
    let E := (fun e=>centerValue e p s) ⁻¹' Icc a b
    have hE : MeasurableSet E := measurable_centerValue p s measurableSet_Icc
    change (((ENNReal.ofReal (b-a))⁻¹ • J.restrict (Prod.fst ⁻¹' E)).map Prod.fst)=
      (((ENNReal.ofReal (b-a))⁻¹ • J'.restrict (Prod.fst ⁻¹' E)).map Prod.fst)
    rw [Measure.map_smul,Measure.map_smul,←Measure.restrict_map measurable_fst hE,
      ←Measure.restrict_map measurable_fst hE,hRay] <;> exact measurable_fst.aemeasurable
  obtain ⟨K,M,hK,hM,hGivenP,hCharP,hRepP,hCP,hiP⟩ := slab_mean_process_data_clk hh hJ hField hs hCenter
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hab
  obtain ⟨L,N,hL,hN,hGivenQ,hCharQ,hRepQ,hCQ,hiQ⟩ := slab_mean_process_data_clk hh hJ' hField' hs' hCenter'
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hab
  let A (t : ℝ≥0) := canonicalMarkedClock V s t
  have hRP : ∀ᵐ x∂P,Represents (M 0 (A 0 x.1)) (x.1.outside s) (x.1.mean p s) := by
    filter_upwards [hRepP 0,hPac.ae_le hs] with x hx hsx
    simpa only [NNReal.coe_zero,add_zero,min_eq_left hsx] using hx
  have hRQ : ∀ᵐ x∂Q,Represents (N 0 (A 0 x.1)) (x.1.outside s) (x.1.mean p s) := by
    filter_upwards [hRepQ 0,hQac.ae_le hs'] with x hx hsx
    simpa only [NNReal.coe_zero,add_zero,min_eq_left hsx] using hx
  have hMean := absolute_slab_mean_zero_clk hp hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hvar hab hν hPre hGap φ hSupport K L M N hK hL hM hN hLaw hGivenP hGivenQ hCharP hCharQ hRP hRQ
    (fun t=>(hCP t).mono fun _ hx=>⟨hx.1,hx.2.1⟩) (fun t=>(hCQ t).mono fun _ hx=>hx.1) (hiP φ) (hiQ φ)
  let H := (Real.log B-s).toNNReal
  have hRead (J₀ : Measure (PlaneRay×PlaneField)) (hJ₀ : AbsoluteExitLawClock p V J₀) :
      ∀ᵐ x∂J₀,(A H x.1).2=x.1 := by
    filter_upwards [hJ₀.2.1] with x hx
    have hcap : x.1.exitTime V ≤ s+H := by
      have hh := (stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).1
      have h' := Real.le_coe_toNNReal (Real.log B-s)
      linarith
    rw [show A H x.1=canonicalMarkedClock V s H x.1 from rfl,
      canonicalMarkedClock_eq V s H (continuous_stopped_plane hx.1 hx.2.1),min_eq_right hcap]
    exact hx.1.2.2
  have hCont : ∀ᵐ x∂P,x.1∈planeCont := hPac.ae_le (hJ.2.1.mono fun _ hx=>continuous_stopped_plane hx.1 hx.2.1)
  have hCharQ' : ∀ᵐ x∂P,(L H (A H x.1)).map (fun g=>g φ)=
      gaussianReal (N H (A H x.1) φ) (greenCov (x.1.outside (min (s+H) (x.1.exitTime V))) φ φ).toNNReal := by
    have hContQ : ∀ᵐ x∂Q,x.1∈planeCont :=
      ae_transfer_ray_predicate hCont hLaw (A:=fun e=>e∈planeCont) hCont
    exact ae_transfer_ray_predicate hContQ hLaw.symm
      (A:=fun e=>(L H (A H e)).map (fun g=>g φ)=
        gaussianReal (N H (A H e) φ) (greenCov (e.outside (min (s+H) (e.exitTime V))) φ φ).toNNReal)
      (hCharQ H φ)
  have hEq : ∀ᵐ x∂P,(K H (A H x.1)).map (fun g=>g φ)=(L H (A H x.1)).map (fun g=>g φ) := by
    filter_upwards [hCharP H φ,hCharQ',hMean H] with x hp hq hm
    rw [hp,hq,hm]
  letI := hK H
  letI := hL H
  exact terminal_slab_char hCont hLaw (measurable_canonicalMarkedClock V s H) measurable_snd
    (hPac.ae_le (hRead J hJ)) (hQac.ae_le (hRead J' hJ')) (hGivenP H) (hGivenQ H) φ hEq S hS

end

section
set_option maxHeartbeats 2000000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 QuantumZipper.RS RadTransfer

/-- Any two full absolute compact-exit laws with the unpinned
whole-plane field marginal coincide as joint measures. -/
theorem absolute_exit_unique_clk {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsWholePlaneGFF h P) {p : Seed} (hp : p.good) {U V : Window} (hV : exitWindow V U)
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLawClock p V J) (hJ' : AbsoluteExitLawClock p V J')
    (hField : J.map Prod.snd=(P.prod volume).map (model 1 h))
    (hField' : J'.map Prod.snd=(P.prod volume).map (model 1 h)) :
    J=J' := by
  obtain ⟨B,δ,base,a,f,g,hB,hVB,hδ,hδB,ha0,ha,has,har,hfr,hgi,hMoment,_,hvar,hEarly⟩ :=
    uniform_early_cuts hV 0
  have hr : 0<B⁻¹ := inv_pos.2 hB
  have hs (s : ℝ) (h : s≤base) : ∀ᵐ x∂J,s≤x.1.exitTime V :=
    hJ.2.1.mono fun x hx=>h.trans (hEarly x.1 hx.1 hx.2.1)
  have hs' (s : ℝ) (h : s≤base) : ∀ᵐ x∂J',s≤x.1.exitTime V :=
    hJ'.2.1.mono fun x hx=>h.trans (hEarly x.1 hx.1 hx.2.1)
  have hv (s : ℝ) (h : s≤base) : 0<greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s := by linarith
  have hCenter (s : ℝ) (h : s≤base) := absolute_center_marginal_clk hh.measurable hJ hField hV.1 hB hVB
    hr le_rfl hδ hδB a ha0 ha has har (hs s h) (hv s h)
  have hCenter' (s : ℝ) (h : s≤base) := absolute_center_marginal_clk hh.measurable hJ' hField' hV.1 hB hVB
    hr le_rfl hδ hδB a ha0 ha has har (hs' s h) (hv s h)
  obtain ⟨W,hW,hBW,hW0⟩ := exists_wiener
  letI := hW
  let ν := W.prod W
  have hν (n : ℕ) : IsBrownianReal (entranceIncrement bilateralNoise n) ν :=
    isBrownianReal_entranceIncrement hBW.toIsPreBrownianReal n
  obtain ⟨hRay,X,hPre,hGap⟩ := absolute_ray_uniqueness_clk hp hJ hJ' hs hs' hCenter hCenter'
    hV.1 hB hVB hδ hδB a f g ha0 ha has har hfr hgi hMoment.ne' hvar.le hν hBW hW0
  have hRayCenter : (J.map Prod.fst).map (fun e=>centerValue e p base)=volume := by
    rw [Measure.map_map (measurable_centerValue p base) measurable_fst]
    exact hCenter base le_rfl
  letI : SigmaFinite (J.map Prod.fst) := by
    apply SigmaFinite.of_map _ (measurable_centerValue p base).aemeasurable
    rw [hRayCenter]
    infer_instance
  apply joint_eq_of_punctured_char hRay
  · intro φ
    obtain ⟨ψ,hψ,hAE⟩ := punctured_field_ae_approx hh ((mass_planeTest a).trans ha) (away_planeTest a) φ
    have h1 : ∀ᵐ g∂J.map Prod.snd,Tendsto (fun n=>g (ψ n)) atTop (𝓝 (g φ)) := by rw [hField];exact hAE
    have h2 : ∀ᵐ g∂J'.map Prod.snd,Tendsto (fun n=>g (ψ n)) atTop (𝓝 (g φ)) := by rw [hField'];exact hAE
    exact ⟨ψ,hψ,ae_of_ae_map measurable_snd.aemeasurable h1,ae_of_ae_map measurable_snd.aemeasurable h2⟩
  · intro φ hφ
    obtain ⟨s,hsbase,hSupport⟩ := exists_early_test_cut hV.1 φ hφ base
    have hSup : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s :=
      hJ.2.1.mono fun x hx=>(hSupport x.1 hx.1 hx.2.1).2
    apply slab_char_exhaustion hRay ((measurable_centerValue p s).comp measurable_fst) φ
    intro n
    exact absolute_slab_char_comparison_clk hh hp hJ hJ' hField hField' hRay
      (hs s hsbase.le) (hs' s hsbase.le) (hCenter s hsbase.le) (hCenter' s hsbase.le)
      hV.1 hB hVB hr le_rfl hδ hδB a ha0 ha has har (hv s hsbase.le).le hν hPre (hGap s hsbase.le)
      φ hSup (show -(n+1:ℝ)<n+1 by linarith [show (0:ℝ)≤(n:ℝ) by positivity])

end

section
set_option maxHeartbeats 2000000
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 N21_1Pair

/-- Every proper exit prescription supplies reverse seam certificates
for the actual conditional field law at each marked stop. -/
theorem reverse_exit_certificates_with_proper_clk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U V O : Window} (G : ExitSeamSetup U O (closure (points V)))
    (hV : exitWindow V U) (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {p : Seed} {J : Measure (ExitPair U)} (hJ : ExitPrescriptionClock p m V J)
    {τ : PlaneRay→ℝ} (hτ : exitStop V J τ) (hc : clockStop V τ) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    let H := fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))
    ∃ R : ExitPair U→MarkedHistory,Measurable R ∧ R=ᵐ[J] H ∧
      ∃ K : Kernel MarkedHistory (Fld U),∃ _ : IsMarkovKernel K,Given J R Prod.snd K ∧
        ∀ᵐ x∂J,Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
          Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
          (P'.rnDeriv W'=ᵐ[W'] d) ∧
          Given (K (R x)) (restrictDist G.A) id (G.properGlue Lp) ∧
          ∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist G.A) id (G.planeGlue Lw) ∧
            (∃ MW : PlaneField,x.1.hasBanks p (τ x.1) ∧
              Represents MW (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
              ∀ φ : PlaneTest,W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
            ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ ((K (R x)).map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  intro W₀ P₀ W' P' d H
  letI := hJ.1.1
  have ht := hτ.1.1.comp_aemeasurable (measurable_fst : Measurable (Prod.fst : ExitPair U→PlaneRay)).aemeasurable
  have hH : AEMeasurable H J := ht.prodMk (aemeasurable_absolute measurable_fst (exit_continuous_clk hJ) ht)
  let R := hH.mk H
  have hR := hH.measurable_mk
  have hHR : H=ᵐ[J] R := hH.ae_eq_mk
  obtain ⟨M,hM,hGreen⟩ := hJ.2.2 τ hc hτ
  have hG : GreenGiven J (readSigma J R) Prod.snd M (fun x=>points U\x.1.trace (τ x.1)) := by
    rw [←disk_readSigma_congr hHR]
    exact hGreen
  let K := condDistrib Prod.snd R J
  have hGiven : Given J R Prod.snd K := given_condDistrib hR.aemeasurable measurable_snd.aemeasurable
  have hA : ∀ᵐ x∂J,IsOpen (points U\x.1.trace (τ x.1)) ∧ (points U\x.1.trace (τ x.1))⊆points U := by
    filter_upwards [hJ.2.1,hτ.2] with x hx hb
    have he : x.1.admissibleTo (τ x.1) :=
      ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 hb,fun s t hst h₂=>hx.2.1.2 s t hst (h₂.trans hb)⟩
    exact ⟨U.isOpen.sdiff (isClosed_trace _ _ he.1.1 he.1.2.2.1),sdiff_subset⟩
  have hFull := greenGiven_condDistrib_full hU measurable_snd.aemeasurable hR hA hG
  have hKne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  refine ⟨R,hR,hHR.symm,K,inferInstance,hGiven,?_⟩
  filter_upwards [hJ.2.1,hτ.2,hM,hFull,hA] with x hx hb hMx hQ hAx
  have he : x.1.admissibleTo (τ x.1) :=
    ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 hb,fun s t hst h₂=>hx.2.1.2 s t hst (h₂.trans hb)⟩
  have hTK := stopped_trace_subset_closure hV.1 hx.1 hx.2.1 hb
  obtain ⟨ξ,hξ,hξG,hQEq⟩ := hQ
  letI := hξ
  let D := win (points U\x.1.trace (τ x.1))
  have hD : points D=points U\x.1.trace (τ x.1) := hAx.1.interior_eq
  have hChar (φ : Test U) : (∫ T,cis (T φ)∂K (R x))=charGaussian (M x φ) (greenCov (points D) φ φ) := by
    rw [hQEq]
    apply ambient_shift_char
    intro ψ
    have hGauss := hξG.gaussian.hasGaussianLaw_eval ψ
    have hi := integral_exp_I_mul_of_hasGaussianLaw hGauss (hξG.centered ψ)
    rw [←covariance_self hGauss.aemeasurable,hξG.covariance_eq'] at hi
    have he : (fun T : Fld U=>cis (T ψ))=fun T=>cexp (I*(T ψ:ℂ)) := by funext T;unfold cis;rw [mul_comm]
    change (∫ T : Fld U,cexp (I*(T ψ:ℂ))∂ξ)=_ at hi
    rw [he,hi]
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp [points]
    change -(1/2 : ℂ) * (greenCov (points D) ψ ψ : ℂ) = I * 0 - (greenCov (points D) ψ ψ : ℂ) / 2
    ring
  obtain ⟨hW₀,hP₀,hRN,hProper,W,hW,hWG,⟨MW,hMW,hEval⟩,c,hc0,hct,hSeam⟩ :=
    reverse_seam_law_with_proper hh G hV.2.2.1 hKne hU hUne hm Lw hLw Lp hLp p (τ x.1) he hTK
      hMx hD hξG hQEq hChar
  exact ⟨hW₀,hP₀,hRN,hProper,W,hW,hWG,⟨MW,hMx.1,hMW,hEval⟩,c,hc0,hct,hSeam⟩

end

section
set_option maxHeartbeats 2000000
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 N21_1Pair

/-- Every proper exit prescription supplies reverse seam certificates
for the actual conditional field law at each marked stop. -/
theorem reverse_exit_certificates_clk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U V O : Window} (G : ExitSeamSetup U O (closure (points V)))
    (hV : exitWindow V U) (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {p : Seed} {J : Measure (ExitPair U)} (hJ : ExitPrescriptionClock p m V J)
    {τ : PlaneRay→ℝ} (hτ : exitStop V J τ) (hc : clockStop V τ) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    let H := fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))
    ∃ R : ExitPair U→MarkedHistory,Measurable R ∧ R=ᵐ[J] H ∧
      ∃ K : Kernel MarkedHistory (Fld U),∃ _ : IsMarkovKernel K,Given J R Prod.snd K ∧
        ∀ᵐ x∂J,Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
          Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
          (P'.rnDeriv W'=ᵐ[W'] d) ∧
          ∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist G.A) id (G.planeGlue Lw) ∧
            (∃ MW : PlaneField,x.1.hasBanks p (τ x.1) ∧
              Represents MW (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
              ∀ φ : PlaneTest,W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
            ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ ((K (R x)).map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  obtain ⟨R,hR,hRH,K,hK,hGiven,hCert⟩ := reverse_exit_certificates_with_proper_clk hh G hV hU hUne hm Lw hLw Lp hLp hJ hτ hc
  refine ⟨R,hR,hRH,K,hK,hGiven,?_⟩
  filter_upwards [hCert] with x hx
  exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.2⟩

end

section
set_option maxHeartbeats 3000000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- Reverse an arbitrary proper compact-exit prescription to a genuine
absolute unpinned intensity with the same stopped rays and exact plane
field marginal. -/
theorem reverse_absolute_exit_retained_clk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescriptionClock p m V J) :
    ∃ S : Measure (PlaneRay×PlaneField),AbsoluteExitLawClock p V S ∧
      S.map Prod.snd=(P.prod volume).map (model 1 h) ∧
      Equivalent (S.map Prod.fst) (J.map Prod.fst) ∧
      let W := ((P.prod volume).map (model 1 h)).map (restrictDist G.A)
      let Q := (gffLaw U m).map (restrictDist G.A)
      let d : Fld G.A→ℝ≥0∞ := ((Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y)))∘restrictDist G.Y
      (S.map (fun z=>(z.1,restrictDist G.A z.2))).withDensity (d∘Prod.snd)=
        J.map (fun z=>(z.1,restrictDist G.A z.2)) := by
  letI := hJ.1.1
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hKne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  have hJc := exit_continuous_clk hJ
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  let W₀ := (P.prod volume).map (model 1 h)
  let P₀ := gffLaw U m
  have hm : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_gffLaw hU.1.2 hm
  have hField : J.map Prod.snd=P₀ := proper_field_marginal hm hU.1.2 hJ.1
  let W := W₀.map (restrictDist G.A)
  let Q := P₀.map (restrictDist G.A)
  haveI : SigmaFinite W := sigmaFinite_local_unpinned hh.1.measurable (G.A_nonempty hKne)
  have hWne : (points G.W).Nonempty := (G.A_nonempty hKne).mono G.A_W
  have hEq₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2
    (fun z hz=>G.WU.2 (subset_closure hz)) G.AW.1 G.AW.2 hWne
  have hEq₂ := unpinned_local_equiv G.Wbounded hWne G.AW hh.1
  change Equivalent ((gffLaw U m).map (restrictField G.A)) ((gffLaw G.W (fun _=>0)).map (restrictField G.A)) at hEq₁
  rw [show (restrictField (U:=U) G.A)=restrictDist G.A from funext (restrictField_eq G.A_U),
    show (restrictField (U:=G.W) G.A)=restrictDist G.A from funext (restrictField_eq G.A_W)] at hEq₁
  have hEq : Equivalent Q W := ⟨hEq₁.1.trans hEq₂.2,hEq₂.1.trans hEq₁.2⟩
  let d : Fld G.A→ℝ≥0∞ := ((Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y)))∘restrictDist G.Y
  have hd : Measurable d := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _)
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D=J := by
    have hDE : D∘E=ᵐ[J] id := hJc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : IsProbabilityMeasure B := inferInstance
  let R (z : PlaneCode×Fld U) := (D z).1
  let F (z : PlaneCode×Fld U) := restrictDist G.A (D z).2
  have hR : Measurable R := measurable_fst.comp hD
  have hF : Measurable F := (measurable_restrictDist G.A).comp (measurable_snd.comp hD)
  have hBc : ∀ᵐ z∂B,R z∈planeCont := ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc)
  have hObs : B.map F=Q := by
    change B.map ((restrictDist G.A∘Prod.snd)∘D)=Q
    rw [←Measure.map_map ((measurable_restrictDist G.A).comp measurable_snd) hD,hBD,
      ←Measure.map_map (measurable_restrictDist G.A) measurable_snd,hField]
  have hBRay : B.map R=J.map Prod.fst := by
    change B.map (Prod.fst∘D)=_
    rw [←Measure.map_map measurable_fst hD,hBD]
  have hRayGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hBRay]
    exact ae_map_continuous_ray_sigmaFinite hR.aemeasurable hBc
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ.2.1.mono fun x hx=>hx.1))))
  let τ₀ (e : PlaneRay) := min 0 (e.exitTime V)
  have hτ₀ : exitStop V J τ₀ := ⟨exit_clock_recordStop hRayGeom 0,ae_of_all _ fun _=>min_le_right _ _⟩
  obtain ⟨_,_,_,K₀,_,_,hCert₀⟩ := reverse_exit_certificates_clk hh G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ hτ₀ (Or.inr (Or.inl ⟨0, rfl⟩))
  obtain ⟨x,hx⟩ := hCert₀.exists
  have hLwFull : Given W₀ (restrictDist G.A) id (G.planeGlue Lw) := hx.1
  have hRN : Q.rnDeriv W=ᵐ[W] d := hx.2.2.1
  have hRNQ : Q.rnDeriv W=ᵐ[Q] d := hEq.1.ae_le hRN
  have hRNB : Q.rnDeriv W=ᵐ[B.map F] d := hObs.symm ▸ hRNQ
  have hDensity : (fun x=>(d (F x))⁻¹)=ᵐ[B] (fun x=>(Q.rnDeriv W (F x))⁻¹) :=
    (ae_of_ae_map hF.aemeasurable hRNB).mono fun x hx=>congrArg Inv.inv hx.symm
  let T := B.withDensity ((fun y=>(d y)⁻¹)∘F)
  have hTeq : T=B.withDensity ((fun y=>(Q.rnDeriv W y)⁻¹)∘F) := withDensity_congr_ae hDensity
  obtain ⟨hT,hTEq,hTmap⟩ := reverse_observation_tilt hF (show Equivalent (B.map F) W from hObs.symm ▸ hEq)
  rw [hObs,←hTeq] at hT hTEq hTmap
  letI := hT
  let Jraw := T ⊗ₘ (G.planeGlue Lw).comap F hF
  let I (z : (PlaneCode×Fld U)×PlaneField) : PlaneRay×PlaneField := (R z.1,z.2)
  let S := Jraw.map I
  have hIm : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  have hSfield : S.map Prod.snd=W₀ := by
    rw [Measure.map_map measurable_snd hIm]
    exact given_resample_marginal hF (measurable_restrictDist G.A) (G.planeGlue Lw) hLwFull hTmap
  haveI : SigmaFinite W₀ := sigmaFinite_unpinned_model hh.1.measurable mass_entrancePlaneAnchor
  haveI : SigmaFinite S := by apply SigmaFinite.of_map _ measurable_snd.aemeasurable;rw [hSfield];infer_instance
  have hSfst : Jraw.map Prod.fst=T := Measure.fst_compProd _ _
  haveI : SigmaFinite Jraw := by apply SigmaFinite.of_map _ measurable_fst.aemeasurable;rw [hSfst];infer_instance
  have hSRay : S.map Prod.fst=T.map R := by
    rw [Measure.map_map measurable_fst hIm]
    change Jraw.map (R∘Prod.fst)=_
    rw [←Measure.map_map hR measurable_fst,hSfst]
  have hRayEq : Equivalent (S.map Prod.fst) (J.map Prod.fst) := by
    rw [hSRay,←hBRay]
    exact ⟨hTEq.1.map hR,hTEq.2.map hR⟩
  have hLift {q : ExitPair U→Prop} (hq : ∀ᵐ x∂J,q x) :
      ∀ᵐ z∂Jraw,q (D z.1) := ae_of_ae_map measurable_fst.aemeasurable
        (hSfst.symm ▸ hTEq.1.ae_le (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hq)))
  have hIc : ∀ᵐ z∂Jraw,(I z).1∈planeCont := hLift hJc
  have hSgeo : ∀ᵐ x∂S,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) :=
    ae_map_continuous_pair_sigmaFinite hIm.aemeasurable hIc (hLift hJ.2.1)
  have hRet : ∀ᵐ z∂Jraw,restrictDist G.A z.2=F z.1 :=
    resample_retains_observation hF (measurable_restrictDist G.A) hTmap (G.planeGlue Lw) hLwFull
  let A₀ (z : ExitPair U) := (z.1,restrictDist G.A z.2)
  let A₁ (z : PlaneRay×PlaneField) := (z.1,restrictDist G.A z.2)
  have hA₀ : Measurable A₀ := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hA₁ : Measurable A₁ := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  let Jr := J.map A₀
  have hBr : B.map (fun z=>(R z,F z))=Jr := by
    change B.map (A₀∘D)=_
    rw [←Measure.map_map hA₀ hD,hBD]
  have hSr : S.map A₁=T.map (fun z=>(R z,F z)) := by
    rw [Measure.map_map hA₁ hIm]
    have he : A₁∘I=ᵐ[Jraw] (fun z=>(R z.1,F z.1)) := hRet.mono fun z hz=>by
      change (R z.1,restrictDist G.A z.2)=(R z.1,F z.1)
      exact Prod.ext rfl hz
    rw [Measure.map_congr he]
    change Jraw.map ((fun z=>(R z,F z))∘Prod.fst)=_
    rw [←Measure.map_map (hR.prodMk hF) measurable_fst,hSfst]
  have hSr' : S.map A₁=Jr.withDensity ((fun y=>(d y)⁻¹)∘Prod.snd) := by
    rw [hSr]
    change (B.withDensity (((fun y=>(d y)⁻¹)∘Prod.snd)∘fun z=>(R z,F z))).map (fun z=>(R z,F z))=_
    have hInv : Measurable ((fun y : Fld G.A=>(d y)⁻¹)∘(Prod.snd : PlaneRay×Fld G.A→Fld G.A)) := hd.inv.comp measurable_snd
    rw [map_withDensity_read (P:=B) (hR.prodMk hF) hInv,hBr]
  have hPos : ∀ᵐ y∂Q,d y≠0 := by
    apply hEq.1.ae_le
    filter_upwards [hRN,Measure.rnDeriv_pos' hEq.2] with y hy hz
    rw [←hy]
    exact hz.ne'
  have hTop : ∀ᵐ y∂Q,d y≠∞ := by
    apply hEq.1.ae_le
    filter_upwards [hRN,Measure.rnDeriv_lt_top Q W] with y hy hz
    rw [←hy]
    exact hz.ne
  have hJrQ : Jr.map Prod.snd=Q := by
    rw [show Jr=J.map A₀ from rfl,Measure.map_map measurable_snd hA₀]
    change J.map (restrictDist G.A∘Prod.snd)=_
    rw [←Measure.map_map (measurable_restrictDist G.A) measurable_snd,hField]
  have hJrPos : ∀ᵐ z∂Jr,(d z.2)⁻¹≠0 :=
    ae_of_ae_map measurable_snd.aemeasurable (hJrQ.symm ▸ hTop.mono fun _ hz=>ENNReal.inv_ne_zero.2 hz)
  have hJrTop : ∀ᵐ z∂Jr,(d z.2)⁻¹≠∞ :=
    ae_of_ae_map measurable_snd.aemeasurable (hJrQ.symm ▸ hPos.mono fun _ hz=>ENNReal.inv_ne_top.2 hz)
  have hRecover : (S.map A₁).withDensity (d∘Prod.snd)=Jr := by
    rw [hSr']
    have hInv : Measurable ((fun y : Fld G.A=>(d y)⁻¹)∘(Prod.snd : PlaneRay×Fld G.A→Fld G.A)) := hd.inv.comp measurable_snd
    have he := withDensity_inv_same hInv hJrPos hJrTop
    change (Jr.withDensity ((fun y=>(d y)⁻¹)∘Prod.snd)).withDensity (fun z=>(d z.2))=Jr
    simpa only [Function.comp_apply,inv_inv] using he
  refine ⟨S,⟨inferInstance,hSgeo,?_⟩,hSfield,hRayEq,hRecover⟩
  intro τ hc hτ hbound
  have hRayBound : ∀ᵐ e∂S.map Prod.fst,τ e≤e.exitTime V := by
    rw [Measure.map_map measurable_fst hIm]
    exact ae_map_continuous_ray_sigmaFinite (hR.comp measurable_fst).aemeasurable hIc
      (ae_of_ae_map hIm.aemeasurable hbound)
  have hJbound : ∀ᵐ x∂J,τ x.1≤x.1.exitTime V :=
    ae_of_ae_map measurable_fst.aemeasurable (hRayEq.2.ae_le hRayBound)
  obtain ⟨H,hH,hHR,K,hK,hGiven,hCert⟩ := reverse_exit_certificates_clk hh G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ
    ⟨recordStop_mono_ac hRayEq.2 hτ,hJbound⟩ hc
  letI := hK
  have hGivenB := given_sigmaFinite_pull hD hH measurable_snd K (hBD.symm ▸ hGiven)
  let K' := K.map (restrictDist G.A)
  letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ (measurable_restrictDist G.A)
  have hGivenB' := N20_0.given_kernel_congr
    (N29_2.given_comp_output hGivenB (measurable_restrictDist G.A))
    (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_restrictDist G.A) z).symm)
  have hHR' : H=ᵐ[B.map D] (fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))) := hBD.symm ▸ hHR
  have hObsH : H∘D=ᵐ[B] fun x=>(τ (R x),(R x).absolute (τ (R x))) :=
    ae_of_ae_map hD.aemeasurable hHR'
  have hPath : ∀ᵐ x∂B,∃ W₁ : Measure PlaneField,IsProbabilityMeasure W₁ ∧
      Given W₁ (restrictDist G.A) id (G.planeGlue Lw) ∧
      (∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧ Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
        ∀ φ : PlaneTest,W₁.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K' ((H∘D) x)).withDensity (fun y=>(d y)⁻¹)=c • W₁.map (restrictDist G.A) := by
    filter_upwards [ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hCert)] with x hx
    obtain ⟨_,_,_,W₁,hW₁,hL₁,hM,c,hc0,hct,hSeam⟩ := hx
    exact ⟨W₁,hW₁,hL₁,hM,c,hc0,hct,by
      rw [show K'=K.map (restrictDist G.A) from rfl,Kernel.map_apply _ (measurable_restrictDist G.A)]
      exact hSeam⟩
  exact reverse_exit_given_of_seam hR hBc hF (hH.comp hD) hGivenB' (G.planeGlue Lw) hd.inv hObsH hPath hT inferInstance hτ.1

end

section
set_option maxHeartbeats 1800000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- The exact conditional exterior law at the terminal marked record
reconstructs the full proper exit law from its retained ray-field law. -/
theorem proper_retained_reconstruct_clk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {J : Measure (ExitPair U)} (hJ : ExitPrescriptionClock p m V J) :
    J=((J.map (fun z=>(z.1,restrictDist G.A z.2))) ⊗ₘ
      (G.properGlue Lp).comap Prod.snd measurable_snd).map (fun z : (PlaneRay×Fld G.A)×Fld U=>(z.1.1,z.2)) := by
  letI := hJ.1.1
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hJc := exit_continuous_clk hJ
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D=J := by
    have hDE : D∘E=ᵐ[J] id := hJc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : IsProbabilityMeasure B := inferInstance
  have hRay : B.map (Prod.fst∘D)=J.map Prod.fst := by rw [←Measure.map_map measurable_fst hD,hBD]
  have hGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hRay]
    exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc))
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ.2.1.mono fun x hx=>hx.1))))
  let τ (e : PlaneRay) := e.exitTime V
  have hτ : exitStop V J τ := ⟨exit_time_recordStop hGeom,ae_of_all _ fun _=>le_rfl⟩
  obtain ⟨R,hR,hRH,K,hK,hGiven,hCert⟩ := reverse_exit_certificates_with_proper_clk hh G hV hU.1.2 hUne
    hU.2.2.2.2 Lw hLw Lp hLp hJ hτ (Or.inl rfl)
  letI := hK
  have hL : ∀ᵐ x∂J,Given (K (R x)) (restrictDist G.A) id (G.properGlue Lp) :=
    hCert.mono fun _ hx=>hx.2.2.2.1
  have hJoint := nested_given_exterior_source hR measurable_snd K hGiven
    (measurable_restrictDist G.A) measurable_id (G.properGlue Lp) hL
  have hRray : ∀ᵐ x∂J,(R x).2=x.1 := by
    filter_upwards [hRH,hJ.2.1] with x hx hg
    rw [hx]
    exact hg.1.2.2
  let A (z : ExitPair U) := (z.1,restrictDist G.A z.2)
  let Ar (z : ExitPair U) := (R z,restrictDist G.A z.2)
  let Jr := J.map A
  have hA : Measurable A := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hAr : Measurable Ar := hR.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  let I (z : (PlaneRay×Fld G.A)×Fld U) : ExitPair U := (z.1.1,z.2)
  let Ir (z : (MarkedHistory×Fld G.A)×Fld U) : ExitPair U := (z.1.1.2,z.2)
  have hI : Measurable I := measurable_fst.fst.prodMk measurable_snd
  have hIr : Measurable Ir := measurable_fst.fst.snd.prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hI]
  change (∫⁻ x,f x∂J)=∫⁻ z,(f∘I) z∂Jr ⊗ₘ (G.properGlue Lp).comap Prod.snd measurable_snd
  rw [Measure.lintegral_compProd (hf.comp hI)]
  let g (z : PlaneRay×Fld G.A) := ∫⁻ u,f (z.1,u)∂G.properGlue Lp z.2
  have hg : Measurable g := Measurable.lintegral_kernel_prod_right'
    (κ:=(G.properGlue Lp).comap Prod.snd measurable_snd) (hf.comp hI)
  change (∫⁻ x,f x∂J)=∫⁻ x,g x∂Jr
  rw [lintegral_map hg hA]
  have hRead : Ir∘(fun x : ExitPair U=>((R x,restrictDist G.A x.2),id x.2))=ᵐ[J] id :=
    hRray.mono fun x hx=>by change ((R x).2,x.2)=x;exact Prod.ext hx rfl
  have hMap : (J.map (fun x : ExitPair U=>((R x,restrictDist G.A x.2),id x.2))).map Ir = J := by
    exact (Measure.map_map hIr (hAr.prodMk measurable_snd)).trans
      ((Measure.map_congr hRead).trans Measure.map_id)
  conv_lhs => rw [←hMap,lintegral_map hf hIr,hJoint]
  change (∫⁻ z,(f∘Ir) z∂(J.map Ar) ⊗ₘ (G.properGlue Lp).comap Prod.snd measurable_snd) = _
  rw [Measure.lintegral_compProd (hf.comp hIr)]
  change (∫⁻ z,∫⁻ u,f (z.1.2,u)∂G.properGlue Lp z.2∂J.map Ar)=_
  have he : Measurable (fun z : MarkedHistory×Fld G.A=>g (z.1.2,z.2)) :=
    hg.comp (measurable_fst.snd.prodMk measurable_snd)
  change (∫⁻ z,g (z.1.2,z.2)∂J.map Ar)=_
  rw [lintegral_map he hAr]
  apply lintegral_congr_ae
  filter_upwards [hRray] with x hx
  change g ((R x).2,restrictDist G.A x.2)=g (x.1,restrictDist G.A x.2)
  rw [hx]

end

end IGBlueprint.PrintedIV
