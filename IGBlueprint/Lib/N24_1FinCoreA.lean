import InteractingSLE.Spec.Sec5.Aux61FibKTilt
import InteractingSLE.Spec.Sec5.Aux61R45Converse
import InteractingSLE.Spec.Sec5.Aux61R2Clock
import InteractingSLE.Spec.Restart.FlowStopIdentCMIConvWTilt
import InteractingSLE.Spec.Restart.Aux54Kernel
import InteractingSLE.Spec.Supplement.OrdModelFrz
import InteractingSLE.Spec.Sec7.PocketCouplingMean

/-!
# Node 24.1: the converse for a general finite word with a compactly cut mean

`ExitFibre`: a driver `W` frozen at an announced clock `e`, a field which is a zero-boundary Gaussian
field plus the mean `u₀ + F` for a Cameron--Martin cutoff `F`, whose kernels at the dyadic times
before the clock are the Gaussian kernels `meanF`. Under an equivalent law (the Cameron--Martin tilt
which removes `F`), the pair is, on an independent Brownian enlargement, a coupling of the reference
word stopped at `e` (`ExitFibre.exists_stoppedHullCoupling`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_1Fin

open QuantumZipper (H fwdHull)
open LQGMetric (TestOn DistOn IsZeroBoundaryGFF)
open InteractingSLE.LocalExt (cfVal)
open InteractingSLE.Restart InteractingSLE.Restart.DomainMarkov
open InteractingSLE.Restart.FlowStopIdentCMI (CMCut)
open SupercriticalConformalCovariance.GM24 (smoothDist)
open InteractingSLE.Sec5
open InteractingSLE.Sec5.Aux61Win (meanF IsCutoffOn)
open InteractingSLE.Sec5.Aux61Act (shiftField)
open InteractingSLE.Sec7.PocketTraversal

/-- The data of the converse. -/
structure ExitFibre (S : Type) [mS : MeasurableSpace S] {nL nR : ℕ} (xL : Fin nL → ℝ)
    (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) where
  P : Measure S
  prob : IsProbabilityMeasure P
  κ : ℝ
  κ_pos : 0 < κ
  ordered : IsOrderedForceWord xL xR
  W : ℝ≥0 → S → ℝ
  zero : ∀ ω, W 0 ω = 0
  continuous : ∀ ω, Continuous (W · ω)
  e : S → ℝ≥0∞
  frozen : ∀ ω (t : ℝ≥0), e ω ≤ t → W t ω = W (e ω).toNNReal ω
  killed : IsMeasurableKilledDriving W (geomLW W fun _ => xL) (geomRW W fun _ => xR) e
  T : ℕ → S → ℝ≥0
  announcing : Coupling.IsAnnouncingSeq (drivingFiltration P killed) P e T
  threshold : ∀ᵐ ω ∂P, e ω ≤ MartChar.thresholdTime ρL ρR (W · ω)
    (fun i t => geomLW W (fun _ => xL) i t ω) (fun j t => geomRW W (fun _ => xR) j t ω)
  F : CMCut
  N : Set ℂ
  O₀ : Set ℝ
  cut : IsCutoffOn F F.f N O₀
  bound : ∃ C : ℝ, ∀ z, |F.f z| ≤ C
  buffer : Set ℂ
  buffer_open : IsOpen buffer
  zero_mem : (0 : ℂ) ∈ buffer
  buffer_sub : buffer ⊆ N
  hull_buffer : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < e ω →
    closure (fwdHull (Ito.rpath (W · ω)) t) ⊆ buffer
  field0 : S → DistOn upperHalfPlaneOpens
  gff : IsZeroBoundaryGFF upperHalfPlaneOpens field0 P
  u0 : ℂ → ℝ
  u0_ext : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR) (forceJumpSet xL xR) u0
  field : S → DistOn upperHalfPlaneOpens
  field_eq : ∀ ω φ, field ω φ = field0 ω φ + ∫ z, (u0 z + F.f z) * φ z
  𝓜 : ℝ≥0 → MeasurableSpace S
  𝓜_le : ∀ t, 𝓜 t ≤ mS
  raw_le : ∀ t, Ito.nullAugmented (killedDrivingFiltration killed) P t ≤ 𝓜 t
  rawKernel : ∀ n k : ℕ, ∀ ψ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
      ((dyT n k : ℝ≥0) : ℝ≥0∞) < e ω →
      Disjoint (tsupport ψ) (fwdHull (Ito.rpath (W · ω)) (dyT n k : ℝ≥0)) →
      P[fun ω' => Complex.exp (Complex.I * (field ω' ψ : ℂ)) | 𝓜 (dyT n k)] ω =
        cfVal (∫ z, meanF κ (bheProc κ ρL ρR W (geomLW W fun _ => xL) (geomRW W fun _ => xR) ω (dyT n k))
            F.f F (Ito.rpath (W · ω)) (dyT n k : ℝ≥0) z * ψ z)
          (loewnerGreenEnergy (Ito.rpath (W · ω)) (dyT n k : ℝ≥0) ψ)
  members : HasRatMembers P (killedDrivingFiltration killed) W e field0

namespace ExitFibre

variable {S : Type} [mS : MeasurableSpace S] {nL nR : ℕ} {xL : Fin nL → ℝ}
  {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (D : ExitFibre S xL xR ρL ρR)

instance : IsProbabilityMeasure D.P := D.prob

theorem measurable_field0 : Measurable D.field0 := D.gff.measurable

theorem continuousOn_u0 : ContinuousOn D.u0 H := fun z hz =>
  ((D.u0_ext.1 z hz).1.continuousAt).continuousWithinAt

theorem continuousOn_F : ContinuousOn D.F.f H := D.F.smooth.continuous.continuousOn

/-- The mean of the field at time `0`. -/
def mean0 (z : ℂ) : ℝ := D.u0 z + D.F.f z

theorem continuousOn_mean0 : ContinuousOn D.mean0 H := D.continuousOn_u0.add D.continuousOn_F

theorem field_eq' (ω : S) : D.field ω = D.field0 ω + smoothDist upperHalfPlaneOpens D.mean0 := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [D.field_eq]
  have e : smoothDist upperHalfPlaneOpens D.mean0 φ = ∫ z, D.mean0 z * φ z := by
    rw [SupercriticalConformalCovariance.GM24.smoothDist_apply D.continuousOn_mean0]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  show _ = D.field0 ω φ + smoothDist upperHalfPlaneOpens D.mean0 φ
  rw [e]; rfl

theorem measurable_field : Measurable D.field := by
  have e : D.field = fun ω => D.field0 ω + smoothDist upperHalfPlaneOpens D.mean0 :=
    funext D.field_eq'
  rw [e]
  exact (Coupling.measurable_add_distOnConst _).comp D.measurable_field0

theorem isZBGFFProcess :
    LQGMetric.IsZBGFFProcess upperHalfPlaneOpens (fun φ ω => D.field ω φ - ∫ z, D.mean0 z * φ z) D.P := by
  have e : (fun φ ω => D.field ω φ - ∫ z, D.mean0 z * φ z) = fun φ ω => D.field0 ω φ := by
    funext φ ω
    rw [D.field_eq]
    exact add_sub_cancel_right _ _
  rw [e]
  exact D.gff.2

theorem exists_tilt : ∃ Λ : S → ℝ, Measurable Λ ∧
    (∀ᵐ ω ∂D.P, Tendsto (fun n => D.field0 ω (D.F.neg.testSeq n)) atTop (𝓝 (Λ ω))) ∧
    Integrable (fun ω => Real.exp (-Λ ω)) D.P := by
  refine Aux61Act.exists_tiltΛ D.measurable_field0 (m0 := fun _ => 0) continuousOn_const ?_ D.F.neg
    (C := 0) fun z _ => by simp
  have e : (fun φ ω => D.field0 ω φ - ∫ z, (fun _ : ℂ => (0 : ℝ)) z * (φ : TestOn upperHalfPlaneOpens) z) =
      fun φ ω => D.field0 ω φ := by
    funext φ ω
    simp
  rw [e]
  exact D.gff.2

/-- The pairing limit of the centred field. -/
def Λ : S → ℝ := D.exists_tilt.choose

theorem measurable_Λ : Measurable D.Λ := D.exists_tilt.choose_spec.1

theorem ae_tendsto_Λ : ∀ᵐ ω ∂D.P, Tendsto (fun n => D.field0 ω (D.F.neg.testSeq n)) atTop (𝓝 (D.Λ ω)) :=
  D.exists_tilt.choose_spec.2.1

theorem integrable_exp_neg_Λ : Integrable (fun ω => Real.exp (-D.Λ ω)) D.P := D.exists_tilt.choose_spec.2.2

theorem integral_exp_neg_Λ_pos : 0 < ∫ ω, Real.exp (-D.Λ ω) ∂D.P := by
  refine (integral_pos_iff_support_of_nonneg (fun ω => (Real.exp_pos _).le) D.integrable_exp_neg_Λ).2 ?_
  have hs : Function.support (fun ω => Real.exp (-D.Λ ω)) = univ :=
    eq_univ_of_forall fun ω => (Real.exp_pos _).ne'
  rw [hs, measure_univ]
  exact one_pos

/-- The normalizing constant. -/
def kc : ℝ := (∫ ω, Real.exp (-D.Λ ω) ∂D.P)⁻¹

theorem kc_pos : 0 < D.kc := inv_pos.2 D.integral_exp_neg_Λ_pos

/-- **The tilted law**. -/
def tilt : Measure S := D.P.withDensity fun ω => ENNReal.ofReal (D.kc * Real.exp (-D.Λ ω))

instance isProbabilityMeasure_tilt : IsProbabilityMeasure D.tilt := by
  constructor
  have hint := D.integrable_exp_neg_Λ
  have hpos := D.integral_exp_neg_Λ_pos
  change (D.P.withDensity fun ω => ENNReal.ofReal ((∫ ω, Real.exp (-D.Λ ω) ∂D.P)⁻¹ *
    Real.exp (-D.Λ ω))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun ω => mul_nonneg (inv_pos.2 hpos).le (Real.exp_pos _).le),
    integral_const_mul, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

theorem tilt_ac : D.tilt ≪ D.P := withDensity_absolutelyContinuous _ _

theorem ac_tilt : D.P ≪ D.tilt :=
  Restart.FlowStopIdentCMI.absolutelyContinuous_withDensity_exp D.measurable_Λ D.kc_pos

/-- The limit of the pairings of the mean with the approximating sources. -/
theorem exists_cst : ∃ c : ℝ, ∀ᵐ ω ∂D.P,
    Tendsto (fun n => D.field ω (D.F.neg.testSeq n)) atTop (𝓝 (D.Λ ω + c)) := by
  obtain ⟨Cu, hCu⟩ := D.u0_ext.2.1
  obtain ⟨C, hC⟩ := D.bound
  obtain ⟨Λ', -, h', -⟩ := Aux61Act.exists_tiltΛ D.measurable_field D.continuousOn_mean0
    D.isZBGFFProcess D.F.neg (C := Cu + C) fun z hz => by
      have hz' : D.F.src z ≠ 0 := fun h0 => hz (by rw [CMCut.src_neg, h0, neg_zero])
      exact (abs_add_le _ _).trans (add_le_add (hCu z (D.F.mem_of_src_ne_zero hz').1) (hC z))
  -- the difference of the two sequences is deterministic, so it converges to a constant
  have hd : ∀ ω, (fun n => ∫ z, D.mean0 z * D.F.neg.testSeq n z) =
      fun n => D.field ω (D.F.neg.testSeq n) - D.field0 ω (D.F.neg.testSeq n) := fun ω => by
    funext n
    rw [D.field_eq]
    exact (add_sub_cancel_left _ _).symm
  obtain ⟨ω₀, h1, h2⟩ := (h'.and D.ae_tendsto_Λ).exists
  have h3 : Tendsto (fun n => ∫ z, D.mean0 z * D.F.neg.testSeq n z) atTop (𝓝 (Λ' ω₀ - D.Λ ω₀)) := by
    rw [hd ω₀]; exact h1.sub h2
  refine ⟨Λ' ω₀ - D.Λ ω₀, D.ae_tendsto_Λ.mono fun ω hω => ?_⟩
  have := hω.add h3
  refine this.congr fun n => ?_
  rw [D.field_eq]; rfl

/-- The limit constant. -/
def cst : ℝ := D.exists_cst.choose

theorem tilt_eq : D.tilt = D.P.withDensity fun ω =>
    ENNReal.ofReal (D.kc * Real.exp D.cst * Real.exp (-(D.Λ ω + D.cst))) := by
  unfold tilt
  congr 1
  funext ω
  rw [mul_assoc, ← Real.exp_add]
  congr 3
  ring

theorem shift_self : shiftField D.field D.F.f D.F = D.field := by
  funext ω
  refine DFunLike.ext _ _ fun φ => ?_
  have e : smoothDist upperHalfPlaneOpens (fun z => D.F.f z - D.F.f z) φ = 0 := by
    have h0 : (fun z => D.F.f z - D.F.f z) = fun _ : ℂ => (0 : ℝ) := funext fun z => sub_self _
    rw [h0, SupercriticalConformalCovariance.GM24.smoothDist_apply continuousOn_const]
    simp
  show D.field ω φ + smoothDist upperHalfPlaneOpens (fun z => D.F.f z - D.F.f z) φ = _
  rw [e, add_zero]

/-! ### The reference processes -/

/-- The left marks. -/
def VL : Fin nL → ℝ≥0 → S → ℝ := geomLW D.W fun _ => xL
/-- The right marks. -/
def VR : Fin nR → ℝ≥0 → S → ℝ := geomRW D.W fun _ => xR
/-- The reference extension. -/
def ucf : S → ℝ≥0 → ℂ → ℝ := bheProc D.κ ρL ρR D.W D.VL D.VR

theorem ucf_ext (ω : S) (t : ℝ≥0) : IsBoundedHarmonicExtension
    (forceBoundaryData D.κ ρL ρR (fun i => D.VL i t ω - D.W t ω) (fun j => D.VR j t ω - D.W t ω))
    (forceJumpSet (fun i => D.VL i t ω - D.W t ω) (fun j => D.VR j t ω - D.W t ω)) (D.ucf ω t) :=
  isBoundedHarmonicExtension_bheProc ω t

theorem isForceReg (ω : S) : Aux79.IsForceReg D.W D.VL D.VR D.e ω :=
  ⟨D.zero ω, (D.continuous ω).continuousOn,
    fun i => (isForcePath_geomLW D.continuous _ ω i).1.continuousOn,
    fun j => (isForcePath_geomRW D.continuous _ ω j).1.continuousOn,
    fun t _ => ⟨fun i => geomLW_le D.continuous _ ω t i, fun j => le_geomRW D.continuous _ ω t j⟩⟩

theorem measurableSet_lt_e (t : ℝ≥0) : MeasurableSet[D.𝓜 t] {ω | (t : ℝ≥0∞) < D.e ω} := by
  refine D.raw_le t _ (Ito.le_nullAugmented _ _ t _ ?_)
  refine MeasurableSpace.measurableSet_generateFrom ⟨t, le_rfl, univ, MeasurableSet.univ, ?_⟩
  ext ω
  simp

theorem ae_e_pos : ∀ᵐ ω ∂D.P, 0 < D.e ω :=
  (D.announcing.2.2.1 0).mono fun _ h => lt_of_le_of_lt bot_le h

/-- **The dyadic protected kernel under the tilt.** -/
theorem isDyadicSampled_tilt : IsDyadicSampled D.κ D.W D.ucf D.tilt D.killed D.field := by
  intro ψ n k A hA hAav
  set q : ℝ≥0 := dyT n k with hqdef
  have hA𝓜 : MeasurableSet[D.𝓜 q] A := by
    refine D.raw_le q _ ?_
    rw [Ito.nullAugmented_apply] at hA ⊢
    rwa [Aux61FibK.nullSets_congr D.ac_tilt D.tilt_ac]
  obtain ⟨C, hC⟩ := D.bound
  have hKb : ∀ᵐ ω ∂D.P, ω ∈ {ω | (q : ℝ≥0∞) < D.e ω} →
      closure (fwdHull (Ito.rpath (D.W · ω)) ((fun _ => q) ω)) ⊆ D.buffer :=
    D.hull_buffer.mono fun ω h hω => h q hω
  have e := Aux61FibK.setIntegral_tilt_eq_of_restrict (m := D.𝓜 q) (P := D.P) (t := fun _ => q)
    (u := fun ω => D.ucf ω q) (Cq := C) (D.𝓜_le q) D.measurable_field D.continuousOn_F D.cut
    (fun z _ => hC z) D.buffer_open
    D.zero_mem D.buffer_sub D.zero D.continuous (D.measurableSet_lt_e q) hKb
    (fun ω => (D.ucf_ext ω q).1) (fun ω => (D.ucf_ext ω q).2.1) (D.rawKernel n k)
    (D.measurable_Λ.add_const D.cst) D.exists_cst.choose_spec
    (by
      have := D.integrable_exp_neg_Λ.mul_const (Real.exp (-D.cst))
      refine this.congr (ae_of_all _ fun ω => ?_)
      show Real.exp (-D.Λ ω) * Real.exp (-D.cst) = Real.exp (-(D.Λ ω + D.cst))
      rw [← Real.exp_add]; congr 1; ring)
    (mul_pos D.kc_pos (Real.exp_pos D.cst)) ψ hA𝓜 (fun ω hω => (hAav hω).1) (fun ω hω => (hAav hω).2)
  rw [D.shift_self, ← D.tilt_eq] at e
  simp only [Aux61Act.cfAt_one_eq_cfVal]
  exact e

end ExitFibre

end IGBlueprint.Lib.N24_1Fin
