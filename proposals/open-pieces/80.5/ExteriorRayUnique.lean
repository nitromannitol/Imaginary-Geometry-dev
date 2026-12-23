import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N22_1PlaneTwistReaders
import IGBlueprint.Lib.N22_1CommonPlaneTwistRead
import IGBlueprint.Lib.N22_1FieldBracketMartingales
import IGBlueprint.Lib.N22_1AbsoluteModeProcesses
import IGBlueprint.Lib.N22_1AbsoluteSampleCode
import IGBlueprint.Lib.N22_1AbsoluteCompletedRayLaw
import IGBlueprint.Lib.N22_1AbsoluteSlabKernel
import IGBlueprint.Lib.N22_1AbsoluteSlabExpCompletion
import IGBlueprint.Lib.N22_1CompletedCenterRestartSlab
import IGBlueprint.Lib.N22_1CompletedCenterRestart
import IGBlueprint.Lib.N22_1AbsoluteCompletedCenterCut
import IGBlueprint.Lib.N22_1AbsoluteRayUniquenessPassive
import IGBlueprint.Lib.N22_1AbsoluteCompletedGapRead
import IGBlueprint.Lib.N22_1AbsoluteExitFuture
import IGBlueprint.Lib.N22_1AbsoluteCompletedGap
import IGBlueprint.Lib.N22_1AbsoluteCompletedRestartData
import IGBlueprint.Lib.N22_1AbsoluteSlabForce
import IGBlueprint.Lib.N22_1AbsoluteForce
import IGBlueprint.Lib.N22_1AbsoluteRayUniquenessActive
import IGBlueprint.Lib.N22_1AbsoluteRayUniqueness
import IGBlueprint.Lib.N22_1AbsoluteSlabMeanZero
import IGBlueprint.Lib.N22_1CanonicalMarkedClock
import IGBlueprint.Lib.N22_1SlabMeanProcessData
import IGBlueprint.Lib.N22_1AbsoluteSlabCharComparison
import IGBlueprint.Lib.N22_1StoppedModePhysical
import IGBlueprint.Lib.N22_1AbsoluteCenterEvalData
import IGBlueprint.Lib.N22_1CenterObservation
import IGBlueprint.Lib.N21_3FirstMode
import IGBlueprint.Lib.N21_3Fixed
import IGBlueprint.Lib.N22_1UniformEarlyCuts
import IGBlueprint.Lib.N22_1AbsoluteCenterMarginal
import IGBlueprint.Lib.N22_1SlabCharExhaustion
import IGBlueprint.Lib.N22_1EarlyMeanAgreement
import IGBlueprint.Lib.N22_1JointEqFromPuncturedChar
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1FieldChar
import IGBlueprint.Lib.N22_1CutCore

/-!
`ExteriorRayUnique` of node 80.5: the uniqueness of node 22.1 for the path, when one of the two laws is
only known in the exterior form.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical

/-! ## The statement, word for word -/

namespace IGBlueprint.Root80_5
open IGBlueprint IGBlueprint.Lib

/-- `GreenGiven` with the tests restricted to a part `E` of the plane, which may be random. -/
def GreenGivenOn {Ω : Type} [mΩ : MeasurableSpace Ω] {U : Window} (P : Measure Ω)
    (G : MeasurableSpace Ω) (h M : Ω → Fld U) (A E : Ω → Set ℂ) : Prop :=
  letI := mΩ
  AEMeasurable M P ∧ (∀ B : Set (Fld U), MeasurableSet B → Known P G (M ⁻¹' B)) ∧
  ∀ φ : Test U, ∀ᵐ ω ∂P, tsupport φ ⊆ E ω →
    condExp G P (fun ω => cis (h ω φ)) ω = charGaussian (M ω φ) (greenCov (A ω) φ φ)

/-- `ExitPrescription`, word for word, except that the Gaussian clause at a record stop is asked only
for tests supported in the exterior of the trace (the unbounded component of its complement). -/
def ExteriorPrescription (p : Seed) {U : Window} (m : ℂ → ℝ) (V : Window)
    (J : Measure (ExitPair U)) : Prop :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V;
             x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ, exitStop V J τ →
    let H := fun x : ExitPair U => (τ x.1,x.1.absolute (τ x.1))
    ∃ M : ExitPair U → Fld U,
      (∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x)) ∧
      GreenGivenOn J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))
        (fun x => x.1.exterior (τ x.1))

/-- The exterior form is weaker, so what follows is not vacuous: every exit law of 22.1 has it. -/
theorem exterior_of_exit (p : Seed) {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    (h : ExitPrescription p m V J) : ExteriorPrescription p m V J := by
  refine ⟨h.1, h.2.1, fun τ hτ => ?_⟩
  obtain ⟨M, hM, hG⟩ := h.2.2 τ hτ
  exact ⟨M, hM, hG.1, hG.2.1, fun φ => (hG.2.2 φ).mono fun ω hω _ => hω⟩

/-- The path of a ray at the rational times. -/
def rayQ (e : PlaneRay) : ℚ → ℂ := fun r => e.η r

def ExteriorRayUnique : Prop :=
  ∀ p : Seed, p.good → ∀ (U V : Window) (m : ℂ → ℝ), properData U m → exitWindow V U →
    (∃ K : Set ℂ, IsCompact K ∧ closure (points V) ⊆ K ∧ K ⊆ points U ∧ IsConnected Kᶜ) →
    ∀ J J₀ : Measure (ExitPair U), ExteriorPrescription p m V J → ExitPrescription p m V J₀ →
      J.map (fun y => rayQ y.1) = J₀.map (fun y => rayQ y.1)

end IGBlueprint.Root80_5

/-! ## The parts -/

namespace IGBlueprint.Lib.N22_1.Ext
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2
open IGBlueprint.Root80_5

/-- `AbsoluteExitLaw` with the field asked about only on tests supported in a fixed set `W` away
from the paths. -/
def AbsoluteExtLaw (W : Set ℂ) (p : Seed) (V : Window) (J : Measure (PlaneRay×PlaneField)) : Prop :=
  SigmaFinite J ∧
  (∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
    (p.ρ=0→x.1.passiveTo (x.1.exitTime V))) ∧
  ∀ τ : PlaneRay→ℝ,RecordStop (J.map Prod.fst) PlaneRay.absolute τ →
    (∀ᵐ x∂J,τ x.1≤x.1.exitTime V) →
    let R := markedObservation τ
    SigmaFinite (J.map R) ∧
    ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,
    ∃ M : MarkedHistory→PlaneField,Measurable M ∧ Given J R Prod.snd K ∧
      (∀ φ : PlaneTest,tsupport φ⊆W→∀ᵐ x∂J,(K (R x)).map (fun g=>g φ)=gaussianReal (M (R x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (R x)) W (x.1.mean p (τ x.1))

/-- PART `TransferExt`: an exterior local law becomes an absolute one, keeping the path together with
the field on the collar `G.Y`, up to a density which does not depend on the law. -/
def TransferExt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField},
    IsNormalizedWPGFF h P → ∀ {p : Seed} {U V : Window} {m : ℂ→ℝ}, properData U m → exitWindow V U →
    ∀ {K : Set ℂ}, IsCompact K → closure (points V) ⊆ K → K ⊆ points U → IsPreconnected Kᶜ →
    ∀ G : ExitSeamSetup U U K, ∃ d : Fld G.Y→ℝ≥0∞, Measurable d ∧
      ∀ J : Measure (ExitPair U), ExteriorPrescription p m V J →
        ∃ S : Measure (PlaneRay×PlaneField), AbsoluteExtLaw (cthickening (4*G.r) K)ᶜ p V S ∧
          S.map Prod.snd=(P.prod volume).map (model 1 h) ∧
          (S.map (fun z=>(z.1,restrictDist G.Y z.2))).withDensity (d∘Prod.snd)=
            J.map (fun z=>(z.1,restrictDist G.Y z.2))

/-- PART `UniqueExt`: two absolute exterior laws with the field marginal of the plane agree on the
path together with the field on any window inside `W`. -/
def UniqueExt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField},
    IsWholePlaneGFF h P → ∀ {p : Seed}, p.good → ∀ {U V : Window}, exitWindow V U →
    ∀ (W : Set ℂ), (∃ R : ℝ, {z : ℂ | R<‖z‖}⊆W) →
    ∀ J J' : Measure (PlaneRay×PlaneField), AbsoluteExtLaw W p V J → AbsoluteExtLaw W p V J' →
    J.map Prod.snd=(P.prod volume).map (model 1 h) →
    J'.map Prod.snd=(P.prod volume).map (model 1 h) →
    ∀ Y : Window, points Y⊆W → (0:ℂ)∉points Y →
      J.map (fun z=>(z.1,restrictDist Y z.2))=J'.map (fun z=>(z.1,restrictDist Y z.2))

end IGBlueprint.Lib.N22_1.Ext

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem ts_add {Θ : Set ℂ} (φ ψ : PlaneTest) (h1 : tsupport φ⊆Θ) (h2 : tsupport ψ⊆Θ) :
    tsupport (φ+ψ : PlaneTest)⊆Θ := by
  change tsupport (fun z=>φ z+ψ z)⊆Θ
  refine (closure_mono (Function.support_add _ _)).trans ?_
  rw [closure_union]
  exact union_subset h1 h2

theorem ts_smul {Θ : Set ℂ} (c : ℝ) (φ : PlaneTest) (h : tsupport φ⊆Θ) :
    tsupport (c • φ : PlaneTest)⊆Θ := by
  refine (closure_mono fun z hz=>?_).trans h
  intro h0
  exact hz (by change c*φ z=0; rw [h0,mul_zero])

/-- A test near the puncture is read, after inversion, far outside. -/
theorem planeTest_sub {Θ : Set ℂ} {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)]
    (hδB : δ<B⁻¹) (ψ : TestOn puncPlane) (hsupp : ∀ z,δ<‖z‖→ψ z=0) :
    tsupport (planeTest ψ)⊆Θ := by
  refine (tsupport_invPush ψ).trans ?_
  rintro _ ⟨z,hz,rfl⟩
  have hzδ : z∈closedBall (0:ℂ) δ :=
    tsupport_subset_closedBall (z:=0) (fun x hx=>hsupp x (by rwa [sub_zero] at hx)) hz
  rw [mem_closedBall_zero_iff] at hzδ
  have hz0 : z≠0 := ψ.tsupport_subset hz
  refine (Fact.out : ∀ w : ℂ,B<‖w‖→w∈Θ) _ ?_
  rw [norm_inv]
  exact (lt_inv_comm₀ hB (norm_pos_iff.2 hz0)).2 (hzδ.trans_lt hδB)

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem kernel_evalCov_ext {Θ : Set ℂ} {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {A : Ω→H} (K : Kernel H PlaneField)
    (M : H→PlaneField) (V : Ω→Window)
    (hV : ∀ᵐ x∂P,ZBAdmissible (V x) ∧ (points (V x)).Nonempty)
    (hChar : ∀ ζ : PlaneTest,tsupport ζ⊆Θ→∀ᵐ x∂P,(K (A x)).map (fun g=>g ζ)=
      gaussianReal (M (A x) ζ) (greenCov (points (V x)) ζ ζ).toNNReal)
    (φ ψ : PlaneTest) (hφΘ : tsupport φ⊆Θ) (hψΘ : tsupport ψ⊆Θ) :
    ∀ᵐ x∂P,kernelEvalCov K M φ ψ (A x)=greenCov (points (V x)) φ ψ := by
  filter_upwards [hV,hChar φ hφΘ,hChar ψ hψΘ,hChar (φ+ψ) (ts_add φ ψ hφΘ hψΘ)] with x hx hφ hψ hsum
  have hPos (ζ : PlaneTest) : 0≤greenCov (points (V x)) ζ ζ := by
    rw [plane_ambient_cov_eq_inner hx.1]
    exact real_inner_self_nonneg
  unfold kernelEvalCov
  rw [kernelEvalVar_eq _ _ _ (hPos _) hsum,kernelEvalVar_eq _ _ _ (hPos _) hφ,
    kernelEvalVar_eq _ _ _ (hPos _) hψ]
  have h := plane_cov_linear_combination hx.1 hx.2 φ ψ 1 1
  simp only [one_smul,one_pow,one_mul,mul_one] at h
  rw [h]
  ring

theorem twisted_ext {Θ : Set ℂ} {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→H} (hA : Measurable A)
    {F : Ω→PlaneField} (hF : Measurable F)
    (K : Kernel H PlaneField) [IsMarkovKernel K] (hGiven : Given P A F K)
    {M : H→PlaneField} (V : Ω→Window)
    (hV : ∀ᵐ x∂P,ZBAdmissible (V x) ∧ (points (V x)).Nonempty)
    (hChar : ∀ ζ : PlaneTest,tsupport ζ⊆Θ→∀ᵐ x∂P,(K (A x)).map (fun g=>g ζ)=
      gaussianReal (M (A x) ζ) (greenCov (points (V x)) ζ ζ).toNNReal)
    (φ α : PlaneTest) (hφΘ : tsupport φ⊆Θ) (hαΘ : tsupport α⊆Θ)
    (hφ : Integrable (fun x=>F x φ) P) (a : ℝ) :
    P[fun x=>cis (a*F x α)*(Complex.I*(F x φ:ℂ))|readSigma P A]=ᵐ[P]
      fun x=>charGaussian (a*M (A x) α) (a^2*greenCov (points (V x)) α α)*
        (Complex.I*(M (A x) φ:ℂ)-(a*greenCov (points (V x)) φ α:ℝ)) := by
  have hz : Measurable (fun x=>cis (a*F x α)) :=
    N21_2.continuous_cis.measurable.comp (measurable_const.mul ((measurable_distOn_apply α).comp hF))
  apply condExp_twisted_mean (readSigma_le P A) hφ hz (fun x=>by rw [IGBlueprint.Lib.norm_cis])
  intro u
  have hEval : (fun x=>cis (a*F x α)*cis (u*F x φ))=fun x=>cis (F x (u • φ+a • α)) := by
    funext x
    rw [←cis_add,map_add,map_smul,map_smul]
    ring_nf
  rw [hEval]
  have hψΘ : tsupport (u • φ+a • α : PlaneTest)⊆Θ :=
    ts_add _ _ (ts_smul u φ hφΘ) (ts_smul a α hαΘ)
  let ψ : PlaneTest := u • φ+a • α
  have hf : Measurable (fun T : PlaneField=>cis (T ψ)) :=
    N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)
  refine (condExp_readSigma_given_ae hGiven hf (fun _=>(norm_cis _).le)).trans ?_
  filter_upwards [hChar ψ hψΘ,hV] with x hx hv
  have hPos : 0≤greenCov (points (V x)) ψ ψ := by
    rw [plane_ambient_cov_eq_inner hv.1]
    exact real_inner_self_nonneg
  have h1 : (∫ T,cis (T ψ)∂K (A x))=charGaussian (M (A x) ψ) (greenCov (points (V x)) ψ ψ) := by
    rw [←integral_map (measurable_distOn_apply ψ).aemeasurable N21_2.continuous_cis.measurable.aestronglyMeasurable,hx]
    have h := charFun_gaussianReal (μ:=M (A x) ψ) (v:=(greenCov (points (V x)) ψ ψ).toNNReal) 1
    rw [charFun_apply_real] at h
    simp at h
    rw [max_eq_left hPos] at h
    simpa [cis,charGaussian,mul_comm Complex.I] using h
  change (∫ T,cis (T ψ)∂K (A x))=_
  rw [h1]
  dsimp [ψ]
  rw [map_add,map_smul,map_smul,plane_cov_linear_combination hv.1 hv.2]
  congr 1 <;> ring

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem apply_fixed_ext {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {Θ : Set ℂ} (p : Seed) {δ : ℝ} (hB : closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1)
    (ψ : LQGMetric.TestOn puncPlane) (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y) {M : PlaneField} {n : ℤ}
    (hM : Represents M Θ (fun z => e.mean p s z + n * p.r))
    (hΘ : tsupport (planeTest ψ) ⊆ Θ) :
    M (planeTest ψ) =
      ((e.lifted p.ρ s).harmonic p.q p.C 0 + p.b * s - π * p.σ + n * p.r) * ∫ z, ψ z := by
  have hts := tsupport_invPush_subset hf hB ψ hsupp
  rw [hM (planeTest ψ) hΘ, ← integral_extMean_invPush hf p hB ψ
    hsupp hrad]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (e.mean p s z + n * p.r) * confPushTest invPlane ψ z =
    (e.extMean p s z + n * p.r) * confPushTest invPlane ψ z
  by_cases hz : confPushTest invPlane ψ z = 0
  · rw [hz, mul_zero, mul_zero]
  · have hze : z ∈ e.exterior s := hts (subset_tsupport _ hz)
    rw [PlaneRay.mean, if_pos hze]

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem apply_fixed_re_ext {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hB : closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1)
    {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y) {Θ : Set ℂ} (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.re)
    {M : PlaneField} {n : ℤ} (hM : Represents M Θ (fun z => e.mean p s z + n * p.r))
    (hΘ : tsupport (planeTest bP) ⊆ Θ) :
    M (planeTest bP) =
      (deriv (firstH e p s) 0 * deriv (cInv e s) 0).re / 2 * ∫ z, a z * ‖z‖ ^ 2 := by
  have hbs : ∀ x, δ < ‖x‖ → bP x = 0 := fun x hx => by rw [hb, hsupp x hx, zero_mul]
  have hts := tsupport_invPush_subset hf hB bP hbs
  rw [hM (planeTest bP) hΘ]
  have hpt : ∀ z, (e.mean p s z + n * p.r) * confPushTest invPlane bP z =
      (e.extMean p s z + (n * p.r : ℝ)) * confPushTest invPlane bP z := by
    intro z
    by_cases hz : confPushTest invPlane bP z = 0
    · rw [hz, mul_zero, mul_zero]
    · have hze : z ∈ e.exterior s := hts (subset_tsupport _ hz)
      rw [PlaneRay.mean, if_pos hze]
  simp_rw [show ∀ z, (e.mean p s z + n * p.r) * (planeTest bP) z =
    (e.extMean p s z + (n * p.r : ℝ)) * confPushTest invPlane bP z from hpt]
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  rw [extMean_recip_ae hf p hB bP (fun z hz => ⟨fun h => hz (by rw [hb, h]; simp),
    not_lt.1 fun h => hz (hbs z h)⟩)]
  simp_rw [hb]
  obtain ⟨hH, hd⟩ := hasDerivAt_firstH_cInv hf p (n * p.r)
  rw [← hd]
  exact integral_re_mul_re hδ0 (isOpen_recipImage hf) hH hB hac hsupp hrad

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem apply_fixed_im_ext {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hB : closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1)
    {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y) {Θ : Set ℂ} (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.im)
    {M : PlaneField} {n : ℤ} (hM : Represents M Θ (fun z => e.mean p s z + n * p.r))
    (hΘ : tsupport (planeTest bP) ⊆ Θ) :
    M (planeTest bP) =
      -((deriv (firstH e p s) 0 * deriv (cInv e s) 0).im / 2) * ∫ z, a z * ‖z‖ ^ 2 := by
  have hbs : ∀ x, δ < ‖x‖ → bP x = 0 := fun x hx => by rw [hb, hsupp x hx, zero_mul]
  have hts := tsupport_invPush_subset hf hB bP hbs
  rw [hM (planeTest bP) hΘ]
  have hpt : ∀ z, (e.mean p s z + n * p.r) * confPushTest invPlane bP z =
      (e.extMean p s z + (n * p.r : ℝ)) * confPushTest invPlane bP z := by
    intro z
    by_cases hz : confPushTest invPlane bP z = 0
    · rw [hz, mul_zero, mul_zero]
    · have hze : z ∈ e.exterior s := hts (subset_tsupport _ hz)
      rw [PlaneRay.mean, if_pos hze]
  simp_rw [show ∀ z, (e.mean p s z + n * p.r) * (planeTest bP) z =
    (e.extMean p s z + (n * p.r : ℝ)) * confPushTest invPlane bP z from hpt]
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  rw [extMean_recip_ae hf p hB bP (fun z hz => ⟨fun h => hz (by rw [hb, h]; simp),
    not_lt.1 fun h => hz (hbs z h)⟩)]
  simp_rw [hb]
  obtain ⟨hH, hd⟩ := hasDerivAt_firstH_cInv hf p (n * p.r)
  rw [← hd]
  exact integral_im_mul_re hδ0 (isOpen_recipImage hf) hH hB hac hsupp hrad

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem center_mean_ext {Θ : Set ℂ} {e : PlaneRay} {s R δ : ℝ} (p : Seed)
    (hR : 0<R) (hδ : δ<R⁻¹) (hK : e.trace s⊆closedBall (0:ℂ) R)
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (ψ : TestOn puncPlane) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0)
    (hrad : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z)
    {M : PlaneField} (hM : Represents M Θ (e.mean p s))
    (hΘ : tsupport (planeTest ψ)⊆Θ) :
    M (planeTest ψ)=centerValue e p s := by
  have hB := (closedBall_subset_ball hδ).trans (recipBall_of_trace_subset hR hK hf)
  have h := apply_fixed_ext hf p hB ψ hsupp hrad (n:=0) (by simpa using hM) hΘ
  simpa [centerValue,hψ1] using h

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem stopped_mode_ext {Θ : Set ℂ} {e : PlaneRay} {s R δ : ℝ} (p : Seed)
    (hR : 0<R) (hδ0 : 0≤δ) (hδ : δ<R⁻¹)
    (hK : e.trace s⊆closedBall (0:ℂ) R)
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {b : ℂ→ℝ} (hbc : Continuous b) (hbs : ∀ x,δ<‖x‖→b x=0)
    (hbr : ∀ (c : Circle) (x : ℂ),b (c*x)=b x)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ x,δ<‖x‖→a x=0) (har : ∀ (c : Circle) (x : ℂ),a (c*x)=a x)
    (hfr : ∀ z,f z=b z*z.re) (hgi : ∀ z,g z=b z*z.im)
    {M : PlaneField} (hM : Represents M Θ (e.mean p s))
    (hΘa : tsupport (planeTest a)⊆Θ) (hΘf : tsupport (planeTest f)⊆Θ) (hΘg : tsupport (planeTest g)⊆Θ) :
    let C := ∫ z,b z*‖z‖^2
    let Z := deriv (firstH e p s) 0 * deriv (cInv e s) 0
    (M (planeTest a)=centerValue e p s) ∧
    (M (planeTest f)=Z.re/2*C) ∧ (M (planeTest g)= -Z.im/2*C) := by
  intro C Z
  have hB := (closedBall_subset_ball hδ).trans (recipBall_of_trace_subset hR hK hf)
  have hM' : Represents M Θ (fun z=>e.mean p s z+(0:ℤ)*p.r) := by simpa using hM
  refine ⟨center_mean_ext p hR hδ hK hf a ha has har hM hΘa,?_,?_⟩
  · exact apply_fixed_re_ext hf p hδ0 hB hbc hbs hbr f hfr hM' hΘf
  · have h := apply_fixed_im_ext hf p hδ0 hB hbc hbs hbr g hgi hM' hΘg
    dsimp only [C,Z] at *
    linarith

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem stoppedMode_eq_ext {Θ : Set ℂ} {e : PlaneRay} {s R δ : ℝ} (p : Seed)
    (hR : 0<R) (hδ : 0≤δ) (hδR : δ<R⁻¹)
    (hK : e.trace s⊆closedBall (0:ℂ) R) (he : e.geometricTo s)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    {M : PlaneField} (hM : Represents M Θ (e.mean p s))
    (hΘ : ∀ i : Fin 3,tsupport (planeTest (![a,f,g] i))⊆Θ) :
    ∀ i : Fin 3,M (planeTest (![a,f,g] i))=stoppedPhysicalMode p (∫ z,a z*‖z‖^2) e s i := by
  have hf := (he.2.2.2 _ le_rfl).2.1.1
  obtain ⟨h₀,h₁,h₂⟩ := stopped_mode_ext p hR hδ hδR hK hf a.continuous has har a f g ha has har hfr hgi hM
    (hΘ 0) (hΘ 1) (hΘ 2)
  have hfirst : actualFirst p e s=I*(deriv (firstH e p s) 0*deriv (cInv e s) 0) :=
    (first_eq hf p).symm
  intro i
  fin_cases i
  · exact h₀
  · simpa [stoppedPhysicalMode,hfirst,Complex.mul_im] using h₁
  · simpa [stoppedPhysicalMode,hfirst,Complex.mul_re,neg_div] using h₂

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

theorem center_eval_ext {Θ : Set ℂ} {p : Seed} {e : PlaneRay} {t : ℝ}
    (hg : e.geometricTo t) {M : PlaneField}
    (hM : Represents M Θ (e.mean p t))
    {B r δ : ℝ} (hB : 0<B) (hr : 0<r) (hrB : r≤B⁻¹)
    (hδ : 0<δ) (hδr : δ<r)
    (htrace : e.trace t⊆closedBall 0 B)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hΘ : tsupport (planeTest ψ)⊆Θ) :
    M (planeTest ψ)=centerValue e p t ∧
      greenCov (e.outside t) (planeTest ψ) (planeTest ψ)=greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-t ∧
      0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-t := by
  have hClosed := isClosed_trace _ _ hg.1 hg.2.2.1
  have hRecip := (hg.2.2.2 _ le_rfl).2.1.1
  have hm := center_mean_ext p hB (hδr.trans_le hrB) htrace hRecip ψ hψ1 hsupp hrad hM hΘ
  have hv := center_variance hB hr hrB hδ hδr htrace hClosed hRecip ψ hψ0 hψ1 hsupp hrad
  refine ⟨hm,hv,?_⟩
  rw [←hv]
  let W : Window := ⟨e.outside t,hClosed.isOpen_compl⟩
  change 0≤greenCov (points W) (planeTest ψ) (planeTest ψ)
  rw [plane_ambient_cov_eq_inner (trace_zbAdmissible_to hg)]
  exact real_inner_self_nonneg

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 QuantumZipper.RS QuantumZipper.CA.Koebe RadTransfer

theorem given_center_ext {Θ : Set ℂ} {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {R : Ω→PlaneRay} {F : Ω→PlaneField} {A : Ω→H} {t : Ω→ℝ}
    {K : Kernel H PlaneField} [IsMarkovKernel K] {M : Ω→PlaneField}
    (p : Seed) {B r δ : ℝ} (hB : 0<B) (hr : 0<r) (hrB : r≤B⁻¹)
    (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z)
    (hGeom : ∀ᵐ x∂P,(R x).trace (t x)⊆closedBall (0:ℂ) B ∧
      IsClosed ((R x).trace (t x)) ∧ reciprocalDisk ((R x).trace (t x)) (t x) ((R x).inv (t x)))
    (hGiven : Given P A F K)
    (hG : ∀ᵐ x∂P,(K (A x)).map (fun T=>T (planeTest ψ))=
      gaussianReal (M x (planeTest ψ)) (greenCov ((R x).outside (t x)) (planeTest ψ) (planeTest ψ)).toNNReal)
    (hM : ∀ᵐ x∂P,Represents (M x) Θ ((R x).mean p (t x)))
    (hΘ : tsupport (planeTest ψ)⊆Θ) :
    let L := K.map (fun T=>T (planeTest ψ))
    Given P A (fun x=>F x (planeTest ψ)) L ∧
      ∀ᵐ x∂P,L (A x)=gaussianReal (centerValue (R x) p (t x))
        (greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-t x).toNNReal := by
  intro L
  have hm : Measurable (fun T : PlaneField=>T (planeTest ψ)) := measurable_distOn_apply _
  have hg : Given P A (fun x=>F x (planeTest ψ)) (fun x=>(K x).map (fun T=>T (planeTest ψ))) := N29_2.given_comp_output hGiven hm
  refine ⟨N20_0.given_kernel_congr hg (ae_of_all _ fun z=>(Kernel.map_apply _ hm z).symm),?_⟩
  filter_upwards [hGeom,hG,hM] with x hx hG' hM'
  rw [show L (A x)=(K (A x)).map (fun T=>T (planeTest ψ)) from Kernel.map_apply _ hm _,hG',
    center_mean_ext p hB (hδr.trans_le hrB) hx.1 hx.2.2 ψ hψ1 hsupp hrad hM' hΘ,
    center_variance hB hr hrB hδ hδr hx.1 hx.2.1 hx.2.2 ψ hψ0 hψ1 hsupp hrad]

end IGBlueprint.Lib.N22_1.Ext
end
/-! from N22_1PlaneTwistReaders -/
section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

/-- The full conditional Gaussian twist has Borel readers for its
characteristic factor and mixed covariance on the marked observation. -/
theorem plane_twist_readers {Θ : Set ℂ} {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→H} (hA : Measurable A)
    {F : Ω→PlaneField} (hF : Measurable F)
    (K : Kernel H PlaneField) [IsMarkovKernel K] (hGiven : Given P A F K)
    {M : H→PlaneField} (hM : Measurable M) (V : Ω→Window)
    (hV : ∀ᵐ x∂P,ZBAdmissible (V x) ∧ (points (V x)).Nonempty)
    (hChar : ∀ ζ : PlaneTest,tsupport ζ⊆Θ→∀ᵐ x∂P,(K (A x)).map (fun g=>g ζ)=
      gaussianReal (M (A x) ζ) (greenCov (points (V x)) ζ ζ).toNNReal)
    (φ α : PlaneTest) (hφΘ : tsupport φ⊆Θ) (hαΘ : tsupport α⊆Θ) (hφ : Integrable (fun x=>F x φ) P) (a : ℝ) :
    let z (x : H) := charGaussian (a*M x α) (a^2*kernelEvalCov K M α α x)
    let c (x : H) := a*kernelEvalCov K M φ α x
    Measurable z ∧ Measurable c ∧
      (∀ᵐ x∂P,z (A x)=charGaussian (a*M (A x) α) (a^2*greenCov (points (V x)) α α)) ∧
      (∀ᵐ x∂P,c (A x)=a*greenCov (points (V x)) φ α) ∧
      P[fun x=>cis (a*F x α)*(I*(F x φ:ℂ))|readSigma P A]=ᵐ[P]
        fun x=>z (A x)*(I*(M (A x) φ:ℂ)-(c (A x):ℂ)) := by
  intro z c
  have hz : Measurable z := continuous_charGaussian.measurable.comp
    ((((measurable_distOn_apply α).comp hM).const_mul a).prodMk
      ((measurable_kernelEvalCov K hM α α).const_mul (a^2)))
  have hc : Measurable c := (measurable_kernelEvalCov K hM φ α).const_mul a
  have hza : ∀ᵐ x∂P,z (A x)=charGaussian (a*M (A x) α) (a^2*greenCov (points (V x)) α α) := by
    filter_upwards [kernel_evalCov_ext K M V hV hChar α α hαΘ hαΘ] with x hx
    dsimp [z]
    rw [hx]
  have hca : ∀ᵐ x∂P,c (A x)=a*greenCov (points (V x)) φ α := by
    filter_upwards [kernel_evalCov_ext K M V hV hChar φ α hφΘ hαΘ] with x hx
    dsimp [c]
    rw [hx]
  refine ⟨hz,hc,hza,hca,?_⟩
  refine (twisted_ext hA hF K hGiven V hV hChar φ α hφΘ hαΘ hφ a).trans ?_
  filter_upwards [hza,hca] with x hx hy
  rw [hx,hy]

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1CommonPlaneTwistRead -/
section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 LQGMetric

/-- Common ray marginals identify the mixed covariance and the center
characteristic factor in both conditional field laws. -/
theorem common_plane_twist_read {Θ : Set ℂ} {P Q : Measure (PlaneRay×PlaneField)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hCont : ∀ᵐ x∂P,x.1∈planeCont)
    (hLaw : P.map Prod.fst=Q.map Prod.fst)
    {A : PlaneRay→MarkedHistory} (hA : Measurable A)
    (V : PlaneRay→Window)
    (hVP : ∀ᵐ x∂P,ZBAdmissible (V x.1) ∧ (points (V x.1)).Nonempty)
    (hVQ : ∀ᵐ x∂Q,ZBAdmissible (V x.1) ∧ (points (V x.1)).Nonempty)
    (K L : Kernel MarkedHistory PlaneField) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P (A∘Prod.fst) Prod.snd K) (hL : Given Q (A∘Prod.fst) Prod.snd L)
    {M N : MarkedHistory→PlaneField} (hM : Measurable M) (hN : Measurable N)
    (hP : ∀ ζ : PlaneTest,tsupport ζ⊆Θ→∀ᵐ x∂P,(K (A x.1)).map (fun g=>g ζ)=
      gaussianReal (M (A x.1) ζ) (greenCov (points (V x.1)) ζ ζ).toNNReal)
    (hQ : ∀ ζ : PlaneTest,tsupport ζ⊆Θ→∀ᵐ x∂Q,(L (A x.1)).map (fun g=>g ζ)=
      gaussianReal (N (A x.1) ζ) (greenCov (points (V x.1)) ζ ζ).toNNReal)
    (φ α : PlaneTest) (hφΘ : tsupport φ⊆Θ) (hαΘ : tsupport α⊆Θ) (hiP : Integrable (fun x=>x.2 φ) P) (hiQ : Integrable (fun x=>x.2 φ) Q)
    (C v : PlaneRay→ℝ)
    (hMP : ∀ᵐ x∂P,M (A x.1) α=C x.1)
    (hMQ : ∀ᵐ x∂Q,N (A x.1) α=C x.1)
    (hvar : ∀ᵐ x∂P,greenCov (points (V x.1)) α α=v x.1)
    (a : ℝ) :
    ∃ (z : MarkedHistory→ℂ) (c : MarkedHistory→ℝ),Measurable z ∧ Measurable c ∧
      (∀ᵐ x∂P,z (A x.1)=cis (a*C x.1)*(Real.exp (-(a^2*v x.1)/2):ℂ)) ∧
      P[fun x=>cis (a*x.2 α)*(I*(x.2 φ:ℂ))|readSigma P (A∘Prod.fst)]=ᵐ[P]
        (fun x=>z (A x.1)*(I*(M (A x.1) φ:ℂ)-(c (A x.1):ℂ))) ∧
      Q[fun x=>cis (a*x.2 α)*(I*(x.2 φ:ℂ))|readSigma Q (A∘Prod.fst)]=ᵐ[Q]
        fun x=>z (A x.1)*(I*(N (A x.1) φ:ℂ)-(c (A x.1):ℂ)) := by
  let z (h : MarkedHistory) := charGaussian (a*M h α) (a^2*kernelEvalCov K M α α h)
  let c (h : MarkedHistory) := a*kernelEvalCov K M φ α h
  let z' (h : MarkedHistory) := charGaussian (a*N h α) (a^2*kernelEvalCov L N α α h)
  let c' (h : MarkedHistory) := a*kernelEvalCov L N φ α h
  obtain ⟨hz,hc,hzP,hcP,hTwP⟩ := plane_twist_readers (hA.comp measurable_fst) measurable_snd K hK hM
    (V∘Prod.fst) hVP hP φ α hφΘ hαΘ hiP a
  obtain ⟨hz',hc',hzQ,hcQ,hTwQ⟩ := plane_twist_readers (hA.comp measurable_fst) measurable_snd L hL hN
    (V∘Prod.fst) hVQ hQ φ α hφΘ hαΘ hiQ a
  have hEqualP : ∀ᵐ x∂P,z (A x.1)=charGaussian (a*C x.1) (a^2*greenCov (points (V x.1)) α α) := by
    filter_upwards [hzP,hMP] with x hx hm
    change z (A x.1)=_ at hx
    refine hx.trans ?_
    change charGaussian (a*M (A x.1) α) (a^2*greenCov (points (V x.1)) α α)=_
    rw [hm]
  have hEqualQ := ae_transfer_ray_predicate hCont hLaw
    (A:=fun e=>z (A e)=charGaussian (a*C e) (a^2*greenCov (points (V e)) α α)) hEqualP
  have hcP' : ∀ᵐ x∂P,c (A x.1)=a*greenCov (points (V x.1)) φ α := hcP
  have hcQ' := ae_transfer_ray_predicate hCont hLaw (A:=fun e=>c (A e)=a*greenCov (points (V e)) φ α) hcP'
  refine ⟨z,c,hz,hc,?_,hTwP,?_⟩
  · filter_upwards [hEqualP,hvar] with x hx hv
    rw [hx,hv]
    unfold charGaussian cis
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring
  · filter_upwards [hTwQ,hEqualQ,hcQ',hzQ,hcQ,hMQ] with x ht hz₁ hc₁ hz₂ hc₂ hm
    rw [ht]
    change z' (A x.1)*(I*(N (A x.1) φ:ℂ)-(c' (A x.1):ℂ))=_
    rw [show z' (A x.1)=z (A x.1) from by
      change z' (A x.1)=charGaussian (a*N (A x.1) α) (a^2*greenCov (points (V x.1)) α α) at hz₂
      rw [hz₂,hm,hz₁],
      show c' (A x.1)=c (A x.1) from hc₂.trans hc₁.symm]

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1FieldBracketMartingales -/
section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint Semimart

/-- The full stopped Gaussian field kernel supplies the scalar and
polarized Gaussian evaluations required for the actual mode
martingales, including tests of nonzero mass. -/
theorem field_bracket_martingales {Θ : Set ℂ} {Ω ι H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {R : ℝ≥0→Ω→H} (hR : ∀ t,Measurable (R t))
    (hF : ∀ t,F t=readSigma P (R t)) {G : Ω→PlaneField} (hG : Measurable G)
    (φ : ι→PlaneTest) (hφΘ : ∀ i,tsupport (φ i)⊆Θ) (M : ι→ℝ≥0→Ω→ℝ) (V : ℝ≥0→Ω→Window)
    (a : ι→ι→ℝ→Ω→ℝ)
    (hV : ∀ t x,ZBAdmissible (V t x) ∧ (points (V t x)).Nonempty)
    (hM : ∀ i,StronglyAdapted F (M i))
    (hMC : ∀ i j,StronglyAdapted F (fun t x=>M i t x*M j t x+
      greenCov (points (V t x)) (φ i) (φ j)))
    (hC0 : ∀ i j,StronglyMeasurable[F 0] (fun x=>greenCov (points (V 0 x)) (φ i) (φ j)))
    (hC0i : ∀ i j,Integrable (fun x=>greenCov (points (V 0 x)) (φ i) (φ j)) P)
    (hKernel : ∀ t,∃ K : Kernel H PlaneField,∃ _ : IsMarkovKernel K,∃ N : H→PlaneField,
      Given P (R t) G K ∧
      (∀ ψ : PlaneTest,tsupport ψ⊆Θ→∀ᵐ x∂P,(K (R t x)).map (fun g=>g ψ)=gaussianReal (N (R t x) ψ)
        (greenCov (points (V t x)) ψ ψ).toNNReal) ∧
      ∀ i,∀ᵐ x∂P,N (R t x) (φ i)=M i t x)
    (hB : ∀ i,∃ D E : ℝ,0≤D ∧ 0≤E ∧
      ∀ᵐ x∂P,|M i 0 x|≤D ∧ greenCov (points (V 0 x)) (φ i) (φ i)≤E)
    (hDrop : ∀ i j t x,greenCov (points (V 0 x)) (φ i) (φ j)-
      greenCov (points (V t x)) (φ i) (φ j)=Semimart.Ab a i j t x) :
    (∀ i,Martingale (M i) F P) ∧
      ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x) F P := by
  let Y (i : ι) (x : Ω) := G x (φ i)
  let C (i j : ι) (t : ℝ≥0) (x : Ω) := greenCov (points (V t x)) (φ i) (φ j)
  have hPos (t : ℝ≥0) (x : Ω) (ψ : PlaneTest) : 0≤greenCov (points (V t x)) ψ ψ := by
    rw [plane_ambient_cov_eq_inner (hV t x).1]
    exact real_inner_self_nonneg
  have hCsum (i j : ι) (t : ℝ≥0) (x : Ω) :
      greenCov (points (V t x)) (φ i+φ j : PlaneTest) (φ i+φ j : PlaneTest)=
        C i i t x+C j j t x+2*C i j t x := by
    have h := plane_cov_linear_combination (hV t x).1 (hV t x).2 (φ i) (φ j) 1 1
    simp only [one_smul,one_pow,one_mul,mul_one] at h
    dsimp [C]
    linarith
  refine gaussian_vector_bracket_martingales hR hF Y M C a hM hMC hC0 hC0i
    (fun i t=>ae_of_all _ fun x=>hPos t x (φ i))
    (fun i j t=>ae_of_all _ fun x=>hCsum i j t x ▸ hPos t x (φ i+φ j)) ?_ ?_ hB hDrop
  · intro i t
    obtain ⟨K,hK,N,hGiven,hEval,hMean⟩ := hKernel t
    letI := hK
    let L := K.map (fun g=>g (φ i))
    have hLm : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _)
    letI := hLm
    have hL := N20_0.given_kernel_congr (N29_2.given_comp_output hGiven (measurable_distOn_apply (φ i)))
      (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_distOn_apply _) z).symm)
    refine ⟨L,hLm,hL,?_⟩
    filter_upwards [hEval (φ i) (hφΘ i),hMean i] with x hx hm
    rw [show L=K.map (fun g=>g (φ i)) from rfl,Kernel.map_apply _ (measurable_distOn_apply _),hx,hm]
  · intro i j t
    obtain ⟨K,hK,N,hGiven,hEval,hMean⟩ := hKernel t
    letI := hK
    let ψ := φ i+φ j
    let L := K.map (fun g=>g ψ)
    have hLm : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _)
    letI := hLm
    have hL := N20_0.given_kernel_congr (N29_2.given_comp_output hGiven (measurable_distOn_apply ψ))
      (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_distOn_apply _) z).symm)
    have he : (fun x=>G x ψ)=fun x=>Y i x+Y j x := by
      funext x
      dsimp [ψ,Y]
      rw [map_add]
    refine ⟨L,hLm,?_ ,?_⟩
    · exact he ▸ hL
    · filter_upwards [hEval ψ (ts_add _ _ (hφΘ i) (hφΘ j)),hMean i,hMean j] with x hx hi hj
      rw [show L=K.map (fun g=>g ψ) from rfl,Kernel.map_apply _ (measurable_distOn_apply _),hx]
      dsimp [ψ]
      rw [map_add,hi,hj,hCsum i j t x]

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteModeProcesses -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 Semimart

/-- The three exterior modes of an arbitrary actual finite restriction
of an absolute exit law are continuous martingales with their actual
mixed stopped brackets, on bounded initial observations. -/
theorem absolute_mode_processes {Θ : Set ℂ} {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→PlaneRay} (hR : Measurable R)
    {G : Ω→PlaneField} (hG : Measurable G) (p : Seed) {V : Window} (hV : 0∈points V) (s : ℝ)
    (hGood : ∀ᵐ x∂P,R x∈planeCont ∧ (R x).stoppedAt V ∧
        (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V)
    {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B) (hδ : 0≤δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (A : ℝ≥0→Ω→MarkedHistory) (hA : ∀ t,Measurable (A t))
    (hObs : ∀ t : ℝ≥0,A t=ᵐ[P] fun x=>(min (s+t) ((R x).exitTime V),
      (R x).absolute (min (s+t) ((R x).exitTime V))))
    (K : ℝ≥0→Kernel MarkedHistory PlaneField) (hK : ∀ t,IsMarkovKernel (K t))
    (M₀ : ℝ≥0→MarkedHistory→PlaneField) (hM₀ : ∀ t,Measurable (M₀ t))
    (hGiven : ∀ t,Given P (A t) G (K t))
    (hEval : ∀ (t : ℝ≥0) (φ : PlaneTest),tsupport φ⊆Θ→∀ᵐ x∂P,
      ((K t) (A t x)).map (fun z=>z φ)=gaussianReal (M₀ t (A t x) φ)
        (greenCov ((R x).outside (min (s+t) ((R x).exitTime V))) φ φ).toNNReal)
    (hRep : ∀ t : ℝ≥0,∀ᵐ x∂P,Represents (M₀ t (A t x)) Θ ((R x).mean p (min (s+t) ((R x).exitTime V))))
    {D : ℝ} (hD : 0≤D)
    (hBound : ∀ᵐ x∂P,∀ i j : Fin 3,
      |M₀ 0 (A 0 x) (planeTest (![a,f,g] i))|≤D ∧
      |greenCov ((R x).outside s) (planeTest (![a,f,g] i)) (planeTest (![a,f,g] j))|≤D) :
    let F₀ := absoluteExitFiltration P R (hGood.mono fun _ hx=>hx.1)
    let F : Filtration ℝ≥0 mΩ :=
      ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
    let T (x : Ω) := ((planeContinuous (R x)).exitTime V-s).toNNReal
    let C := ∫ z,a z*‖z‖^2
    ∃ E : Set Ω,MeasurableSet[F 0] E ∧ (∀ᵐ x∂P,x∈E) ∧
      (∀ x∈E,R x∈planeCont ∧ (R x).stoppedAt V ∧ (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V) ∧
      ∃ M : Fin 3→ℝ≥0→Ω→ℝ,
        (∀ i x,Continuous (M i · x)) ∧
        (∀ x∈E,∀ t i,M i t x=stoppedPhysicalMode p C (R x) (s+min t (T x)) i) ∧
        let d (u : ℝ) (x : Ω) : Fin 3→ℝ :=
          ![1,Real.exp (s+u)*Real.cos ((planeContinuous (R x)).U (s+u))*C,
            -Real.exp (s+u)*Real.sin ((planeContinuous (R x)).U (s+u))*C]
        let density (i j : Fin 3) (u : ℝ) (x : Ω) :=
          if x∈E ∧ u∈Icc 0 (T x:ℝ) then d u x i*d u x j else 0
        (∀ i,Martingale (M i) F P) ∧
        ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab density i j t x) F P := by
  intro F₀ F T C
  let tests : Fin 3→TestOn puncPlane := ![a,f,g]
  let φ (i : Fin 3) := planeTest (tests i)
  have hΘt : ∀ i : Fin 3,tsupport (planeTest (![a,f,g] i))⊆Θ := by
    intro i
    fin_cases i
    · exact planeTest_sub hB hδB a has
    · exact planeTest_sub hB hδB f (fun z hz=>by rw [hfr,has z hz,zero_mul])
    · exact planeTest_sub hB hδB g (fun z hz=>by rw [hgi,has z hz,zero_mul])
  have hφΘ : ∀ i,tsupport (φ i)⊆Θ := hΘt
  let u (t : ℝ≥0) (x : Ω) := s+((min t (T x):ℝ≥0):ℝ)
  have hRead (t : ℝ≥0) : F t=readSigma P (A t) := by
    have he := exit_clock_readSigma (hGood.mono fun _ hx=>⟨hx.1,hx.2.1⟩) (s+t)
    change readSigma P (fun x=>(R x).absolute (s+t))=_
    rw [←he]
    exact (N21_1Pair.disk_readSigma_congr (hObs t)).symm
  have hu (t : ℝ≥0) : ∀ᵐ x∂P,u t x=min (s+t) ((R x).exitTime V) := by
    filter_upwards [hGood] with x hx
    change s+((min t ((planeContinuous (R x)).exitTime V-s).toNNReal:ℝ≥0):ℝ)=_
    rw [planeContinuous,if_pos hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2.2),
      add_min,add_sub_cancel]
  have hMean (t : ℝ≥0) : ∀ᵐ x∂P,∀ i,M₀ t (A t x) (φ i)=stoppedPhysicalMode p C (R x) (u t x) i := by
    filter_upwards [hGood,hu t,hRep t] with x hx ht hm
    rw [ht]
    let v := min (s+t) ((R x).exitTime V)
    have hv : v≤(R x).exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hv
    exact stoppedMode_eq_ext p hB hδ hδB
      ((stopped_capacity_upper hV hx.2.1 hx.2.2.1 hB hVB).2 _ hv) hg a f g ha has har hfr hgi hm hΘt
  let Z (t : ℝ≥0) (x : Ω) := M₀ t (A t x)
  have hZm (t : ℝ≥0) (i : Fin 3) : Measurable (fun x=>Z t x (φ i)) :=
    ((measurable_distOn_apply _).comp (hM₀ t)).comp (hA t)
  have hZr (t : ℝ≥0) (i : Fin 3) : Measurable[F t] (fun x=>Z t x (φ i)) := by
    rw [hRead]
    exact measurable_readSigma P ((measurable_distOn_apply _).comp (hM₀ t)) (hZm t i) (fun _=>rfl)
  -- The countable set of rational reads gives a simultaneous continuous
  -- version on an initial conull event.
  have hRat := ae_all_iff.2 (fun q : ℚ=>hMean (q:ℝ).toNNReal)
  let Cov₀ (i j : Fin 3) (x : Ω) := kernelEvalCov (K 0) (M₀ 0) (φ i) (φ j) (A 0 x)
  have hCov₀ (i j : Fin 3) : Measurable[F 0] (Cov₀ i j) := by
    letI := hK 0
    have hm := measurable_kernelEvalCov (K 0) (hM₀ 0) (φ i) (φ j)
    rw [hRead]
    exact measurable_readSigma P hm (hm.comp (hA 0)) (fun _=>rfl)
  have hCovEq (i j : Fin 3) : ∀ᵐ x∂P,Cov₀ i j x=greenCov ((R x).outside s) (φ i) (φ j) := by
    filter_upwards [hGood,hEval 0 (φ i) (hΘt i),hEval 0 (φ j) (hΘt j),hEval 0 (φ i+φ j) (ts_add _ _ (hΘt i) (hΘt j))] with x hx ha hb hc
    have hsx := hx.2.2.2
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hsx
    let W : Window := ⟨(R x).outside s,(isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl⟩
    have hW : ZBAdmissible W := trace_zbAdmissible_to hg
    have hWne : (points W).Nonempty := by
      refine ⟨((B+1:ℝ):ℂ),?_⟩
      intro hz
      have hh := (stopped_capacity_upper hV hx.2.1 hx.2.2.1 hB hVB).2 _ hsx hz
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<B+1)] at hh
      linarith
    have hPos (ζ : PlaneTest) : 0≤greenCov (points W) ζ ζ := by
      rw [plane_ambient_cov_eq_inner hW]
      exact real_inner_self_nonneg
    simp only [NNReal.coe_zero,add_zero,min_eq_left hsx] at ha hb hc
    unfold Cov₀ kernelEvalCov
    rw [kernelEvalVar_eq _ _ _ (hPos _) hc,kernelEvalVar_eq _ _ _ (hPos _) ha,kernelEvalVar_eq _ _ _ (hPos _) hb]
    have h := plane_cov_linear_combination hW hWne (φ i) (φ j) 1 1
    simp only [one_smul,one_pow,one_mul,mul_one] at h
    change _/2=greenCov (points W) (φ i) (φ j)
    rw [h]
    ring
  have hCovAll := ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hCovEq i j
  have hAll : ∀ᵐ x∂P,(R x∈planeCont ∧ (R x).stoppedAt V ∧
      (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V) ∧
      (∀ q : ℚ,∀ i,Z (q:ℝ).toNNReal x (φ i)=stoppedPhysicalMode p C (R x) (u (q:ℝ).toNNReal x) i) ∧
      (∀ i j,Cov₀ i j x=greenCov ((R x).outside s) (φ i) (φ j)) :=
    hGood.and (hRat.and hCovAll)
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAll)
  let E := Nᶜ
  have hEae : ∀ᵐ x∂P,x∈E := measure_eq_zero_iff_ae_notMem.1 hN0
  have hEm : MeasurableSet E := hNm.compl
  have hE : MeasurableSet[F 0] E := by
    rw [hRead]
    exact measurableSet_readSigma_of_ae P _ hEm hEae
  have hEx (x : Ω) (hx : x∈E) := by
    have hh : (R x∈planeCont ∧ (R x).stoppedAt V ∧ (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V) ∧
      (∀ q : ℚ,∀ i,Z (q:ℝ).toNNReal x (φ i)=stoppedPhysicalMode p C (R x) (u (q:ℝ).toNNReal x) i) ∧
      (∀ i j,Cov₀ i j x=greenCov ((R x).outside s) (φ i) (φ j)) := by
      by_contra hn
      exact hx (hN hn)
    exact hh
  have hEgood (x : Ω) (hx : x∈E) := (hEx x hx).1
  let M (i : Fin 3) (t : ℝ≥0) := E.indicator (fun x=>stoppedPhysicalMode p C (R x) (u t x) i)
  have hUT (x : Ω) (hx : x∈E) : (T x:ℝ)=(R x).exitTime V-s := by
    rw [show T x=((planeContinuous (R x)).exitTime V-s).toNNReal from rfl,
      planeContinuous,if_pos (hEgood x hx).1,Real.coe_toNNReal _ (sub_nonneg.2 (hEgood x hx).2.2.2)]
  have huOn (x : Ω) (hx : x∈E) : MapsTo (fun t : ℝ≥0=>u t x) univ (Icc s ((R x).exitTime V)) := by
    intro t _
    refine ⟨le_add_of_nonneg_right (min t (T x)).2,?_⟩
    have ht := NNReal.coe_le_coe.2 (min_le_right t (T x))
    rw [hUT x hx] at ht
    dsimp [u]
    linarith
  have hMc (i : Fin 3) (x : Ω) : Continuous (M i · x) := by
    by_cases hx:x∈E
    · have h := continuousOn_stoppedPhysicalMode (hEgood x hx).2.2.2 (hEgood x hx).2.2.1.1 (hEgood x hx).1 p C i
      have hc : Continuous (fun t : ℝ≥0=>u t x) := continuous_const.add (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
      have hc' := h.comp hc.continuousOn (huOn x hx)
      simpa [M,hx,Function.comp_def] using continuousOn_univ.1 hc'
    · simpa [M,hx] using (continuous_const : Continuous (fun _ : ℝ≥0=>(0:ℝ)))
  have hMad (i : Fin 3) : StronglyAdapted F (M i) := by
    intro t
    apply Measurable.stronglyMeasurable
    obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictMono_tendsto (t:ℝ)
    let v (n : ℕ) := (q n:ℝ).toNNReal
    have hv (n : ℕ) : v n≤t := Real.toNNReal_le_iff_le_coe.2 (hqt n).le
    have hvm (n : ℕ) : Measurable[F t] (E.indicator (fun x=>Z (v n) x (φ i))) :=
      ((hZr (v n) i).mono (F.mono (hv n)) le_rfl).indicator (F.mono bot_le _ hE)
    letI := F t
    apply measurable_of_tendsto_metrizable hvm
    apply tendsto_pi_nhds.2
    intro x
    have ht : Tendsto v atTop (𝓝 t) := by
      have hh := continuous_real_toNNReal.continuousAt.tendsto.comp hq
      simpa [v,Real.toNNReal_coe,Function.comp_def] using hh
    have hc := (hMc i x).continuousAt.tendsto.comp ht
    apply hc.congr
    intro n
    by_cases hx:x∈E
    · simp [M,hx,v,(hEx x hx).2.1 (q n) i]
    · simp [M,hx]
  -- The covariance and driver bracket are read from the same stopped law.
  let W (t : ℝ≥0) (x : Ω) := if hx:x∈E then win ((R x).outside (u t x)) else dWin
  have hWpt (t : ℝ≥0) (x : Ω) (hx : x∈E) : points (W t x)=(R x).outside (u t x) := by
    have hg := N30_1PastGeometry.geometricTo_mono (hEgood x hx).2.2.1.1 (huOn x hx (mem_univ t)).2
    rw [show W t x=win ((R x).outside (u t x)) from dif_pos hx]
    exact (isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl.interior_eq
  have hW (t : ℝ≥0) (x : Ω) : ZBAdmissible (W t x) ∧ (points (W t x)).Nonempty := by
    by_cases hx:x∈E
    · have hg := N30_1PastGeometry.geometricTo_mono (hEgood x hx).2.2.1.1 (huOn x hx (mem_univ t)).2
      have hW' := trace_zbAdmissible_to hg
      have he : W t x=⟨(R x).outside (u t x),(isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl⟩ := TopologicalSpace.Opens.ext (hWpt t x hx)
      refine ⟨he.symm ▸ hW',?_⟩
      refine ⟨((B+1:ℝ):ℂ),?_⟩
      rw [hWpt t x hx]
      intro hz
      have hh := (stopped_capacity_upper hV (hEgood x hx).2.1 (hEgood x hx).2.2.1 hB hVB).2 _ (huOn x hx (mem_univ t)).2 hz
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<B+1)] at hh
      linarith
    · rw [show W t x=dWin from dif_neg hx]
      exact ⟨N21_1Pair.diskWin_admissible,⟨0,by rw [N21_1Pair.points_diskWin]; simp [IGBlueprint.D]⟩⟩
  let Cov (i j : Fin 3) (t : ℝ≥0) (x : Ω) := greenCov (points (W t x)) (φ i) (φ j)
  have hCinit (i j : Fin 3) : StronglyMeasurable[F 0] (Cov i j 0) := by
    have he : Cov i j 0=fun x=>if x∈E then Cov₀ i j x else greenCov (points dWin) (φ i) (φ j) := by
      funext x
      by_cases hx:x∈E
      · have ht : u 0 x=s := by simp [u]
        simp only [Cov,hWpt 0 x hx,ht,if_pos hx]
        exact ((hEx x hx).2.2 i j).symm
      · simp [Cov,W,hx]
    rw [he]
    exact (Measurable.ite hE (hCov₀ i j) measurable_const).stronglyMeasurable
  have hCinitB (i j : Fin 3) : ∀ᵐ x∂P,|Cov i j 0 x|≤D := by
    filter_upwards [hEae,hBound] with x hx hb
    have ht : u 0 x=s := by simp [u]
    simpa [Cov,hWpt 0 x hx,ht,φ,tests] using (hb i j).2
  have hCinitI (i j : Fin 3) : Integrable (Cov i j 0) P :=
    Integrable.of_bound ((hCinit i j).mono (F.le 0)).aestronglyMeasurable D
      ((hCinitB i j).mono fun _ hx=>by simpa [Real.norm_eq_abs] using hx)
  let d (u : ℝ) (x : Ω) : Fin 3→ℝ := ![1,Real.exp (s+u)*Real.cos ((planeContinuous (R x)).U (s+u))*C,
    -Real.exp (s+u)*Real.sin ((planeContinuous (R x)).U (s+u))*C]
  let density (i j : Fin 3) (u : ℝ) (x : Ω) :=
    if x∈E ∧ u∈Icc 0 (T x:ℝ) then d u x i*d u x j else 0
  have hDrop (i j : Fin 3) (t : ℝ≥0) (x : Ω) : Cov i j 0 x-Cov i j t x=Semimart.Ab density i j t x := by
    by_cases hx:x∈E
    · have h := stopped_three_mode_clock hV (hEgood x hx).2.1 (hEgood x hx).2.2.1 (hEgood x hx).2.2.2
        hB hVB hδ hδB a.continuous has har a f g ha has har hfr hgi t i j
      have hT' : T x=((R x).exitTime V-s).toNNReal := by rw [show T x=((planeContinuous (R x)).exitTime V-s).toNNReal from rfl,
        planeContinuous,if_pos (hEgood x hx).1]
      have hgeom (t : ℝ≥0) := N30_1PastGeometry.geometricTo_mono (hEgood x hx).2.2.1.1 (huOn x hx (mem_univ t)).2
      have ht : u 0 x=s := by simp [u]
      change greenCov (points (W 0 x)) (φ i) (φ j)-greenCov (points (W t x)) (φ i) (φ j)=_
      rw [hWpt 0 x hx,hWpt t x hx,←planeCross_eq_greenCov (hgeom 0),←planeCross_eq_greenCov (hgeom t)]
      change planeCross (R x) (u 0 x) (tests i) (tests j)-planeCross (R x) (u t x) (tests i) (tests j)=_
      rw [ht]
      dsimp [Semimart.Ab,u,density,d,tests,C,φ]
      rw [hT',planeContinuous,if_pos (hEgood x hx).1]
      simpa [hx,Set.indicator_apply] using h
    · simp [Cov,W,hx,Semimart.Ab,density]
  obtain ⟨hU,_,hUc,_,_⟩ := stopped_angles_read hR s (hGood.mono fun _ hx=>hx.1)
  obtain ⟨hℓ,_,_,_⟩ := stopped_center_read hR V p s (hGood.mono fun _ hx=>⟨hx.1,hx.2.1,hx.2.2.2⟩)
  have hAb : ∀ i j,StronglyAdapted F (fun t x=>Semimart.Ab density i j t x) := by
    have h := stopped_bracket_read hℓ hU hUc hE s C
    intro i j t
    convert h i j t using 2
    funext x
    unfold Semimart.Ab
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v∈Icc (0:ℝ) (t:ℝ) := (uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)) ▸ hv
    simp only [density,d,Real.coe_toNNReal _ hv'.1]
    by_cases hx : x∈E ∧ v∈Icc 0 (T x:ℝ)
    · rw [if_pos hx]
    · rw [if_neg hx]
  have hC (i j : Fin 3) (t : ℝ≥0) : StronglyMeasurable[F t] (Cov i j t) := by
    have he : Cov i j t=fun x=>Cov i j 0 x-Semimart.Ab density i j t x := funext fun x=>by linarith [hDrop i j t x]
    rw [he]
    exact ((hCinit i j).mono (F.mono bot_le)).sub (hAb i j t)
  refine ⟨E,hE,hEae,hEgood,M,hMc,fun x hx t i=>indicator_of_mem hx _,?_⟩
  have hh := field_bracket_martingales hA hRead hG φ hφΘ M W density hW hMad
    (fun i j t=>((hMad i t).mul (hMad j t)).add (hC i j t)) hCinit hCinitI
  have hKernel : ∀ t,∃ L : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel L,∃ Z : MarkedHistory→PlaneField,
      Given P (A t) G L ∧
      (∀ ψ : PlaneTest,tsupport ψ⊆Θ→∀ᵐ x∂P,(L (A t x)).map (fun g=>g ψ)=
        gaussianReal (Z (A t x) ψ) (greenCov (points (W t x)) ψ ψ).toNNReal) ∧
      ∀ i,∀ᵐ x∂P,Z (A t x) (φ i)=M i t x := by
    intro t
    refine ⟨K t,hK t,M₀ t,hGiven t,?_,?_⟩
    · intro ζ hζ
      filter_upwards [hEae,hu t,hEval t ζ hζ] with x hx hu' he
      rw [hWpt t x hx,hu']
      exact he
    · intro i
      filter_upwards [hEae,hMean t] with x hx hh
      simpa [M,hx] using hh i
  have hBound' : ∀ i,∃ D E : ℝ,0≤D ∧ 0≤E ∧ ∀ᵐ x∂P,|M i 0 x|≤D ∧ Cov i i 0 x≤E := by
    intro i
    refine ⟨D,D,hD,hD,?_⟩
    filter_upwards [hBound,hEae,hMean 0,hCinitB i i] with x hb hx hm hc
    refine ⟨?_,(le_abs_self _).trans hc⟩
    rw [show M i 0 x=M₀ 0 (A 0 x) (φ i) by simpa [M,hx] using (hm i).symm]
    exact (hb i i).1
  have hResult := hh hKernel hBound' hDrop
  refine ⟨hResult.1,?_⟩
  intro i j
  convert hResult.2 i j using 1
  funext t x
  congr 1
  unfold Semimart.Ab
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only [density,d]
  by_cases hx : x∈E ∧ v∈Icc 0 (T x:ℝ)
  · rw [if_pos hx,if_pos hx]
  · rw [if_neg hx,if_neg hx]

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteSampleCode -/
section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Encode the actual ray while retaining the entire sampled plane
field. Decoding is an exact sigma-finite realization of the original
joint law in a standard Borel space. -/
theorem absolute_sample_code {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteCompletedRayLaw -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 QuantumZipper.RS
open InteractingSLE.Sec2.Assembly (PCode)

/-- Use the standard Borel continuous-ray code to couple the common
completed center and gap law and identify the actual ray marginal. -/
theorem absolute_completed_ray_law {Θ : Set ℂ} {p : Seed} {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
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
  obtain ⟨hQ,hDecode⟩ := absolute_sample_code hJ' hvol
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteSlabKernel -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Every finite early-center restriction retains the full conditional
field law at every later truncated capacity. -/
theorem absolute_slab_kernel {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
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
          (∀ φ : PlaneTest,tsupport φ⊆Θ→∀ᵐ x∂P,(K (R x)).map (fun g=>g φ)=gaussianReal (M (R x) φ)
            (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
          ∀ᵐ x∂P,x.1.hasBanks p (τ x.1) ∧ Represents (M (R x)) Θ (x.1.mean p (τ x.1)) := by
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
  obtain ⟨_,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 τ hτ (ae_of_all _ fun _=>min_le_right _ _)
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
  · intro φ hφ
    filter_upwards [hPac.ae_le (hChar φ hφ),hPac.ae_le hHR] with x hx hr
    change H x=R x at hr
    rwa [←hr]
  · filter_upwards [hPac.ae_le hRep,hPac.ae_le hHR] with x hx hr
    change H x=R x at hr
    rwa [←hr]

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteSlabExpCompletion -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- On each finite early-center slab the actual stopped absolute
center is Brownian in the marked filtration, with a continuation
independent of the initial marked observation. -/
theorem absolute_slab_exp_completion {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
    let hPc : ∀ᵐ x∂P,x.1∈planeCont := (absolute_slab_kernel hJ hs hCenter hab).2.1.ae_le
      (hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1)
    let F₀ := absoluteExitFiltration P Prod.fst hPc
    let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
      ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
    let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
    let N (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
    IsFilteredBrownianReal (prodFiltration F 𝓦)
      (complNoise (fun t x=>N t x-N 0 x) (fun t x=>min t (T x)) β) (P.prod Q) := by
  intro C P hPc F₀ F T N
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_kernel hJ hs hCenter hab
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
    obtain ⟨hL,hLaw⟩ := given_center_ext p hB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      (hGeom t) (hGiven t) (hChar t (planeTest ψ) (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp)) ((hRep t).mono fun _ hx=>hx.2)
      (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp)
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1CompletedCenterRestartSlab -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar LQGMetric

attribute [local irreducible] completedAbsoluteCenter

/-- The normalized actual center-slab law has the independent completed
Brownian future jointly with its two initial angular coordinates. -/
theorem completed_center_restart_slab {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  obtain ⟨hP₀,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hlb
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
    absolute_slab_exp_completion hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1CompletedCenterRestart -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar LQGMetric

attribute [local irreducible] completedAbsoluteCenter

/-- The common completed center has an independent full Brownian
innovation at every uniformly early deterministic cut, jointly with
the center and initial sided gap at that cut. -/
theorem completed_center_restart {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  obtain ⟨hP₀,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hlb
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
  exact completed_center_restart_slab hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hvar hν hW hW0 hlb

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteCompletedCenterCut -/
section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer

/-- Forgetting the initial gap in the actual independent restart
gives the common completed center path law at a deterministic cut. -/
theorem absolute_completed_center_cut {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  obtain ⟨hHm,hLaw⟩ := completed_center_restart hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hν hW hW0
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteRayUniquenessPassive -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer

attribute [local irreducible] completedAbsoluteCenter

theorem absolute_ray_uniqueness_passive {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  have hCut (s : ℝ) (h : s≤base) := absolute_completed_center_cut hJ (hs s h) (hCenter s h)
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har (by linarith : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s) hν hW hW0
  have hCut' (s : ℝ) (h : s≤base) := absolute_completed_center_cut hJ' (hs' s h) (hCenter' s h)
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har (by linarith : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s) hν hW hW0
  have hLaw := completed_center_path_law hCm hCm (fun s h=>(hCut s h).2) (fun s h=>(hCut' s h).2)
  let X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ := fun _ _=>0
  let F (c : ℝ→ℝ) (t : ℝ) := (c t,(0:ℝ))
  have hF : Measurable F := Measurable.of_eval fun t=>(measurable_pi_apply t).prodMk measurable_const
  have hPath := congrArg (fun m : Measure (ℝ→ℝ)=>m.map F) hLaw
  rw [Measure.map_map hF (Measurable.of_eval hCm),Measure.map_map hF (Measurable.of_eval hCm)] at hPath
  have hPre (J₀ : Measure (PlaneRay×PlaneField)) (hJ₀ : AbsoluteExtLaw Θ p V J₀) :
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
  refine ⟨absolute_completed_ray_law hJ hJ' (hCenter' base le_rfl) hCm (fun _=>measurable_const)
    hCm (fun _=>measurable_const) hCc (fun _=>continuous_const) hCc (fun _=>continuous_const)
    (hPre J hJ) (hPre J' hJ') hPath (hCut' base le_rfl).1, X,hPre J hJ,?_⟩
  exact fun _ _=>ae_of_all _ fun _ hn=>False.elim (hn hρ)

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteCompletedGapRead -/
section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter gapPath

/-- All canonical completions retain the actual pre-exit angles. -/
theorem absolute_completed_gap_prefix {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteCompletedGapRead -/
section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter gapPath

/-- The actual exit-future certificate and pre-exit integral
identify the entire continued gap at any earlier admissible cut. -/
theorem absolute_completed_gap_good {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteExitFuture -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] gapPath

/-- The independent future of the bilateral sample at the actual exit
has the canonical gap certificate for the actual exit angle. -/
theorem absolute_exit_future {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteCompletedGap -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter

/-- Continue the actual stopped gap using the same bilateral sample
as the completed center, preserving every genuine early-cut equation. -/
theorem exists_absolute_completed_gap {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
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
  obtain ⟨H,hH,hNoise,hEvent⟩ := absolute_exit_future hp hJ hν
  let X (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := canonicalExtendedGap p V z.1.1 (H z) t
  have hXm (t : ℝ) : Measurable (X t) :=
    (measurable_canonicalExtendedGap p hp V t).comp (measurable_fst.fst.prodMk hH)
  have hXc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>X t z) :=
    continuous_canonicalExtendedGap p hp V z.1.1 (H z)
  refine ⟨X,hXm,hXc,absolute_completed_gap_prefix hp hJ H,?_⟩
  intro s hs hForce
  exact absolute_completed_gap_good hp hJ H hNoise hEvent hs hForce

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteCompletedRestartData -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS
open InteractingSLE InteractingSLE.WholeField LQGMetric

/-- Use the common bilateral continuation to obtain the actual
Brownian restart of each center-gap pair at every early cut. -/
theorem absolute_completed_restart_data {Θ : Set ℂ} {p : Seed} (hp : p.good)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hForce : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  obtain ⟨X,hX,hXc,hPre,hGap⟩ := exists_absolute_completed_gap hp hJ hν
  refine ⟨X,hX,hXc,hPre,?_⟩
  intro s h
  have hvar' : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s := by linarith
  let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
  let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
    ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  let H := toCPath F hFc
  obtain ⟨hHm,hLaw⟩ := completed_center_restart hJ (hs s h) (hCenter s h)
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteSlabForce -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Every center slab satisfies the actual force equation and reciprocal
integrability through its compact exit, by localization of the
conditional Gaussian first-mode martingales. -/
theorem absolute_slab_force {Θ : Set ℂ} {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_kernel hJ hs hCenter hlr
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
  have hΘt : ∀ i : Fin 3,tsupport (planeTest (![a,f,g] i))⊆Θ := by
    intro i
    fin_cases i
    · exact planeTest_sub hB hδB a has
    · exact planeTest_sub hB hδB f (fun z hz=>by rw [hfr,has z hz,zero_mul])
    · exact planeTest_sub hB hδB g (fun z hz=>by rw [hgi,has z hz,zero_mul])
  letI := hK 0
  obtain ⟨E,hE,hUnion,hBound⟩ := initial_mode_localization (P:=P) (K:=K 0) (hA 0) (hM 0) φ
  let S (n : ℕ) := A 0 ⁻¹' E n
  have hSm (n : ℕ) : MeasurableSet (S n) := hA 0 (hE n)
  have hSU : ⋃ n,S n=univ := by
    change (⋃ n,A 0 ⁻¹' E n)=univ
    rw [←preimage_iUnion,hUnion,preimage_univ]
  have hCov (i j : Fin 3) : ∀ᵐ x∂P,kernelEvalCov (K 0) (M 0) (φ i) (φ j) (A 0 x)=
      greenCov (x.1.outside s) (φ i) (φ j) := by
    filter_upwards [hGood,hEval 0 (φ i) (hΘt i),hEval 0 (φ j) (hΘt j),hEval 0 (φ i+φ j) (ts_add _ _ (hΘt i) (hΘt j))] with x hx ha hb hc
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
      (fun t ζ hζ=>hQac.ae_le (hEval t ζ hζ)) (fun t=>hQac.ae_le ((hRep t).mono fun _ h=>h.2))
      (Nat.cast_nonneg n) hBnd
  have hForce := modes_force_localization (P:=Q) measurable_fst hp hu hV s hB hVB hC
    (hQac.ae_le hGood) E₀ hE₀ hEa hEg N hNc hNread hMart hBracket
  filter_upwards [hForce,hQac.ae_le hGood] with x hx hg
  simpa only [planeContinuous,if_pos hg.1] using hx

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteForce -/
section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The force equation on normalized center slabs is an almost-sure
equation of the full sigma-finite absolute intensity. -/
theorem absolute_force {Θ : Set ℂ} {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  have h := absolute_slab_force hp hu hJ hs hCenter hV hB hVB hδ hδB a f g ha has har hfr hgi hC
    (show -(n+1:ℝ)<n+1 by linarith)
  have hEq : J.restrict (E n)=c • (c⁻¹ • J.restrict (E n)) := by
    rw [smul_smul,ENNReal.mul_inv_cancel hc0 hct,one_smul]
  rw [hEq]
  exact Measure.smul_absolutelyContinuous.ae_le h

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteRayUniquenessActive -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer

attribute [local irreducible] completedAbsoluteCenter

theorem absolute_ray_uniqueness_active {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  have hForce (s : ℝ) (h : s≤base) := absolute_force hp hu hJ (hs s h) (hCenter s h)
    hV hB hVB hδ.le hδB a f g ha has har hfr hgi hC
  have hForce' (s : ℝ) (h : s≤base) := absolute_force hp hu hJ' (hs' s h) (hCenter' s h)
    hV hB hVB hδ.le hδB a f g ha has har hfr hgi hC
  obtain ⟨hVol,X,hX,hXc,hPre,hCut⟩ := absolute_completed_restart_data hp hJ hs hCenter hForce
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har hvar hν hW hW0
  obtain ⟨hVol',Y,hY,hYc,hPre',hCut'⟩ := absolute_completed_restart_data hp hJ' hs' hCenter' hForce'
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har hvar hν hW hW0
  have hRest := completed_stationary_restart hp.1 hp.2 hW hW0 hCm hX hVol hCut
  have hRest' := completed_stationary_restart hp.1 hp.2 hW hW0 hCm hY hVol' hCut'
  have hLaw := absolute_completed_path_law hp.1 hp.2 (c₀:=1) hCm hX hCm hY
    (fun s h=>by simpa only [one_mul] using hRest s h) (fun s h=>by simpa only [one_mul] using hRest' s h)
  refine ⟨absolute_completed_ray_law hJ hJ' (hCenter' base le_rfl) hCm hX hCm hY hCc hXc hCc hYc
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteRayUniqueness -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer

attribute [local irreducible] completedAbsoluteCenter

/-- Every absolute compact-exit prescription with the common center
intensity has the same stopped ray law. Retain one complete angle
realization for the subsequent conditional field comparison. -/
theorem absolute_ray_uniqueness {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
  · exact absolute_ray_uniqueness_passive hp hJ hJ' hs hs' hCenter hCenter' hV hB hVB hδ hδB a f g ha0 ha has har hfr hgi hC hvar hν hW hW0 hρ
  · exact absolute_ray_uniqueness_active hp hJ hJ' hs hs' hCenter hCenter' hV hB hVB hδ hδB a f g ha0 ha has har hfr hgi hC hvar hν hW hW0 hρ

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteSlabMeanZero -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- Equal stopped ray laws with the actual conditional Gaussian field
data have the same tested conditional mean at each finite horizon
when the test was outside the initial hull. -/
theorem absolute_slab_mean_zero {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
    (φ : PlaneTest) (hφΘ : tsupport φ⊆Θ) (hSupport : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s)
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
    (∀ t (ζ : PlaneTest),tsupport ζ⊆Θ→∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g ζ)=
      gaussianReal (M t (A t x.1) ζ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) ζ ζ).toNNReal)→
    (∀ t (ζ : PlaneTest),tsupport ζ⊆Θ→∀ᵐ x∂Q,(L t (A t x.1)).map (fun g=>g ζ)=
      gaussianReal (N t (A t x.1) ζ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) ζ ζ).toNNReal)→
    (∀ᵐ x∂P,Represents (M 0 (A 0 x.1)) Θ (x.1.mean p s))→
    (∀ᵐ x∂Q,Represents (N 0 (A 0 x.1)) Θ (x.1.mean p s))→
    (∀ t,∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
      greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1)→
    (∀ t,∀ᵐ x∂Q,N t (A t x.1) (planeTest ψ)=c t x.1)→
    Integrable (fun x=>x.2 φ) P→Integrable (fun x=>x.2 φ) Q→
    ∀ t,∀ᵐ x∂P,M t (A t x.1) φ=N t (A t x.1) φ := by
  intro P A c v hLaw hGivenP hGivenQ hCharP hCharQ hRepP hRepQ hCP hCQ hiP hiQ
  obtain ⟨hP,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hab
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
    have hp := conditional_field_mean ((hA t).comp measurable_fst) (K t) (hGivenP t) φ hiP (hCharP t φ hφΘ)
    have hq := conditional_field_mean ((hA t).comp measurable_fst) (L t) (hGivenQ t) φ hiQ (hCharQ t φ hφΘ)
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
    have hGP (ζ : PlaneTest) (hζ : tsupport ζ⊆Θ) : ∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g ζ)=
        gaussianReal (M t (A t x.1) ζ) (greenCov (points (W t x.1)) ζ ζ).toNNReal := by
      filter_upwards [hW t,hCharP t ζ hζ] with x hx hh
      rwa [hx.1]
    have hGQ (ζ : PlaneTest) (hζ : tsupport ζ⊆Θ) : ∀ᵐ x∂Q,(L t (A t x.1)).map (fun g=>g ζ)=
        gaussianReal (N t (A t x.1) ζ) (greenCov (points (W t x.1)) ζ ζ).toNNReal := by
      filter_upwards [hWQ t,hCharQ t ζ hζ] with x hx hh
      rwa [hx.1]
    have hv : ∀ᵐ x∂P,greenCov (points (W t x.1)) (planeTest ψ) (planeTest ψ)=v t x.1 := by
      filter_upwards [hW t,hCP t] with x hx hh
      rw [hx.1]
      exact hh.2
    obtain ⟨z,c',hz,hc,hzP,htP,htQ⟩ := common_plane_twist_read hCont hLaw (hA t) (W t)
      ((hW t).mono fun _ hx=>hx.2) ((hWQ t).mono fun _ hx=>hx.2)
      (K t) (L t) (hGivenP t) (hGivenQ t) (hM t) (hN t) hGP hGQ
      φ (planeTest ψ) hφΘ (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp) hiP hiQ (c t) (v t) ((hCP t).mono fun _ hx=>hx.1) (hCQ t) hv a₀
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
      (A:=fun e=>Represents (N 0 (A 0 e)) Θ (e.mean p s)) hRepQ
    filter_upwards [hRepP,h,hPac.ae_le hSupport] with x hp hq hsx
    exact sub_eq_zero.2 ((hp φ hφΘ).trans (hq φ hφΘ).symm)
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
    absolute_slab_exp_completion hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1CanonicalMarkedClock -/
section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Use the same record function on any absolute law. The original
conditional kernels and means apply to this canonical version. -/
theorem absolute_slab_canonical_kernel {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    {a b : ℝ} (hab : a<b) :
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict
      ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)
    IsProbabilityMeasure P ∧ P≪J ∧
    ∀ t : ℝ≥0,∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,
      ∃ M : MarkedHistory→PlaneField,Measurable M ∧
        Given P (canonicalMarkedClock V s t ∘ Prod.fst) Prod.snd K ∧
        (∀ φ : PlaneTest,tsupport φ⊆Θ→∀ᵐ x∂P,(K (canonicalMarkedClock V s t x.1)).map (fun g=>g φ)=
          gaussianReal (M (canonicalMarkedClock V s t x.1) φ)
            (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) φ φ).toNNReal) ∧
        ∀ᵐ x∂P,x.1.hasBanks p (min (s+t) (x.1.exitTime V)) ∧
          Represents (M (canonicalMarkedClock V s t x.1)) Θ
            (x.1.mean p (min (s+t) (x.1.exitTime V))) := by
  intro P
  obtain ⟨hP,hPac,hK⟩ := absolute_slab_kernel hJ hs hCenter hab
  refine ⟨hP,hPac,?_⟩
  intro t
  obtain ⟨A,hA,hObs,K,hK,M,hM,hGiven,hChar,hRep⟩ := hK t
  have hEq : A=ᵐ[P] canonicalMarkedClock V s t∘Prod.fst := by
    filter_upwards [hObs,hPac.ae_le hJ.2.1] with x hx hg
    change A x=canonicalMarkedClock V s t x.1
    rw [canonicalMarkedClock_eq V s t (continuous_stopped_plane hg.1 hg.2.1)]
    exact hx
  refine ⟨K,hK,M,hM,RMk.given_congr hGiven hEq EventuallyEq.rfl,?_,?_⟩
  · intro φ hφ
    filter_upwards [hEq,hChar φ hφ] with x hx hc
    change A x=canonicalMarkedClock V s t x.1 at hx
    rwa [←hx]
  · filter_upwards [hEq,hRep] with x hx hc
    change A x=canonicalMarkedClock V s t x.1 at hx
    rwa [←hx]

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1SlabMeanProcessData -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- On a finite slab the conditional center data and integrability
of every compact plane evaluation follow from the actual Gaussian law. -/
theorem slab_mean_process_data {Θ : Set ℂ} {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P₀)
    {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
      (∀ t (φ : PlaneTest),tsupport φ⊆Θ→∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g φ)=
        gaussianReal (M t (A t x.1) φ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) φ φ).toNNReal) ∧
      (∀ t,∀ᵐ x∂P,Represents (M t (A t x.1)) Θ
        (x.1.mean p (min (s+t) (x.1.exitTime V)))) ∧
      (∀ t,∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
        greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1 ∧ 0≤v t x.1) ∧
      ∀ φ : PlaneTest,Integrable (fun x=>x.2 φ) P := by
  intro P A c v
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_canonical_kernel hJ hs hCenter hab
  letI := hP
  choose K hK M hM hGiven hChar hRep using hKernel
  have hData (t : ℝ≥0) : ∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
      greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1 ∧ 0≤v t x.1 := by
    filter_upwards [hPac.ae_le hJ.2.1,hRep t] with x hx hm
    let u := min (s+t) (x.1.exitTime V)
    have hu : u≤x.1.exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hu
    exact center_eval_ext hg hm.2 hB hr hrB hδ hδr
      ((stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hu) ψ hψ0 hψ1 hsupp hrad
      (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp)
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
    filter_upwards [hData 0,hChar 0 α (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp),hPac.ae_le hs] with x hd hc hsx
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

end IGBlueprint.Lib.N22_1.Ext
end

/-! from N22_1AbsoluteSlabCharComparison -/
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS

/-- The actual terminal characteristic over every ray event agrees
on each normalized finite center slab for an initially exterior test. -/
theorem absolute_slab_char_comparison {Θ : Set ℂ} {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P₀)
    {p : Seed} (hp : p.good) {V : Window} {J J' : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    (hField' : J'.map Prod.snd=(P₀.prod volume).map (model 1 h))
    (hRay : J.map Prod.fst=J'.map Prod.fst)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hs' : ∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
    (φ : PlaneTest) (hφΘ : tsupport φ⊆Θ) (hSupport : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s)
    {a b : ℝ} (hab : a<b) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    let Q := (ENNReal.ofReal (b-a))⁻¹ • J'.restrict (C ⁻¹' Icc a b)
    ∀ S : Set PlaneRay,MeasurableSet S→
      ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂P=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂Q := by
  intro C P Q S hS
  obtain ⟨hP,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hab
  obtain ⟨hQ,hQac,_⟩ := absolute_slab_kernel hJ' hs' hCenter' hab
  letI := hP
  letI := hQ
  have hLaw : P.map Prod.fst=Q.map Prod.fst := by
    let E := (fun e=>centerValue e p s) ⁻¹' Icc a b
    have hE : MeasurableSet E := measurable_centerValue p s measurableSet_Icc
    change (((ENNReal.ofReal (b-a))⁻¹ • J.restrict (Prod.fst ⁻¹' E)).map Prod.fst)=
      (((ENNReal.ofReal (b-a))⁻¹ • J'.restrict (Prod.fst ⁻¹' E)).map Prod.fst)
    rw [Measure.map_smul,Measure.map_smul,←Measure.restrict_map measurable_fst hE,
      ←Measure.restrict_map measurable_fst hE,hRay] <;> exact measurable_fst.aemeasurable
  obtain ⟨K,M,hK,hM,hGivenP,hCharP,hRepP,hCP,hiP⟩ := slab_mean_process_data hh hJ hField hs hCenter
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hab
  obtain ⟨L,N,hL,hN,hGivenQ,hCharQ,hRepQ,hCQ,hiQ⟩ := slab_mean_process_data hh hJ' hField' hs' hCenter'
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hab
  let A (t : ℝ≥0) := canonicalMarkedClock V s t
  have hRP : ∀ᵐ x∂P,Represents (M 0 (A 0 x.1)) Θ (x.1.mean p s) := by
    filter_upwards [hRepP 0,hPac.ae_le hs] with x hx hsx
    simpa only [NNReal.coe_zero,add_zero,min_eq_left hsx] using hx
  have hRQ : ∀ᵐ x∂Q,Represents (N 0 (A 0 x.1)) Θ (x.1.mean p s) := by
    filter_upwards [hRepQ 0,hQac.ae_le hs'] with x hx hsx
    simpa only [NNReal.coe_zero,add_zero,min_eq_left hsx] using hx
  have hMean := absolute_slab_mean_zero hp hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hvar hab hν hPre hGap φ hφΘ hSupport K L M N hK hL hM hN hLaw hGivenP hGivenQ hCharP hCharQ hRP hRQ
    (fun t=>(hCP t).mono fun _ hx=>⟨hx.1,hx.2.1⟩) (fun t=>(hCQ t).mono fun _ hx=>hx.1) (hiP φ) (hiQ φ)
  let H := (Real.log B-s).toNNReal
  have hRead (J₀ : Measure (PlaneRay×PlaneField)) (hJ₀ : AbsoluteExtLaw Θ p V J₀) :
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
      (hCharQ H φ hφΘ)
  have hEq : ∀ᵐ x∂P,(K H (A H x.1)).map (fun g=>g φ)=(L H (A H x.1)).map (fun g=>g φ) := by
    filter_upwards [hCharP H φ hφΘ,hCharQ',hMean H] with x hp hq hm
    rw [hp,hq,hm]
  letI := hK H
  letI := hL H
  exact terminal_slab_char hCont hLaw (measurable_canonicalMarkedClock V s H) measurable_snd
    (hPac.ae_le (hRead J hJ)) (hQac.ae_le (hRead J' hJ')) (hGivenP H) (hGivenQ H) φ hEq S hS

end IGBlueprint.Lib.N22_1.Ext
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.Ext
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 QuantumZipper.RS QuantumZipper.CA.Koebe RadTransfer

theorem early_cuts_ext {U V : Window} (hV : exitWindow V U) (base R : ℝ) :
    ∃ (B δ s : ℝ) (a f g : TestOn puncPlane),
      0<B ∧ R≤B ∧ points V⊆closedBall 0 B ∧ 0<δ ∧ δ<B⁻¹ ∧
      (∀ z,0≤a z) ∧ (∫ z,a z)=1 ∧ (∀ z,δ<‖z‖→a z=0) ∧
      (∀ (c : Circle) z,a (c*z)=a z) ∧ (∀ z,f z=a z*z.re) ∧ (∀ z,g z=a z*z.im) ∧
      0<∫ z,a z*‖z‖^2 ∧ s<base ∧
      0<greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s ∧
      ∀ e : PlaneRay,e.stoppedAt V→e.admissibleTo (e.exitTime V)→s≤e.exitTime V := by
  obtain ⟨B₀,hB₀⟩ := (hV.2.2.1.isBounded.subset subset_closure).subset_closedBall (0:ℂ)
  let B := max (max B₀ 1) R
  have hB : 0<B := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hVB : points V⊆closedBall 0 B := hB₀.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨a,f,g,δ,hδ,hδB,ha0,ha,has,har,hfr,hgi,hC⟩ := exists_exterior_mode_tests hB
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.1 V.isOpen 0 hV.1
  let s := min (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹)-1
  refine ⟨B,δ,s,a,f,g,hB,le_max_right _ _,hVB,hδ,hδB,ha0,ha,has,har,hfr,hgi,hC,?_,?_,?_⟩
  · dsimp [s]
    linarith [min_le_left (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹),
      min_le_left base (Real.log (r*koebeCovConst))]
  · dsimp [s]
    linarith [min_le_right (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹)]
  · intro e he hg
    have h := capacity_lower_of_exit hr hrV he hg.1
    dsimp [s]
    linarith [min_le_left (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹),
      min_le_right base (Real.log (r*koebeCovConst))]

theorem center_marginal_ext {Θ : Set ℂ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : Measurable h)
    {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    (hField : J.map Prod.snd=(P.prod volume).map (model 1 h))
    (hV : 0∈points V) {B r δ s : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hvar : 0<greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s) :
    J.map (fun x=>centerValue x.1 p s)=volume := by
  have hΘ : tsupport (planeTest ψ)⊆Θ := planeTest_sub hB (hδr.trans_le hrB) ψ hsupp
  have hCont : ∀ᵐ x∂J,x.1∈planeCont := hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  -- The fixed time is a record stop even on an infinite intensity.
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.absolute (fun _=>s) := by
    refine ⟨aemeasurable_const,?_⟩
    intro t
    by_cases hst : s≤t
    · exact ⟨univ,MeasurableSet.univ,ae_of_all _ fun _=>by simp [hst]⟩
    · exact ⟨∅,@MeasurableSet.empty PlaneRay (observed (fun e : PlaneRay=>e.absolute t)),ae_of_all _ fun _=>by simp [hst]⟩
  obtain ⟨_,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 _ hτ hs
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
  obtain ⟨hGY,hLaw⟩ := given_center_ext p hB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hGeom hGiven (hChar (planeTest ψ) hΘ) (hRep.mono fun _ hx=>hx.2) hΘ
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

theorem joint_eq_window {Y : Window} {R : Type} [MeasurableSpace R]
    {J J' : Measure (R×Fld Y)} [SigmaFinite (J.map Prod.fst)]
    (hRay : J.map Prod.fst=J'.map Prod.fst)
    (hChar : ∀ c : CoordJ,∀ B : Set R,MeasurableSet B→J (Prod.fst ⁻¹' B)≠∞→
        ∫ x in Prod.fst ⁻¹' B,cis (x.2 (comb Y c))∂J=
          ∫ x in Prod.fst ⁻¹' B,cis (x.2 (comb Y c))∂J') :
    J=J' := by
  have hField (B : Set R) (hB : MeasurableSet B) (hBf : J (Prod.fst ⁻¹' B)≠∞) :
      (J.restrict (Prod.fst ⁻¹' B)).map Prod.snd=
        (J'.restrict (Prod.fst ⁻¹' B)).map Prod.snd := by
    have hBf' : J' (Prod.fst ⁻¹' B)≠∞ := by
      rw [←Measure.map_apply measurable_fst hB,←hRay,Measure.map_apply measurable_fst hB]
      exact hBf
    let P := J.restrict (Prod.fst ⁻¹' B)
    let Q := J'.restrict (Prod.fst ⁻¹' B)
    haveI : IsFiniteMeasure P := isFiniteMeasure_restrict.2 hBf
    haveI : IsFiniteMeasure Q := isFiniteMeasure_restrict.2 hBf'
    change P.map Prod.snd=Q.map Prod.snd
    apply fld_measure_eq_of_comb_char
    intro c
    change (∫ y,(cis∘fun g : Fld Y=>g (comb Y c)) y∂P.map Prod.snd)=
      ∫ y,(cis∘fun g : Fld Y=>g (comb Y c)) y∂Q.map Prod.snd
    rw [integral_map measurable_snd.aemeasurable ((N21_2.continuous_cis.measurable.comp (measurable_distOn_apply (comb Y c))).aestronglyMeasurable),
      integral_map measurable_snd.aemeasurable ((N21_2.continuous_cis.measurable.comp (measurable_distOn_apply (comb Y c))).aestronglyMeasurable)]
    exact hChar c B hB hBf
  let ν := J.map (Prod.fst : R×Fld Y→R)
  let S (n : ℕ) := spanningSets ν n×ˢ(univ : Set (Fld Y))
  have hSU : ⋃ n,S n=univ := by
    rw [←iUnion_prod_const,iUnion_spanningSets,univ_prod_univ]
  have hSf (n : ℕ) : J (S n)≠∞ := by
    have he : S n=Prod.fst ⁻¹' spanningSets ν n := by ext x; simp [S]
    rw [he]
    rw [←Measure.map_apply measurable_fst (measurableSet_spanningSets ν n)]
    exact (measure_spanningSets_lt_top ν n).ne
  refine Measure.ext_of_generateFrom_of_iUnion _ S generateFrom_prod.symm isPiSystem_prod hSU ?_ hSf ?_
  · intro n
    refine ⟨spanningSets ν n,measurableSet_spanningSets ν n,univ,?_,rfl⟩
    change MeasurableSet (univ : Set (Fld Y))
    exact MeasurableSet.univ
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    change MeasurableSet A at hA
    change MeasurableSet B at hB
    change J (A×ˢB)=J' (A×ˢB)
    -- Infinite ray rectangles follow by exhausting their first factor.
    let A₀ (n : ℕ) := A∩spanningSets ν n
    have hm (n : ℕ) : MeasurableSet (A₀ n) := hA.inter (measurableSet_spanningSets ν n)
    have hmono : Monotone A₀ := fun n m hnm=>inter_subset_inter_right _ (monotone_spanningSets ν hnm)
    have hU : ⋃ n,A₀ n=A := by simp [A₀,←inter_iUnion,iUnion_spanningSets]
    have hEq (n : ℕ) : J (A₀ n×ˢB)=J' (A₀ n×ˢB) := by
      have hfin : J (Prod.fst ⁻¹' A₀ n)≠∞ := by
        rw [←Measure.map_apply measurable_fst (hm n)]
        exact (measure_mono (inter_subset_right : A₀ n⊆spanningSets ν n)).trans_lt (measure_spanningSets_lt_top ν n) |>.ne
      have hh := congrArg (fun m : Measure (Fld Y)=>m B) (hField (A₀ n) (hm n) hfin)
      rw [Measure.map_apply measurable_snd hB,Measure.map_apply measurable_snd hB,
        Measure.restrict_apply (measurable_snd hB),Measure.restrict_apply (measurable_snd hB)] at hh
      have he : Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A₀ n=A₀ n×ˢB := by ext x; simp [and_comm]
      rwa [he] at hh
    have hMon : Monotone (fun n=>A₀ n×ˢB) := fun n m hnm=>Set.prod_mono (hmono hnm) Subset.rfl
    rw [←hU,iUnion_prod_const,hMon.measure_iUnion,hMon.measure_iUnion]
    simp_rw [hEq]

theorem uniqueExt : UniqueExt := by
  intro Ω _ P _ h hh p hp U V hV Θ hΘR J J' hJ hJ' hField hField' Y hYΘ hY0
  obtain ⟨R,hR⟩ := hΘR
  obtain ⟨B,δ,base,a,f,g,hB,hRB,hVB,hδ,hδB,ha0,ha,has,har,hfr,hgi,hMoment,_,hvar,hEarly⟩ :=
    early_cuts_ext hV 0 R
  haveI : Fact (∀ z : ℂ,B<‖z‖→z∈Θ) := ⟨fun z hz=>hR (hRB.trans_lt hz)⟩
  have hr : 0<B⁻¹ := inv_pos.2 hB
  have hs (s : ℝ) (h : s≤base) : ∀ᵐ x∂J,s≤x.1.exitTime V :=
    hJ.2.1.mono fun x hx=>h.trans (hEarly x.1 hx.1 hx.2.1)
  have hs' (s : ℝ) (h : s≤base) : ∀ᵐ x∂J',s≤x.1.exitTime V :=
    hJ'.2.1.mono fun x hx=>h.trans (hEarly x.1 hx.1 hx.2.1)
  have hv (s : ℝ) (h : s≤base) : 0<greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s := by linarith
  have hCenter (s : ℝ) (h : s≤base) := center_marginal_ext hh.measurable hJ hField hV.1 hB hVB
    hr le_rfl hδ hδB a ha0 ha has har (hs s h) (hv s h)
  have hCenter' (s : ℝ) (h : s≤base) := center_marginal_ext hh.measurable hJ' hField' hV.1 hB hVB
    hr le_rfl hδ hδB a ha0 ha has har (hs' s h) (hv s h)
  obtain ⟨Wm,hW,hBW,hW0⟩ := exists_wiener
  letI := hW
  let ν := Wm.prod Wm
  have hν (n : ℕ) : IsBrownianReal (entranceIncrement bilateralNoise n) ν :=
    isBrownianReal_entranceIncrement hBW.toIsPreBrownianReal n
  obtain ⟨hRay,X,hPre,hGap⟩ := absolute_ray_uniqueness hp hJ hJ' hs hs' hCenter hCenter'
    hV.1 hB hVB hδ hδB a f g ha0 ha has har hfr hgi hMoment.ne' hvar.le hν hBW hW0
  have hRayCenter : (J.map Prod.fst).map (fun e=>centerValue e p base)=volume := by
    rw [Measure.map_map (measurable_centerValue p base) measurable_fst]
    exact hCenter base le_rfl
  haveI : SigmaFinite (J.map Prod.fst) := by
    apply SigmaFinite.of_map _ (measurable_centerValue p base).aemeasurable
    rw [hRayCenter]
    infer_instance
  let G : PlaneRay×PlaneField→PlaneRay×Fld Y := fun z=>(z.1,restrictDist Y z.2)
  have hG : Measurable G := measurable_fst.prodMk ((measurable_restrictDist Y).comp measurable_snd)
  have hfst (μ : Measure (PlaneRay×PlaneField)) : (μ.map G).map Prod.fst=μ.map Prod.fst := by
    rw [Measure.map_map measurable_fst hG]
    rfl
  haveI : SigmaFinite ((J.map G).map Prod.fst) := by rw [hfst];infer_instance
  change J.map G=J'.map G
  apply joint_eq_window
  · rw [hfst,hfst]
    exact hRay
  intro c S hS hSf
  have hYtop : Y≤(⊤:Window) := le_top
  let φ : PlaneTest := testIncl Y (⊤:Window) (comb Y c)
  have hφc : (φ:ℂ→ℝ)=comb Y c := coe_testIncl hYtop _
  have hφY : tsupport φ⊆points Y := by
    rw [hφc]
    exact (comb Y c).tsupport_subset
  have hφΘ : tsupport φ⊆Θ := hφY.trans hYΘ
  have hφ0 : (0:ℂ)∉tsupport φ := fun h=>hY0 (hφY h)
  have hPre' : J.map Prod.fst (S)≠∞ := by
    rw [←hfst,Measure.map_apply measurable_fst hS]
    exact hSf
  have hSJ : J (Prod.fst ⁻¹' S)≠∞ := by rwa [Measure.map_apply measurable_fst hS] at hPre'
  obtain ⟨s,hsbase,hSupport⟩ := exists_early_test_cut hV.1 φ hφ0 base
  have hSup : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s :=
    hJ.2.1.mono fun x hx=>(hSupport x.1 hx.1 hx.2.1).2
  have hAll : ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂J=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂J' := by
    refine slab_char_exhaustion hRay ((measurable_centerValue p s).comp measurable_fst) φ (fun n=>?_) S hS hSJ
    exact absolute_slab_char_comparison hh hp hJ hJ' hField hField' hRay
      (hs s hsbase.le) (hs' s hsbase.le) (hCenter s hsbase.le) (hCenter' s hsbase.le)
      hV.1 hB hVB hr le_rfl hδ hδB a ha0 ha has har (hv s hsbase.le).le hν hPre (hGap s hsbase.le)
      φ hφΘ hSup (show -(n+1:ℝ)<n+1 by linarith [show (0:ℝ)≤(n:ℝ) by positivity])
  have hco (μ : Measure (PlaneRay×PlaneField)) :
      ∫ x in Prod.fst ⁻¹' S,cis (x.2 (comb Y c))∂μ.map G=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂μ := by
    have hm : Measurable (fun x : PlaneRay×Fld Y=>cis (x.2 (comb Y c))) :=
      N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply _).comp measurable_snd)
    rw [setIntegral_map (measurable_fst hS) hm.aestronglyMeasurable hG.aemeasurable]
    rfl
  rw [hco,hco]
  exact hAll

end IGBlueprint.Lib.N22_1.Ext
end

/-! ## The transfer -/

namespace IGBlueprint.Lib.N22_1.Ext
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 N21_1Pair Complex
open IGBlueprint.Root80_5

theorem continuous_exterior {p : Seed} {U V : Window} {m : ℂ→ℝ} {J : Measure (ExitPair U)}
    (hJ : ExteriorPrescription p m V J) : ∀ᵐ x∂J,x.1∈planeCont := by
  filter_upwards [hJ.2.1] with x hx
  exact continuous_stopped_plane hx.1 hx.2.1

/-- Off a compact set with connected complement one is in the exterior of every trace inside it. -/
theorem compl_subset_exterior {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected Kᶜ)
    {e : PlaneRay} {s : ℝ} (h : e.trace s⊆K) : Kᶜ⊆e.exterior s := by
  intro z hz
  change pt z∈unboundedComp (e.trace s)
  have hinf : pole∈closure (pt '' Kᶜ) := by
    have ht : Tendsto (fun w : ℂ=>pt w) (cocompact ℂ) (𝓝 pole) := by
      have := (OnePoint.tendsto_coe_infty (X:=ℂ))
      rw [coclosedCompact_eq_cocompact] at this
      exact this
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [hK.compl_mem_cocompact] with w hw
    exact ⟨w,hw,rfl⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hs : IsPreconnected (insert pole (pt '' Kᶜ)) :=
    (hc.image pt hpt.continuousOn).subset_closure (subset_insert _ _) (insert_subset hinf subset_closure)
  have hsub : insert pole (pt '' Kᶜ)⊆(pt '' e.trace s)ᶜ := by
    rintro w (rfl|⟨v,hv,rfl⟩) ⟨u,hu,hq⟩
    · exact OnePoint.coe_ne_infty _ hq
    · have huv : u=v := OnePoint.coe_injective hq
      exact hv (h (huv ▸ hu))
  exact hs.subset_connectedComponentIn (mem_insert _ _) hsub (mem_insert_of_mem _ ⟨z,hz,rfl⟩)

def offK {K : Set ℂ} (hK : IsCompact K) : Window := ⟨Kᶜ,hK.isClosed.isOpen_compl⟩

/-- The exit certificates for an exterior law: the conditional field law is only known on tests
off the compact set, and there it is that of a Gaussian law which has the certificate. -/
theorem certificates_ext {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U V : Window} {K : Set ℂ} (hK : IsCompact K) (G : ExitSeamSetup U U K)
    (hV : exitWindow V U) (hKc : closure (points V)⊆K) (hKU : K⊆points U) (hc : IsPreconnected Kᶜ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {p : Seed} {J : Measure (ExitPair U)} (hJ : ExteriorPrescription p m V J)
    {τ : PlaneRay→ℝ} (hτ : exitStop V J τ) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    let H := fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))
    ∃ R : ExitPair U→MarkedHistory,Measurable R ∧ R=ᵐ[J] H ∧
      ∃ KK : Kernel MarkedHistory (Fld U),∃ _ : IsMarkovKernel KK,Given J R Prod.snd KK ∧
        ∀ᵐ x∂J,Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
          (P'.rnDeriv W'=ᵐ[W'] d) ∧
          ∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist G.A) id (G.planeGlue Lw) ∧
            (∃ MW : PlaneField,x.1.hasBanks p (τ x.1) ∧
              Represents MW (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
              ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
                W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
            ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ ((KK (R x)).map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  intro W₀ P₀ W' P' d H
  letI := hJ.1.1
  have ht := hτ.1.1.comp_aemeasurable (measurable_fst : Measurable (Prod.fst : ExitPair U→PlaneRay)).aemeasurable
  have hH : AEMeasurable H J := ht.prodMk (aemeasurable_absolute measurable_fst (continuous_exterior hJ) ht)
  let R := hH.mk H
  have hR := hH.measurable_mk
  have hHR : H=ᵐ[J] R := hH.ae_eq_mk
  obtain ⟨M,hM,hGreen⟩ := hJ.2.2 τ hτ
  have hG : GreenGivenOn J (readSigma J R) Prod.snd M (fun x=>points U\x.1.trace (τ x.1))
      (fun x=>x.1.exterior (τ x.1)) := by
    rw [←disk_readSigma_congr hHR]
    exact hGreen
  let KK := condDistrib Prod.snd R J
  have hGiven : Given J R Prod.snd KK := given_condDistrib hR.aemeasurable measurable_snd.aemeasurable
  have hKne : K.Nonempty := ⟨0,hKc (subset_closure hV.1)⟩
  have hAU : G.A≤U := G.A_U
  let Z : Window := G.A⊓offK hK
  have hZA : Z≤G.A := inf_le_left
  have hZU : Z≤U := hZA.trans hAU
  have hYZ : G.Y≤Z := fun z hz=>⟨G.Y_A hz,fun hzK=>hz.2 (self_subset_cthickening K hzK)⟩
  have hC (c : CoordJ) : ∀ᵐ x∂J,tsupport (testIncl Z U (comb Z c))⊆x.1.exterior (τ x.1)→
      (∫ T,cis (T (testIncl Z U (comb Z c)))∂KK (R x))=
        charGaussian (M x (testIncl Z U (comb Z c)))
          (greenCov (points U\x.1.trace (τ x.1)) (testIncl Z U (comb Z c)) (testIncl Z U (comb Z c))) := by
    have h1 := condExp_readSigma_condDistrib (P:=J) hR (measurable_snd (α:=PlaneRay)).aemeasurable
      (f:=fun T : Fld U=>cis (T (testIncl Z U (comb Z c))))
      (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)) (fun _=>(norm_cis _).le)
    filter_upwards [h1,hG.2.2 (testIncl Z U (comb Z c))] with x hx hy hs
    exact hx.symm.trans (hy hs)
  refine ⟨R,hR,hHR.symm,KK,inferInstance,hGiven,?_⟩
  filter_upwards [hJ.2.1,hτ.2,hM,ae_all_iff.2 hC] with x hx hb hMx hchar
  have he : x.1.admissibleTo (τ x.1) :=
    ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 hb,fun s t hst h₂=>hx.2.1.2 s t hst (h₂.trans hb)⟩
  have hTK : x.1.trace (τ x.1)⊆K := (stopped_trace_subset_closure hV.1 hx.1 hx.2.1 hb).trans hKc
  have hclosed := isClosed_trace x.1 (τ x.1) he.1.1 he.1.2.2.1
  have hopen : IsOpen (points U\x.1.trace (τ x.1)) := U.isOpen.sdiff hclosed
  let D := win (points U\x.1.trace (τ x.1))
  have hD : points D=points U\x.1.trace (τ x.1) := hopen.interior_eq
  have hDU : D≤U := fun z hz=>(hD ▸ hz : z∈points U\x.1.trace (τ x.1)).1
  obtain ⟨ξ,hξ,hξG,hξC⟩ := exists_ambient_zb_law hU hDU
  letI := hξ
  let Q : Measure (Fld U) := ξ.map (fun T=>T+M x)
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_fld (M x)).aemeasurable).2 inferInstance
  have hQChar (φ : Test U) : (∫ T,cis (T φ)∂Q)=charGaussian (M x φ) (greenCov (points D) φ φ) :=
    ambient_shift_char hξC (M x) φ
  obtain ⟨hW₀,_,hRN,_,W,hW,hWG,⟨MW,hMW,hEval⟩,c,hc0,hct,hSeam⟩ :=
    reverse_seam_law_with_proper hh G hK hKne hU hUne hm Lw hLw Lp hLp p (τ x.1) he hTK
      hMx hD hξG rfl hQChar
  letI := hW
  change (Q.map (restrictDist G.A)).withDensity (fun y=>(d y)⁻¹)=c • W.map (restrictDist G.A) at hSeam
  -- the conditional law and `Q` agree on `Z`
  have hKQ : (KK (R x)).map (restrictDist Z)=Q.map (restrictDist Z) := by
    haveI : IsProbabilityMeasure ((KK (R x)).map (restrictDist Z)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist Z).aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure (Q.map (restrictDist Z)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist Z).aemeasurable).2 inferInstance
    apply fld_measure_eq_of_comb_char
    intro c'
    have hm' : AEStronglyMeasurable (fun T : Fld Z=>cis (T (comb Z c'))) ((KK (R x)).map (restrictDist Z)) :=
      (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    have hm'' : AEStronglyMeasurable (fun T : Fld Z=>cis (T (comb Z c'))) (Q.map (restrictDist Z)) :=
      (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    rw [integral_map (measurable_restrictDist Z).aemeasurable hm',
      integral_map (measurable_restrictDist Z).aemeasurable hm'']
    simp only [restrictDist_apply]
    have hsupp : tsupport (testIncl Z U (comb Z c'))⊆x.1.exterior (τ x.1) := by
      have h1 : (testIncl Z U (comb Z c') : ℂ→ℝ)=(comb Z c' : ℂ→ℝ) := coe_testIncl hZU _
      rw [h1]
      exact ((comb Z c').tsupport_subset.trans inf_le_right).trans (compl_subset_exterior hK hc hTK)
    rw [hchar c' hsupp,hQChar,hD]
  -- the law on `A`
  have hdm : Measurable d := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist G.Y)
  let ρ : Fld Z→ℝ≥0∞ := fun z=>
    ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)) (restrictDist G.Y z))⁻¹
  have hρ : Measurable ρ := ((Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist G.Y)).inv
  have hρd : (fun y : Fld G.A=>(d y)⁻¹)=ρ∘restrictDist Z := by
    funext y
    change _=((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y))
      (restrictDist G.Y (restrictDist Z y)))⁻¹
    rw [InteractingSLE.GFF.restrictDist_restrictDist hYZ hZA]
    rfl
  have hmarg (μ : Measure (Fld U)) :
      ((μ.map (restrictDist G.A)).withDensity (fun y=>(d y)⁻¹)).map (restrictDist Z)=
        (μ.map (restrictDist Z)).withDensity ρ := by
    rw [hρd,map_withDensity_read (measurable_restrictDist Z) hρ,
      Measure.map_map (measurable_restrictDist Z) (measurable_restrictDist G.A)]
    congr 1
    exact congrArg (fun f=>μ.map f) (funext fun T=>InteractingSLE.GFF.restrictDist_restrictDist hZA hAU T)
  let KA := (KK (R x)).map (restrictDist G.A)
  let μ := c⁻¹ • KA.withDensity (fun y=>(d y)⁻¹)
  have hμZ : μ.map (restrictDist Z)=(W.map (restrictDist G.A)).map (restrictDist Z) := by
    rw [show μ=c⁻¹ • KA.withDensity (fun y=>(d y)⁻¹) from rfl,Measure.map_smul,hmarg,hKQ,←hmarg,
      hSeam,Measure.map_smul,smul_smul,ENNReal.inv_mul_cancel hc0 hct,one_smul]
    all_goals exact (measurable_restrictDist _).aemeasurable
  haveI : IsProbabilityMeasure (W.map (restrictDist G.A)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist G.A).aemeasurable).2 inferInstance
  have hμ : IsProbabilityMeasure μ := ⟨by
    have h1 := congrArg (fun ν : Measure (Fld Z)=>ν univ) hμZ
    simp only [Measure.map_apply (measurable_restrictDist Z) MeasurableSet.univ,preimage_univ] at h1
    rw [h1,Measure.map_apply (measurable_restrictDist G.A) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  -- the glued law
  set L := G.planeGlue Lw with hLdef
  have hψA : points G.A∩tsupport (fun z=>1-G.J.ψ z)⊆points G.Y := fun z hz=>
    ⟨hz.1,G.J.ψcomplement hz.2⟩
  have hYE : G.Y≤G.E := fun z hz=>hz.2
  let θ (i : CoordJ) : Test G.Y :=
    cutoff_test_to_window (U:=G.A) (A:=G.Y) (contDiff_const.sub G.J.ψsmooth) hψA (comb G.A i)
  let glue : Fld G.A×Fld G.E→PlaneField := glue_field (U:=⊤) (A:=G.A) (E:=G.E) G.J.ψsmooth
    (inter_subset_right.trans (G.J.ψside.trans G.J.Binner)) (inter_subset_right.trans G.J.ψcomplement)
  have hglue : Measurable glue := measurable_glue_field _ _ _
  have hL (a : Fld G.A) : L a=(Lw (restrictDist G.Y a)).map (fun b=>glue (a,b)) := by
    change ((Kernel.id ×ₖ Lw.comap (restrictDist G.Y) (measurable_restrictDist G.Y)).map glue) a=_
    rw [Kernel.map_apply _ hglue,Kernel.prod_apply,Kernel.id_apply,Kernel.comap_apply,
      Measure.dirac_prod,Measure.map_map hglue measurable_prodMk_left]
    rfl
  let good (y : Fld G.Y) := ∀ᵐ b∂Lw y,∀ i : CoordJ,b (testIncl G.Y G.E (θ i))=y (θ i)
  have hgood : MeasurableSet {y | good y} := by
    have hS : MeasurableSet {q : Fld G.Y×Fld G.E | ∀ i : CoordJ,q.2 (testIncl G.Y G.E (θ i))=q.1 (θ i)} := by
      rw [show {q : Fld G.Y×Fld G.E | ∀ i : CoordJ,q.2 (testIncl G.Y G.E (θ i))=q.1 (θ i)}=
        ⋂ i : CoordJ,{q | q.2 (testIncl G.Y G.E (θ i))=q.1 (θ i)} by ext q;simp]
      exact MeasurableSet.iInter fun i=>measurableSet_eq_fun
        ((measurable_distOn_apply _).comp measurable_snd) ((measurable_distOn_apply _).comp measurable_fst)
    have hf := Kernel.measurable_kernel_prodMk_left (κ:=Lw) hS.compl
    have heq : {y | good y}=(fun y=>Lw y (Prod.mk y ⁻¹'
        {q : Fld G.Y×Fld G.E | ∀ i : CoordJ,q.2 (testIncl G.Y G.E (θ i))=q.1 (θ i)}ᶜ))⁻¹' {0} := by
      ext y
      exact ae_iff
    rw [heq]
    exact hf (measurableSet_singleton 0)
  -- what retention of the observation says, coordinate by coordinate
  have hsum (a : Fld G.A) (b : Fld G.E) (i : CoordJ) :
      (restrictDist G.A (glue (a,b)) (comb G.A i)=a (comb G.A i))↔
        b (testIncl G.Y G.E (θ i))=a (testIncl G.Y G.A (θ i)) := by
    let cψ := cutoff_test_to_window (U:=(⊤:Window)) (A:=G.A) G.J.ψsmooth
      (inter_subset_right.trans (G.J.ψside.trans G.J.Binner)) (testIncl G.A ⊤ (comb G.A i))
    let cθ := cutoff_test_to_window (U:=(⊤:Window)) (A:=G.E) (contDiff_const.sub G.J.ψsmooth)
      (inter_subset_right.trans G.J.ψcomplement) (testIncl G.A ⊤ (comb G.A i))
    have h1 : restrictDist G.A (glue (a,b)) (comb G.A i)=a cψ+b cθ := by
      rw [restrictDist_apply]
      rfl
    have hco : (testIncl G.A ⊤ (comb G.A i) : ℂ→ℝ)=(comb G.A i : ℂ→ℝ) := coe_testIncl le_top _
    have h2 : cθ=testIncl G.Y G.E (θ i) := by
      apply DFunLike.coe_injective
      rw [coe_testIncl hYE]
      funext z
      change testIncl G.A ⊤ (comb G.A i) z*(1-G.J.ψ z)=comb G.A i z*(1-G.J.ψ z)
      rw [hco]
    have h3 : comb G.A i=cψ+testIncl G.Y G.A (θ i) := by
      apply DFunLike.coe_injective
      funext z
      change comb G.A i z=cψ z+testIncl G.Y G.A (θ i) z
      rw [coe_testIncl G.Y_A]
      change comb G.A i z=testIncl G.A ⊤ (comb G.A i) z*G.J.ψ z+comb G.A i z*(1-G.J.ψ z)
      rw [hco]
      ring
    rw [h1,h2]
    have h4 : a (comb G.A i)=a cψ+a (testIncl G.Y G.A (θ i)) := by
      rw [←map_add,←h3]
    rw [h4]
    exact add_right_inj _
  have hext (a a' : Fld G.A) (h : ∀ i : CoordJ,a' (comb G.A i)=a (comb G.A i)) : a'=a := by
    apply fld_ext
    intro φ
    obtain ⟨cc,hcc⟩ := exists_comb_tendsto φ
    have h1 := (a'.continuous.tendsto φ).comp hcc
    have h2 := (a.continuous.tendsto φ).comp hcc
    exact tendsto_nhds_unique (h1.congr fun n=>h (cc n)) h2
  have hYa (a : Fld G.A) (i : CoordJ) : restrictDist G.Y a (θ i)=a (testIncl G.Y G.A (θ i)) :=
    restrictDist_apply _ _ _
  haveI := hμ
  have hWA : ∀ᵐ a∂W.map (restrictDist G.A),∀ᵐ ω∂L a,restrictDist G.A ω=a := by
    have h1 := resample_retains_observation (P:=W.map (restrictDist G.A)) (Q:=W) (H:=id)
      (G:=restrictDist G.A) measurable_id (measurable_restrictDist G.A)
      (by rw [Measure.map_id]) L hWG
    exact Measure.ae_ae_of_ae_compProd h1
  have hgW : ∀ᵐ a∂W.map (restrictDist G.A),good (restrictDist G.Y a) := by
    filter_upwards [hWA] with a ha
    rw [hL] at ha
    have hb := ae_of_ae_map (hglue.comp measurable_prodMk_left).aemeasurable ha
    filter_upwards [hb] with b hb i
    rw [hYa]
    exact (hsum a b i).1 (by
      have hb' : restrictDist G.A (glue (a,b))=a := hb
      rw [hb'])
  have hgμ : ∀ᵐ a∂μ,good (restrictDist G.Y a) := by
    have hfac : (restrictDist G.Y : Fld G.A→Fld G.Y)=restrictDist G.Y∘restrictDist Z :=
      funext fun a=>(InteractingSLE.GFF.restrictDist_restrictDist hYZ hZA a).symm
    have hmY : μ.map (restrictDist G.Y)=(W.map (restrictDist G.A)).map (restrictDist G.Y) := by
      rw [hfac,←Measure.map_map (measurable_restrictDist G.Y) (measurable_restrictDist Z),
        ←Measure.map_map (measurable_restrictDist G.Y) (measurable_restrictDist Z),hμZ]
    have h1 : ∀ᵐ y∂(W.map (restrictDist G.A)).map (restrictDist G.Y),good y :=
      (ae_map_iff (measurable_restrictDist G.Y).aemeasurable hgood).2 hgW
    rw [←hmY] at h1
    exact ae_of_ae_map (measurable_restrictDist G.Y).aemeasurable h1
  have hret : ∀ᵐ a∂μ,∀ᵐ ω∂L a,restrictDist G.A ω=a := by
    filter_upwards [hgμ] with a ha
    rw [hL]
    refine (ae_map_iff (hglue.comp measurable_prodMk_left).aemeasurable
      (measurableSet_eq_fun (measurable_restrictDist G.A) measurable_const)).2 ?_
    filter_upwards [ha] with b hb
    apply hext
    intro i
    exact (hsum a b i).2 ((hb i).trans (hYa a i))
  -- the new law
  let W₁ : Measure PlaneField := μ.bind L
  have hW₁a (S : Set PlaneField) (hS : MeasurableSet S) : W₁ S=∫⁻ a,L a S∂μ :=
    Measure.bind_apply hS L.measurable.aemeasurable
  haveI hW₁ : IsProbabilityMeasure W₁ := ⟨by
    rw [hW₁a _ MeasurableSet.univ]
    simp⟩
  have hpairm : Measurable (fun ω : PlaneField=>(restrictDist G.A ω,ω)) :=
    (measurable_restrictDist G.A).prodMk measurable_id
  have hpair : W₁.map (fun ω=>(restrictDist G.A ω,ω))=μ ⊗ₘ L := by
    ext S hS
    rw [Measure.map_apply hpairm hS,hW₁a _ (hpairm hS),Measure.compProd_apply hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hret] with a ha
    refine measure_congr ?_
    filter_upwards [ha] with ω hω
    change ((restrictDist G.A ω,ω)∈S)=((a,ω)∈S)
    rw [hω]
  have hW₁A : W₁.map (restrictDist G.A)=μ := by
    have h1 := congrArg (Measure.map Prod.fst) hpair
    rw [Measure.map_map measurable_fst hpairm] at h1
    change _=(μ ⊗ₘ L).fst at h1
    rw [Measure.fst_compProd] at h1
    exact h1
  have hW₁G : Given W₁ (restrictDist G.A) id L :=
    given_of_compProd_ae (measurable_restrictDist G.A).aemeasurable measurable_id.aemeasurable L
      (by rw [hW₁A];exact hpair)
  have hWbind (S : Set PlaneField) (hS : MeasurableSet S) : W S=∫⁻ a,L a S∂W.map (restrictDist G.A) := by
    have h1 := hWG.2.2.2.2 univ S MeasurableSet.univ hS
    simp only [mem_univ,true_and,preimage_univ,Measure.restrict_univ,id_eq,setOf_mem_eq] at h1
    rw [h1,lintegral_map (L.measurable_coe hS) (measurable_restrictDist G.A)]
  have hE : ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→W₁.map (fun g=>g φ)=W.map (fun g=>g φ) := by
    intro φ hφ
    have hfm : Measurable (fun g : PlaneField=>g φ) := measurable_distOn_apply _
    ext S hS
    rw [Measure.map_apply hfm hS,Measure.map_apply hfm hS,hW₁a _ (hfm hS),hWbind _ (hfm hS)]
    have hψZ : points (⊤:Window)∩tsupport G.J.ψ⊆points G.A :=
      inter_subset_right.trans (G.J.ψside.trans G.J.Binner)
    let χA := cutoff_test_to_window (U:=(⊤:Window)) (A:=G.A) G.J.ψsmooth hψZ φ
    have hχs : tsupport (χA : ℂ→ℝ)⊆points Z := fun z hz=>
      ⟨χA.tsupport_subset hz,hφ (tsupport_mul_subset_left (f:=(φ:ℂ→ℝ)) (g:=G.J.ψ) hz)⟩
    let χ : Test Z := ⟨χA,χA.contDiff,χA.hasCompactSupport,hχs⟩
    have hχ : testIncl Z G.A χ=χA := by
      apply DFunLike.coe_injective
      rw [coe_testIncl hZA]
      rfl
    let β := cutoff_test_to_window (U:=(⊤:Window)) (A:=G.E) (contDiff_const.sub G.J.ψsmooth)
      (inter_subset_right.trans G.J.ψcomplement) φ
    let g (z : Fld Z) : ℝ≥0∞ := Lw (restrictDist G.Y z) {b | z χ+b β∈S}
    have hg : Measurable g := by
      have hT : MeasurableSet {q : Fld Z×Fld G.E | q.1 χ+q.2 β∈S} :=
        (((measurable_distOn_apply χ).comp measurable_fst).add
          ((measurable_distOn_apply β).comp measurable_snd)) hS
      exact Kernel.measurable_kernel_prodMk_left
        (κ:=Lw.comap (restrictDist G.Y) (measurable_restrictDist G.Y)) hT
    have hLg (a : Fld G.A) : L a ((fun h : PlaneField=>h φ)⁻¹' S)=g (restrictDist Z a) := by
      rw [hL,Measure.map_apply (show Measurable (fun b=>glue (a,b)) from hglue.comp measurable_prodMk_left) (hfm hS)]
      change Lw (restrictDist G.Y a) _=Lw (restrictDist G.Y (restrictDist Z a)) _
      rw [InteractingSLE.GFF.restrictDist_restrictDist hYZ hZA]
      congr 1
      ext b
      change a χA+b β∈S↔restrictDist Z a χ+b β∈S
      rw [restrictDist_apply,hχ]
    simp only [hLg]
    rw [←lintegral_map hg (measurable_restrictDist Z),←lintegral_map hg (measurable_restrictDist Z),hμZ]
  refine ⟨hW₀,hRN,W₁,hW₁,hW₁G,⟨MW,hMx.1,hMW,fun φ hφ=>(hE φ hφ).trans (hEval φ)⟩,c,hc0,hct,?_⟩
  change KA.withDensity (fun y=>(d y)⁻¹)=c • W₁.map (restrictDist G.A)
  rw [hW₁A,show μ=c⁻¹ • KA.withDensity (fun y=>(d y)⁻¹) from rfl,smul_smul,
    ENNReal.mul_inv_cancel hc0 hct,one_smul]

/-- `reverse_exit_given_of_seam` when the fibers are Gaussian only on tests off a compact set. -/
theorem given_of_seam_ext {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Window} {p : Seed}
    {K : Set ℂ} (hK : IsCompact K) {χ : ℂ→ℝ} (hχ : smooth χ) (hχK : tsupport χ⊆Kᶜ)
    {Θ : Set ℂ} (hΘK : Θ⊆Kᶜ) (hχΘ : ∀ z∈Θ,χ z=1)
    {R : Ω→PlaneRay} (hR : Measurable R) (hCont : ∀ᵐ x∂P,R x∈planeCont)
    {F : Ω→Fld A} (hF : Measurable F) {H : Ω→MarkedHistory}
    (hH : Measurable H) {KK : Kernel MarkedHistory (Fld A)}
    [IsMarkovKernel KK] (hKK : Given P H F KK)
    (L : Kernel (Fld A) PlaneField) [IsMarkovKernel L]
    {d : Fld A→ℝ≥0∞} (hd : Measurable d) {τ : PlaneRay→ℝ}
    (hTK : ∀ᵐ x∂P,(R x).trace (τ (R x))⊆K)
    (hObs : H=ᵐ[P] fun x=>(τ (R x),(R x).absolute (τ (R x))))
    (hSeam : ∀ᵐ x∂P,∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist A) id L ∧
      (∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧ Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
        ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
          W.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (KK (H x)).withDensity d=c • W.map (restrictDist A)) :
    let T := P.withDensity (d∘F)
    ∀ _ : SigmaFinite T,
    let Jraw := T ⊗ₘ L.comap F hF
    let I := fun x : Ω×PlaneField=>(R x.1,x.2)
    let J := Jraw.map I
    ∀ _ : SigmaFinite J,
    AEMeasurable τ (J.map Prod.fst) →
    let H' := markedObservation τ
    SigmaFinite (J.map H') ∧
    ∃ N : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel N,∃ M : MarkedHistory→PlaneField,
      Measurable M ∧ Given J H' Prod.snd N ∧
      (∀ φ : PlaneTest,tsupport φ⊆Θ→∀ᵐ x∂J,(N (H' x)).map (fun g=>g φ)=gaussianReal (M (H' x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (H' x)) Θ (x.1.mean p (τ x.1)) := by
  intro T hT Jraw I J hJ hτ H'
  letI := hT
  letI := hJ
  have hI : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  let S (x : Ω) (W : Measure PlaneField) := ∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧
    Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
    ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
      W.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal
  obtain ⟨N,hN,hNG,hS,hFin⟩ := candidate_fiber_of_pathwise_seam hH hF hKK
    (measurable_restrictDist A) L hd S hSeam
  letI := hN
  have hTac : T≪P := withDensity_absolutelyContinuous _ _
  have hJfst : Jraw.map Prod.fst=T := Measure.fst_compProd _ _
  have hLift {q : Ω→Prop} (hq : ∀ᵐ x∂P,q x) : ∀ᵐ x∂Jraw,q x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hJfst.symm ▸ hTac.ae_le hq)
  have hcI : ∀ᵐ x∂Jraw,(I x).1∈planeCont := hLift hCont
  have hJc : ∀ᵐ x∂J,x.1∈planeCont :=
    (ae_map_iff hI.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2 hcI
  have hH' : AEMeasurable H' J := by
    have ht := hτ.comp_aemeasurable measurable_fst.aemeasurable
    exact ht.prodMk (aemeasurable_absolute measurable_fst hJc ht)
  have he : H∘Prod.fst=ᵐ[Jraw] H'∘I := hLift hObs
  have hFin' : SigmaFinite (J.map H') := by
    change SigmaFinite ((Jraw.map I).map H')
    rw [AEMeasurable.map_map_of_aemeasurable hH' hI.aemeasurable,Measure.map_congr he.symm]
    exact hFin
  have hGiven' : Given J H' Prod.snd N := N20_0.given_map_of_comp hI hH'
    measurable_snd.aemeasurable N.measurable (RMk.given_congr hNG he EventuallyEq.rfl)
  have hPathwise : ∀ᵐ x∂J,x.1.trace (τ x.1)⊆K ∧ ∃ M : PlaneField,x.1.hasBanks p (τ x.1) ∧
      Represents M (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
      ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
        (N (H' x)).map (fun g=>g φ)=gaussianReal (M φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal := by
    apply ae_map_continuous_pair_sigmaFinite hI.aemeasurable hcI
    filter_upwards [hLift hS,he,hLift hTK] with x hx hr htr
    obtain ⟨M,hBanks,hRep,hEval⟩ := hx
    exact ⟨htr,M,hBanks,hRep,fun φ hφ=>by
      change (N ((H'∘I) x)).map _=_
      rw [←hr]
      exact hEval φ hφ⟩
  let O := offK hK
  let NO := N.map (restrictDist O)
  letI : IsMarkovKernel NO := Kernel.IsMarkovKernel.map _ (measurable_restrictDist O)
  have hsub : points (⊤:Window)∩tsupport χ⊆points O := inter_subset_right.trans hχK
  let cut : PlaneTest→L[ℝ] Test O := cutoff_test_to_window (U:=(⊤:Window)) (A:=O) hχ hsub
  let M (z : MarkedHistory) : PlaneField := (kernelMean O NO z).comp cut
  have hM : Measurable M := by
    apply measurable_distOn_iff.2
    intro φ
    exact (measurable_distOn_apply (cut φ)).comp (measurable_kernelMean O NO)
  have hread : ∀ᵐ x∂J,∃ MW : PlaneField,x.1.hasBanks p (τ x.1) ∧
      (∀ φ : PlaneTest,tsupport φ⊆Θ→M (H' x) φ=MW φ ∧ (MW φ=∫ z,x.1.mean p (τ x.1) z*φ z) ∧
        (N (H' x)).map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) := by
    filter_upwards [hPathwise] with x hx
    obtain ⟨htr,MW,hBanks,hRep,hEval⟩ := hx
    have hmean : kernelMean O NO (H' x)=restrictDist O MW := by
      refine kernelMean_eq_of_gaussian_eval NO (H' x) (restrictDist O MW) (x.1.outside (τ x.1)) (fun i=>?_)
      have hco : (testIncl O ⊤ (comb O i) : ℂ→ℝ)=(comb O i : ℂ→ℝ) := coe_testIncl le_top _
      rw [show NO (H' x)=(N (H' x)).map (restrictDist O) from Kernel.map_apply _ (measurable_restrictDist O) _,
        Measure.map_map (measurable_distOn_apply _) (measurable_restrictDist O)]
      have hf : (fun g : Fld O=>g (comb O i))∘restrictDist O=
          fun g : PlaneField=>g (testIncl O ⊤ (comb O i)) :=
        funext fun g=>restrictDist_apply _ _ _
      rw [hf,hEval _ (by rw [hco];exact (comb O i).tsupport_subset),restrictDist_apply,hco]
    refine ⟨MW,hBanks,fun φ hφ=>?_⟩
    have hcut : testIncl O ⊤ (cut φ)=φ := by
      apply DFunLike.coe_injective
      rw [coe_testIncl (le_top : O≤⊤)]
      funext z
      change φ z*χ z=φ z
      by_cases hz : z∈tsupport φ
      · rw [hχΘ z (hφ hz),mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
    have hout : tsupport φ⊆x.1.outside (τ x.1) := fun z hz hzt=>hΘK (hφ hz) (htr hzt)
    refine ⟨?_,hRep φ hout,hEval φ (hφ.trans hΘK)⟩
    change kernelMean O NO (H' x) (cut φ)=MW φ
    rw [hmean,restrictDist_apply,hcut]
  refine ⟨hFin',N,hN,M,hM,hGiven',?_,?_⟩
  · intro φ hφ
    filter_upwards [hread] with x hx
    obtain ⟨MW,_,hMW⟩ := hx
    obtain ⟨h1,_,h3⟩ := hMW φ hφ
    rw [h1]
    exact h3
  · filter_upwards [hread] with x hx
    obtain ⟨MW,hBanks,hMW⟩ := hx
    refine ⟨hBanks,fun φ hφ=>?_⟩
    obtain ⟨h1,h2,_⟩ := hMW φ hφ
    exact h1.trans h2

theorem transferExt : TransferExt := by
  intro Ω _ P _ h hh p U V m hU hV K hK hKc hKU hc G
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hKne : K.Nonempty := ⟨0,hKc (subset_closure hV.1)⟩
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  let W₀ := (P.prod volume).map (model 1 h)
  let P₀ := gffLaw U m
  have hm : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_gffLaw hU.1.2 hm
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
  let dY : Fld G.Y→ℝ≥0∞ := (Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y))
  refine ⟨dY,Measure.measurable_rnDeriv _ _,fun J hJ=>?_⟩
  letI := hJ.1.1
  have hJc := continuous_exterior hJ
  have hField : J.map Prod.snd=P₀ := proper_field_marginal hm hU.1.2 hJ.1
  let d : Fld G.A→ℝ≥0∞ := dY∘restrictDist G.Y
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
  haveI : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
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
  obtain ⟨_,_,_,K₀,_,_,hCert₀⟩ := certificates_ext hh hK G hV hKc hKU hc hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ hτ₀
  obtain ⟨x,hx⟩ := hCert₀.exists
  have hLwFull : Given W₀ (restrictDist G.A) id (G.planeGlue Lw) := hx.1
  have hRN : Q.rnDeriv W=ᵐ[W] d := hx.2.1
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
  have hr := G.pos
  have hΘ : (cthickening (4*G.r) K)ᶜ⊆Kᶜ := compl_subset_compl.2 (self_subset_cthickening K)
  refine ⟨S,⟨inferInstance,hSgeo,?_⟩,hSfield,?_⟩
  swap
  · let g : PlaneRay×Fld G.A→PlaneRay×Fld G.Y := fun z=>(z.1,restrictDist G.Y z.2)
    have hg : Measurable g := measurable_fst.prodMk ((measurable_restrictDist G.Y).comp measurable_snd)
    have hco (z : Fld U) : restrictDist G.Y (restrictDist G.A z)=restrictDist G.Y z :=
      InteractingSLE.GFF.restrictDist_restrictDist G.Y_A G.A_U z
    have hco' (z : PlaneField) : restrictDist G.Y (restrictDist G.A z)=restrictDist G.Y z :=
      InteractingSLE.GFF.restrictDist_restrictDist G.Y_A le_top z
    have h1 : (S.map A₁).map g=S.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
      rw [Measure.map_map hg hA₁]
      exact congrArg (fun f=>S.map f) (funext fun z=>Prod.ext rfl (hco' z.2))
    have h2 : Jr.map g=J.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
      rw [show Jr=J.map A₀ from rfl,Measure.map_map hg hA₀]
      exact congrArg (fun f=>J.map f) (funext fun z=>Prod.ext rfl (hco z.2))
    rw [←h1,←h2,←hRecover,←map_withDensity_read hg
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd)]
    rfl
  intro τ hτ hbound
  have hRayBound : ∀ᵐ e∂S.map Prod.fst,τ e≤e.exitTime V := by
    rw [Measure.map_map measurable_fst hIm]
    exact ae_map_continuous_ray_sigmaFinite (hR.comp measurable_fst).aemeasurable hIc
      (ae_of_ae_map hIm.aemeasurable hbound)
  have hJbound : ∀ᵐ x∂J,τ x.1≤x.1.exitTime V :=
    ae_of_ae_map measurable_fst.aemeasurable (hRayEq.2.ae_le hRayBound)
  obtain ⟨H,hH,hHR,KK,hKK,hGiven,hCert⟩ := certificates_ext hh hK G hV hKc hKU hc hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ
    (τ:=τ) ⟨recordStop_mono_ac hRayEq.2 hτ,hJbound⟩
  letI := hKK
  have hGivenB := given_sigmaFinite_pull hD hH measurable_snd KK (hBD.symm ▸ hGiven)
  let K' := KK.map (restrictDist G.A)
  letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ (measurable_restrictDist G.A)
  have hGivenB' := N20_0.given_kernel_congr
    (N29_2.given_comp_output hGivenB (measurable_restrictDist G.A))
    (ae_of_all _ fun z=>(Kernel.map_apply KK (measurable_restrictDist G.A) z).symm)
  have hHR' : H=ᵐ[B.map D] (fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))) := hBD.symm ▸ hHR
  have hObsH : H∘D=ᵐ[B] fun x=>(τ (R x),(R x).absolute (τ (R x))) :=
    ae_of_ae_map hD.aemeasurable hHR'
  have hPath : ∀ᵐ x∂B,∃ W₁ : Measure PlaneField,IsProbabilityMeasure W₁ ∧
      Given W₁ (restrictDist G.A) id (G.planeGlue Lw) ∧
      (∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧ Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
        ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
          W₁.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K' ((H∘D) x)).withDensity (fun y=>(d y)⁻¹)=c • W₁.map (restrictDist G.A) := by
    filter_upwards [ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hCert)] with x hx
    obtain ⟨_,_,W₁,hW₁,hL₁,hM,c,hc0,hct,hSeam⟩ := hx
    exact ⟨W₁,hW₁,hL₁,hM,c,hc0,hct,by
      rw [show K'=KK.map (restrictDist G.A) from rfl,Kernel.map_apply _ (measurable_restrictDist G.A)]
      exact hSeam⟩
  have hTr : ∀ᵐ x∂B,(R x).trace (τ (R x))⊆K := by
    refine ae_of_ae_map (p:=fun y : ExitPair U=>y.1.trace (τ y.1)⊆K) hD.aemeasurable (hBD.symm ▸ ?_)
    filter_upwards [hJ.2.1,hJbound] with y hy hb
    exact (stopped_trace_subset_closure hV.1 hy.1 hy.2.1 hb).trans hKc
  have hψI : tsupport (fun z=>1-G.I.ψ z)⊆Kᶜ :=
    G.I.ψcomplement.trans (compl_subset_compl.2 (self_subset_cthickening K))
  have hone : ∀ z∈(cthickening (4*G.r) K)ᶜ,1-G.I.ψ z=1 := by
    intro z hz
    have h0 : G.I.ψ z=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      have h3 := G.I.Binner (G.I.ψside hs)
      exact hz (thickening_subset_cthickening_of_le (by linarith) K h3)
    rw [h0,sub_zero]
  exact given_of_seam_ext (K:=K) hK (contDiff_const.sub G.I.ψsmooth) hψI hΘ hone hR hBc hF (hH.comp hD)
    hGivenB' (G.planeGlue Lw) hd.inv hTr hObsH hPath hT inferInstance hτ.1

end IGBlueprint.Lib.N22_1.Ext

namespace IGBlueprint.Lib.N22_1.Ext
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2
open IGBlueprint.Root80_5

theorem exteriorRayUnique_of_parts (hT : TransferExt) (hUq : UniqueExt) : ExteriorRayUnique := by
  intro p hp U V m hpd hV ⟨K, hK, hVK, hKU, hKc⟩ J J₀ hJ hJ₀
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  have hKne : K.Nonempty := ⟨0, hVK (subset_closure hV.1)⟩
  obtain ⟨G⟩ := exists_exit_seam_setup hK hKne hKU (le_rfl : U ≤ U)
  obtain ⟨d, hd, hS⟩ := hT hh hpd hV hK hVK hKU hKc.isPreconnected G
  obtain ⟨S, hS1, hSf, hSr⟩ := hS J hJ
  obtain ⟨S₀, hS2, hS0f, hS0r⟩ := hS J₀ (exterior_of_exit p hJ₀)
  have hr := G.pos
  have hfar : ∃ R : ℝ, {z : ℂ | R<‖z‖} ⊆ (cthickening (4*G.r) K)ᶜ := by
    obtain ⟨R, hR⟩ := (hK.cthickening (r:=4*G.r)).isBounded.subset_closedBall (0:ℂ)
    refine ⟨R, fun z hz hzK => ?_⟩
    have := hR hzK
    rw [mem_closedBall, dist_zero_right] at this
    exact absurd hz (not_lt.2 this)
  have hY : points G.Y ⊆ (cthickening (4*G.r) K)ᶜ := by
    intro z hz hzK
    exact hz.2 (cthickening_mono (by linarith) K hzK)
  have h0 : (0:ℂ) ∉ points G.Y := fun hz =>
    hz.2 (self_subset_cthickening K (hVK (subset_closure hV.1)))
  have he := hUq hh.1 hp hV _ hfar S S₀ hS1 hS2 hSf hS0f G.Y hY h0
  have h3 : J.map (fun z=>(z.1,restrictDist G.Y z.2)) = J₀.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
    rw [← hSr, ← hS0r, he]
  have hpair : Measurable (fun z : ExitPair U => (z.1,restrictDist G.Y z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.Y).comp measurable_snd)
  have h4 : J.map Prod.fst = J₀.map Prod.fst := by
    have h5 := congrArg (Measure.map Prod.fst) h3
    rw [Measure.map_map measurable_fst hpair, Measure.map_map measurable_fst hpair] at h5
    exact h5
  have hQ : Measurable rayQ := Measurable.of_eval fun r => (measurable_pi_apply _).comp N20_0.measurable_planeη
  change J.map (rayQ ∘ Prod.fst) = J₀.map (rayQ ∘ Prod.fst)
  rw [← Measure.map_map hQ measurable_fst, ← Measure.map_map hQ measurable_fst, h4]

end IGBlueprint.Lib.N22_1.Ext

namespace IGBlueprint.Root80_5

theorem exteriorRayUnique : ExteriorRayUnique :=
  IGBlueprint.Lib.N22_1.Ext.exteriorRayUnique_of_parts
    IGBlueprint.Lib.N22_1.Ext.transferExt IGBlueprint.Lib.N22_1.Ext.uniqueExt

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.exteriorRayUnique
