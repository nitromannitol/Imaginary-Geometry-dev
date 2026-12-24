import IGBlueprint.Lib.N80_5FinLvlExt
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

/-! # Node 80.5: `ExteriorRayUnique`: uniqueness of node 22.1 for the path, exterior form (1 of 5)

Taken over from the other group, `80.5/ExteriorRayUnique.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Real Classical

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

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex

open scoped ENNReal NNReal Real Classical

open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 Semimart

end IGBlueprint.Lib.N22_1.Ext

end

end
