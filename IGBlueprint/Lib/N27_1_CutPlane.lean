import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N27_1_CutProper
import IGBlueprint.Lib.N27_1_ExitRegPlane
import IGBlueprint.Lib.N22_1GreenOfGiven
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N21_2PlaneCovVec
import IGBlueprint.Lib.RMkGiven

/-! Node 27.1, piece 8.05: the recorded mean at a plane cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 InteractingSLE.GFF
open N25_2 N21_3 N21_2 QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm

namespace Items

/-- The ambient Green variance of the complement of a locally generated trace is nonnegative. -/
theorem covSelf_nonneg_to {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) (φ : PlaneTest) :
    0 ≤ greenCov (e.outside t) φ φ := by
  have h : greenCov (e.outside t) φ φ =
      ⟪covVec (e.outside t) φ, covVec (e.outside t) φ⟫ := by
    have hU : IsOpen (e.outside t) := (isClosed_trace e t he.1 he.2.2.1).isOpen_compl
    have hp := N22_1.trace_positive_admissible_to he φ
    have hn := N22_1.trace_negative_admissible_to he φ
    have hfin : IsFiniteMeasure (testMeasPos φ) ∧ IsFiniteMeasure (testMeasNeg φ) :=
      ⟨(isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1,
        (isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1⟩
    have := hfin.1
    have := hfin.2
    unfold greenCov zeroGFFTestCov covVec
    rw [_root_.QuantumZipper.K3.dualCov_zeroSpace_restrict hU,
      _root_.QuantumZipper.K3.dualCov_zeroSpace_restrict hU (μ:=testMeasPos φ) (ν:=testMeasNeg φ),
      _root_.QuantumZipper.K3.dualCov_zeroSpace_restrict hU (μ:=testMeasNeg φ) (ν:=testMeasPos φ),
      _root_.QuantumZipper.K3.dualCov_zeroSpace_restrict hU (μ:=testMeasNeg φ) (ν:=testMeasNeg φ),
      dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace _) hp hp,
      dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace _) hp hn,
      dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace _) hn hp,
      dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace _) hn hn]
    simp only [inner_sub_left,inner_sub_right]
    ring
  rw [h]
  exact real_inner_self_nonneg

/-- A set of the completed field of an observation is almost surely a preimage. -/
theorem exists_rep_of_cutG {U : Window} {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}
    {E : Set (ExitPair U)} (hE : MeasurableSet[cutG J τ] E) :
    ∃ D : Set (ℝ × PlaneRay), MeasurableSet D ∧ E =ᵐ[J] oldObs τ ⁻¹' D := by
  let m' : MeasurableSpace (ExitPair U) :=
    { MeasurableSet' := fun A => ∃ D : Set (ℝ × PlaneRay),
        MeasurableSet D ∧ A =ᵐ[J] oldObs τ ⁻¹' D
      measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
      measurableSet_compl := fun A ⟨D, hD, h⟩ => ⟨Dᶜ, hD.compl, h.compl⟩
      measurableSet_iUnion := fun f hf => by
        choose D hD h using hf
        refine ⟨⋃ i, D i, MeasurableSet.iUnion hD, ?_⟩
        rw [preimage_iUnion]
        exact Filter.EventuallyEq.countable_iUnion h }
  have hle : cutG J τ ≤ m' := MeasurableSpace.generateFrom_le fun A hA => by
    obtain ⟨_, B, ⟨S, hS, rfl⟩, h⟩ := hA
    exact ⟨S, hS, Filter.eventuallyEq_set.2 h⟩
  exact hle _ hE

section
variable {V : Window} {k : ℝ} {τ : PlaneRay → ℝ}

theorem cutPlane (hk : flowing k) {S : Measure (PlaneRay × PlaneField)}
    (hv : exitWindow V ⊤) (hj : AbsoluteExitLaw (Seed.flow k 0 0) V S)
    (hp : unpinned S) (ht : exitStop V S τ) :
    ∃ M, CutMean k (fun _ => 0) S τ M := by
  haveI : SigmaFinite S := hj.1
  obtain ⟨hsfR, K, hKm, M0, hM0, hG, hlaw, hrep⟩ := hj.2.2 τ ht.1 ht.2
  haveI := hKm
  have hreg : ∀ᵐ x ∂S, ExitReg ⊤ x.1 (τ x.1) := exitRegPlane hk hv hj hp ht
  have ho : AEMeasurable (oldObs (U := ⊤) τ) S := hG.1
  set R' : ExitPair (⊤ : Window) → ℝ × PlaneRay := ho.mk (oldObs τ) with hR'
  have hR'm : Measurable R' := ho.measurable_mk
  have hRR : ∀ᵐ x ∂S, oldObs τ x = R' x := ho.ae_eq_mk
  set M : ExitPair (⊤ : Window) → PlaneField := fun x => M0 (R' x) with hM
  have hrec : Recorded S (cutG S τ) M :=
    recorded_of_oldObs ho hM0 (hRR.mono fun x hx => by simp only [hM, hx])
  have hgeo : ∀ᵐ x ∂S, points (remWin τ x) = x.1.outside (τ x.1) := by
    filter_upwards [hreg] with x hx
    rw [points_remWin_of_reg hx]
    change univ \ x.1.trace (τ x.1) = (x.1.trace (τ x.1))ᶜ
    exact (compl_eq_univ_diff _).symm
  have hrep' : ∀ᵐ x ∂S, x.1.hasBanks (Seed.flow k 0 0) (τ x.1) ∧
      Represents (M x) (x.1.outside (τ x.1)) (x.1.mean (Seed.flow k 0 0) (τ x.1)) := by
    filter_upwards [hrep, hRR] with x hx he
    refine ⟨hx.1, ?_⟩
    change Represents (M0 (R' x)) _ _
    rw [← he]
    exact hx.2
  refine ⟨M, cutMean_of_patch hrec ?_ ho hsfR hreg ?_ ?_⟩
  · filter_upwards [hrep', hgeo] with x hx hg
    unfold actualMean
    rw [if_pos rfl, hg]
    exact hx.2
  · filter_upwards [hrep', hgeo] with x hx hg
    rw [hg]
    exact ⟨_, hx.1.1, hx.2⟩
  · intro E hE h0 htop
    obtain ⟨D, hD, hED0⟩ := exists_rep_of_cutG hE
    have hED : E =ᵐ[S] R' ⁻¹' D := by
      refine hED0.trans ?_
      filter_upwards [hRR] with x hx
      change (oldObs τ x ∈ D) = (R' x ∈ D)
      rw [hx]
    have hSD : S (R' ⁻¹' D) = S E := (measure_congr hED).symm
    set P : Measure (ExitPair (⊤ : Window)) := onPatch S E with hPdef
    have hP' : P = (S E)⁻¹ • S.restrict (R' ⁻¹' D) := by
      rw [hPdef]
      unfold onPatch
      rw [Measure.restrict_congr_set hED]
    have hac : P ≪ S := onPatch_ac S E
    have hDm : MeasurableSet (R' ⁻¹' D) := hR'm hD
    haveI : IsProbabilityMeasure P := by
      refine ⟨?_⟩
      rw [hP', Measure.smul_apply, Measure.restrict_apply_univ, hSD, smul_eq_mul]
      exact ENNReal.inv_mul_cancel h0.ne' htop.ne
    have hGS : Given S R' Prod.snd K := RMk.given_congr hG hRR EventuallyEq.rfl
    have hGP : Given P R' Prod.snd K := by
      refine ⟨hR'm.aemeasurable, measurable_snd.aemeasurable, K.measurable.aemeasurable,
        ae_of_all _ fun y => inferInstance, fun A B hA hB => ?_⟩
      have hAm : MeasurableSet (R' ⁻¹' A) := hR'm hA
      have key := hGS.2.2.2.2 (A ∩ D) B (hA.inter hD) hB
      have hset : {ω : ExitPair (⊤ : Window) | R' ω ∈ A ∧ ω.2 ∈ B} ∩ R' ⁻¹' D =
          {ω | R' ω ∈ A ∩ D ∧ ω.2 ∈ B} := by
        ext ω
        change (R' ω ∈ A ∧ ω.2 ∈ B) ∧ R' ω ∈ D ↔ (R' ω ∈ A ∧ R' ω ∈ D) ∧ ω.2 ∈ B
        tauto
      have hABm : MeasurableSet {ω : ExitPair (⊤ : Window) | R' ω ∈ A ∧ ω.2 ∈ B} :=
        hAm.inter (measurable_snd hB)
      rw [hP', Measure.smul_apply, Measure.restrict_apply hABm, hset, Measure.restrict_smul,
        lintegral_smul_measure, Measure.restrict_restrict hAm, ← preimage_inter,
        smul_eq_mul, smul_eq_mul]
      exact congrArg _ key
    have hlawP : ∀ φ : PlaneTest, ∀ᵐ x ∂P, (K (R' x)).map (fun g => g φ) =
        gaussianReal (M0 (R' x) φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal := by
      intro φ
      refine hac.ae_le ?_
      filter_upwards [hlaw φ, hRR] with x hx he
      rw [← he]
      exact hx
    have hV : ∀ φ : PlaneTest, ∀ᵐ x ∂P, 0 ≤ greenCov (x.1.outside (τ x.1)) φ φ := by
      intro φ
      refine hac.ae_le (hreg.mono fun x hx => ?_)
      exact covSelf_nonneg_to hx.1.1 φ
    have hbig : GreenGiven P (readSigma P R') Prod.snd (M0 ∘ R')
        (fun x => x.1.outside (τ x.1)) :=
      N22_1.greenGiven_of_gaussian_given (U := ⊤) hGP hM0 hlawP hV
    have hR'cut : Measurable[cutG S τ] R' := by
      intro B hB
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨hR'm hB, oldObs τ ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
      filter_upwards [hRR] with x hx
      simp only [mem_preimage, hx]
    have hle : cutG S τ ≤ readSigma P R' := by
      refine MeasurableSpace.generateFrom_le fun A hA => ?_
      obtain ⟨hAm, B, ⟨T, hT, rfl⟩, hAB⟩ := hA
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨hAm, R' ⁻¹' T, ⟨T, hT, rfl⟩, ?_⟩
      refine hac.ae_le ?_
      filter_upwards [hAB, hRR] with x hx he
      rw [hx]
      simp only [mem_preimage, he]
    have hbig_le : readSigma P R' ≤
        (Prod.instMeasurableSpace : MeasurableSpace (ExitPair (⊤ : Window))) :=
      MeasurableSpace.generateFrom_le fun _ hA => hA.1
    have hGG : GreenGiven P (cutG S τ) Prod.snd M (fun x => x.1.outside (τ x.1)) := by
      refine ⟨(hM0.comp hR'm).aemeasurable, fun B hB => ?_, fun φ => ?_⟩
      · exact ⟨M ⁻¹' B, (hM0.comp hR'cut) hB, ae_of_all _ fun _ => Iff.rfl⟩
      · have hcis : Continuous cis := by unfold cis; fun_prop
        have hf : Measurable (fun T : PlaneField => cis (T φ)) :=
          hcis.measurable.comp (LQGMetric.measurable_distOn_apply φ)
        set g : ℝ × PlaneRay → ℂ := fun y => ∫ T, cis (T φ) ∂K y with hg
        have hgm : StronglyMeasurable g := hf.stronglyMeasurable.integral_kernel
        have h1 : P[(fun T : PlaneField => cis (T φ)) ∘ Prod.snd | readSigma P R']
            =ᵐ[P] fun x => g (R' x) :=
          N22_1.condExp_readSigma_given_ae hGP hf (fun _ => (norm_cis _).le)
        have h2 : P[(fun T : PlaneField => cis (T φ)) ∘ Prod.snd | readSigma P R']
            =ᵐ[P] fun x => charGaussian (M x φ) (greenCov (x.1.outside (τ x.1)) φ φ) :=
          hbig.2.2 φ
        have hgR : StronglyMeasurable[cutG S τ] (fun x => g (R' x)) :=
          hgm.comp_measurable hR'cut
        have hgi : Integrable (fun x => g (R' x)) P := integrable_condExp.congr h1
        have h3 : P[(fun T : PlaneField => cis (T φ)) ∘ Prod.snd | cutG S τ]
            =ᵐ[P] fun x => g (R' x) := by
          refine (condExp_condExp_of_le (μ := P)
            (f := (fun T : PlaneField => cis (T φ)) ∘ Prod.snd) hle hbig_le).symm.trans ?_
          refine (condExp_congr_ae h1).trans ?_
          rw [condExp_of_stronglyMeasurable ((cutG_le S τ)) hgR hgi]
        exact h3.trans (h1.symm.trans h2)
    have hres := greenGiven_residual (cutG S τ) (cutG_le S τ) measurable_snd.aemeasurable hGG
    refine ⟨hres.1, hres.2.1, fun φ => (hres.2.2 φ).trans ?_⟩
    have hgeoP : ∀ᵐ x ∂P, points (remWin τ x) = x.1.outside (τ x.1) := hac.ae_le hgeo
    refine hgeoP.mono fun x hx => ?_
    simp only [Function.comp_apply, hx]
end

end Items
end IGBlueprint.Lib.N27_1.Q025
