import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1RefSucc
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1AeMapSigmaFinite
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict
import Mathlib.Probability.Kernel.CompProdEqIff
import LQGMetric.Field.ExistGFF

/-! The kernel of the wall trial at a window, linked to the near-field version of the conditional
law of the wall rays (Node 27.1, piece 12b). -/

set_option autoImplicit false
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

/-- The stages of the wall rays are regular, almost surely. -/
private theorem wall_regular (h22 : H22) (hk : flowing k) (e : Side) :
    ∀ᵐ x ∂wallLaw k e, regular hWin Complex.I x.1 ∧ ∀ n, x.1 n ∈ N20_0.planeCont := by
  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hq : (Seed.flow k 0 0).q < 4 := by simpa [Seed.flow] using hk.2
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have hE : Exhausts WallU (exhauster WallU) := exhausts_exhauster h22 hp hU
  have hcons := (maximal_spec h22 hp hU).2.1
  have hlog : ∀ᵐ x ∂wallLaw k e, ∀ n, logStage (exhauster WallU n) (x.1 n) := by
    rw [ae_all_iff]
    intro n
    have hm := hasLawOn_maximal h22 hp hU n
    have h := ProperStage hp hq hU (hE.1 n).1
    rw [← hm.2] at h
    exact ae_of_ae_map hm.1 h
  filter_upwards [WallLevels h22 hk e, hcons, hlog] with x hx hc hl
  have hr : ∀ n, x.1 n ∈ N20_0.planeCont ∧ Tendsto (x.1 n).η atBot (𝓝 0) :=
    fun n => ⟨(hx n).1, (hx n).2.2.1.1⟩
  refine ⟨⟨hE, hc, hr, ?_, ?_⟩, fun n => (hx n).1⟩
  · intro t ht
    have ht' : t ≤ (x.1 (sInf {n | t ≤ Ray.endTime WallU x.1 n})).exitTime
        (exhauster WallU (sInf {n | t ≤ Ray.endTime WallU x.1 n})) :=
      Nat.sInf_mem (s := {n | t ≤ Ray.endTime WallU x.1 n}) ht
    change ((x.1 (sInf {n | t ≤ Ray.endTime WallU x.1 n})).absolute t).atTip t
    have h := ((hx (sInf {n | t ≤ Ray.endTime WallU x.1 n})).2.2.1.2.2.2 t ht').2.1
    unfold PlaneRay.atTip at h ⊢
    rw [StopAgree.trace_absolute le_rfl, StopAgree.inv_absolute le_rfl,
      StopAgree.w_absolute le_rfl, StopAgree.absolute_eta_of_le le_rfl]
    exact h
  · exact ClockLog (fun n => StageOrder hE hc hr n) hE hl

/-- Moving a window of the trial disk to `i` reads only the field near the disk. -/
theorem measurable_moveNear {O : Window}
    (hO : ∀ w ∈ points O, w + Complex.I ∈ trialDisk) :
    @Measurable (Fld hWin) (Fld O) (nearFld trialDisk) _
      (fun H => moveField O Complex.I 0 H) := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => w + Complex.I) (points O) :=
    (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun w : ℂ => w + Complex.I) (points O) :=
    fun a _ b _ h => add_right_cancel h
  have hm : MapsTo (fun w : ℂ => w + Complex.I) (points O) (points hWin) :=
    fun w hw => (hO w hw).1
  obtain ⟨P, hs, hP, -, -⟩ := pullAdd_rule (U := hWin) (V := O) (b := fun _ => 0)
    hd hi hm continuousOn_const
  refine (@measurable_distOn_iff O (Fld hWin) (nearFld trialDisk) _).2 fun φ => ?_
  have e1 : (fun H : Fld hWin => moveField O Complex.I 0 H φ) = fun H => H (P φ) := by
    funext H
    change pullAdd O (fun w => w + Complex.I) (fun _ => 0) H φ = _
    rw [hP]
    simp
  rw [e1]
  have h0 : ∀ x, x ∉ trialDisk → (P φ) x = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
    obtain ⟨w, hw, rfl⟩ := hs φ h
    exact hO w hw
  refine Measurable.of_comap_le ?_
  exact le_iSup₂ (f := fun (ψ : TestOn hWin) (_ : ∀ x, x ∉ trialDisk → ψ x = 0) =>
    MeasurableSpace.comap (fun T : Fld hWin => T ψ) inferInstance) (P φ) h0

/-- Reading the moved field of the wall window at `i` is restriction. -/
theorem move_moveI {O : Window}
    (hOH : MapsTo (fun w : ℂ => w + Complex.I) (points O) (points hWin))
    (hOW : O ≤ WallU) (T : Fld WallU) :
    moveField O Complex.I 0 (moveI T) = restrictField O T := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => w + -Complex.I) (points hWin) :=
    (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun w : ℂ => w + -Complex.I) (points hWin) :=
    fun a _ b _ h => add_right_cancel h
  have hfm : MapsTo (fun w : ℂ => w + -Complex.I) (points hWin) (points WallU) := by
    intro w hw
    have h1 : {u : ℂ | u + Complex.I ∈ points hWin} ⊆ points WallU := by
      have ho : IsOpen {u : ℂ | u + Complex.I ∈ points hWin} :=
        hWin.isOpen.preimage (continuous_id.add continuous_const)
      have hne : (hWin : Window) ≠ ⊤ := by
        intro h
        have : (0 : ℂ) ∈ points hWin := by rw [h]; trivial
        have h0 : (0 : ℂ) ∈ QuantumZipper.H := this
        exact lt_irrefl (0 : ℝ) (by simpa [QuantumZipper.H] using h0)
      intro u hu
      change u ∈ points (around hWin Complex.I)
      unfold around
      rw [if_neg hne]
      exact interior_maximal (fun _ h => h) ho hu
    apply h1
    change w + -Complex.I + Complex.I ∈ points hWin
    rw [neg_add_cancel_right]
    exact hw
  have hg : DifferentiableOn ℂ (fun w : ℂ => w + Complex.I) (points O) :=
    (differentiable_id.add_const _).differentiableOn
  have hgi : InjOn (fun w : ℂ => w + Complex.I) (points O) :=
    fun a _ b _ h => add_right_cancel h
  change pullAdd O (fun w => w + Complex.I) (fun _ => 0)
    (pullAdd hWin (fun w => w + -Complex.I) (fun _ => 0) T) = _
  rw [pullAdd_comp hd hi hfm continuousOn_const hg hgi hOH continuousOn_const,
    ← N21_2.pullAdd_id_restrict hOW]
  refine N4_6FieldRead.pullAdd_congr_on T (fun w _ => ?_) (fun w _ => ?_)
  · change w + Complex.I + -Complex.I = w
    rw [add_neg_cancel_right]
  · simp

theorem wallLink (hk : flowing k) (ten : I10) {W : HField → Measure Ray}
    (hw : refConditional k e W) {B O : Window} (hB : exitWindow B O)
    (hO : insideCompactly O (around (win trialDisk) Complex.I)) :
    ∃ K : Kernel (Fld O) PlaneRay, seam k B O K ∧
      ∃ A, MeasurableSet[nearFld trialDisk] A ∧
        (gffLaw hWin (fun _ => e.sign * lam k)) Aᶜ = 0 ∧
        ∀ H ∈ A, linked hWin Complex.I (W H) B
          (K (moveField O Complex.I 0 H)) := by
  have h22 : H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have : IsProbabilityMeasure (wallLaw k e) := isProb_maximal h22 hp hU
  have hE : Exhausts WallU (exhauster WallU) := exhausts_exhauster h22 hp hU
  -- the kernel
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  obtain ⟨S, hS, hSf⟩ := exists_absolute_exit (Seed.flow k 0 0) hp hB hh.1
  obtain ⟨K, hKM, -, hProper⟩ := ten hh hp hB hO.1 hS hSf
  refine ⟨K, ⟨hKM, hProper⟩, ?_⟩
  -- the windows
  have hDne : (win trialDisk : Window) ≠ ⊤ := by
    intro h0
    have h1 : (0 : ℂ) ∈ points (win trialDisk) := by rw [h0]; trivial
    have h2 : (0 : ℂ) ∈ trialDisk := interior_subset h1
    have h3 : (0 : ℂ) ∈ QuantumZipper.H := h2.1
    exact lt_irrefl (0 : ℝ) (by simpa [QuantumZipper.H] using h3)
  have hHne : (hWin : Window) ≠ ⊤ := by
    intro h0
    have h1 : (0 : ℂ) ∈ points hWin := by rw [h0]; trivial
    have h2 : (0 : ℂ) ∈ QuantumZipper.H := h1
    exact lt_irrefl (0 : ℝ) (by simpa [QuantumZipper.H] using h2)
  have hOD : ∀ w ∈ points (around (win trialDisk) Complex.I), w + Complex.I ∈ trialDisk := by
    intro w hw'
    unfold around at hw'
    rw [if_neg hDne] at hw'
    have h1 : w + Complex.I ∈ points (win trialDisk) :=
      interior_subset (s := {u : ℂ | u + Complex.I ∈ points (win trialDisk)}) hw'
    exact interior_subset (s := trialDisk) h1
  have hDW : points (around (win trialDisk) Complex.I) ⊆ points WallU := by
    intro w hw'
    change w ∈ points (around hWin Complex.I)
    unfold around at hw' ⊢
    rw [if_neg hDne] at hw'
    rw [if_neg hHne]
    refine interior_mono (fun u hu => ?_) hw'
    exact (show u + Complex.I ∈ points hWin from (interior_subset hu :
      u + Complex.I ∈ trialDisk).1)
  have hOsub : ∀ w ∈ points O, w + Complex.I ∈ trialDisk :=
    fun w hw' => hOD w (hO.2 (subset_closure hw'))
  have hOW : insideCompactly O WallU := ⟨hO.1, hO.2.trans hDW⟩
  have hOW' : O ≤ WallU := fun w hw' => hOW.2 (subset_closure hw')
  have hOH : MapsTo (fun w : ℂ => w + Complex.I) (points O) (points hWin) :=
    fun w hw' => (hOsub w hw').1
  have hBW : closure (points B) ⊆ points WallU :=
    hB.2.2.2.trans (subset_closure.trans hOW.2)
  have hBU : exitWindow B WallU := ⟨hB.1, hB.2.1, hB.2.2.1, hBW⟩
  have hmono : Monotone fun i => points (exhauster WallU i) :=
    monotone_nat_of_le_succ fun i => subset_closure.trans (hE.1 i).2.2
  have hne : {j | closure (points B) ⊆ points (exhauster WallU j)}.Nonempty := by
    have hcov : closure (points B) ⊆ ⋃ i, points (exhauster WallU i) := by
      rw [hE.2]; exact hBW
    exact hB.2.2.1.elim_directed_cover _ (fun i => (exhauster WallU i).isOpen) hcov
      (hmono.directed_le)
  obtain ⟨m, hmdef⟩ : ∃ m, m = sInf {j | closure (points B) ⊆ points (exhauster WallU j)} :=
    ⟨_, rfl⟩
  have hm : closure (points B) ⊆ points (exhauster WallU m) := by
    rw [hmdef]; exact Nat.sInf_mem hne
  -- the exit laws
  have hloc := (h22 (Seed.flow k 0 0) WallU (fun _ => e.sign * lam k) hp hU).1 B hBU
  have hex := (hloc.2.2 (exhauster WallU m) (hE.1 m).1 ⟨hB.2.2.1, hm⟩).1
  have hJm := hasLawOn_maximal h22 hp hU m
  have hex1 : AEMeasurable (exitRestrict (U := WallU) B)
      ((wallLaw k e).map fun x => (x.1 m, x.2)) := by
    rw [hJm.2]; exact hex.1
  have hcomp : AEMeasurable (fun x => exitRestrict (U := WallU) B (x.1 m, x.2)) (wallLaw k e) :=
    hex1.comp_aemeasurable hJm.1
  have hmapB : (wallLaw k e).map (fun x => exitRestrict (U := WallU) B (x.1 m, x.2)) =
      exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k) B WallU := by
    rw [← hex.2, ← hJm.2, AEMeasurable.map_map_of_aemeasurable hex1 hJm.1]
    rfl
  have hPr : ExitPrescription (Seed.flow k 0 0) (fun _ => e.sign * lam k) B
      (exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k) B WallU) :=
    Classical.epsilon_spec hloc.1.exists
  have hcontB := exit_continuous hPr
  have hcontJ : ∀ᵐ x ∂wallLaw k e, (x.1 m).exitRay B ∈ N20_0.planeCont := by
    have h1 := hcontB
    rw [← hmapB] at h1
    exact ae_of_ae_map hcomp h1
  -- the version of the exit ray
  obtain ⟨F, hF⟩ : ∃ F : Ray → PlaneRay,
      F = fun v => (N20_0.planeContinuous (v m)).exitRay B := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]; exact (measurable_exitRay_version B).comp (measurable_pi_apply m)
  have hFc : ∀ v, F v ∈ N20_0.planeCont := by
    intro v
    have h1 := N20_0.planeContinuous_cont (v m)
    rw [hF]
    exact ⟨⟨h1.1.1.comp (continuous_const.min continuous_id),
      h1.1.2.comp (continuous_const.min continuous_id)⟩,
      h1.2.comp (continuous_const.min continuous_id)⟩
  have hFv : ∀ v : Ray, v m ∈ N20_0.planeCont → F v = (v m).exitRay B := by
    intro v hv
    rw [hF]
    simp only [N20_0.planeContinuous, if_pos hv]
  have hreg := wall_regular h22 hk e
  have hFx : ∀ᵐ x ∂wallLaw k e, F x.1 = (x.1 m).exitRay B :=
    hreg.mono fun x hx => hFv x.1 (hx.2 m)
  have hfield : (exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k) B WallU).map
      (moveI ∘ Prod.snd) = gffLaw hWin fun _ => e.sign * lam k := by
    have hsm : Measurable (moveI ∘ Prod.snd : PlaneRay × Fld WallU → Fld hWin) :=
      measurable_moveI.comp measurable_snd
    rw [← hmapB, AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hcomp,
      ← map_wallLaw h22 hk e]
    rfl
  -- the main identity
  have hmove := measurable_moveNear hOsub
  have hle : nearFld trialDisk ≤ (inferInstance : MeasurableSpace (Fld hWin)) :=
    nearFld_le trialDisk
  have hmoveF : Measurable fun H : Fld hWin => moveField O Complex.I 0 H := hmove.mono hle le_rfl
  have hmain : ∀ A : Set (Fld hWin), MeasurableSet A → ∀ C : Set PlaneRay, MeasurableSet C →
      wallLaw k e {x | moveI x.2 ∈ A ∧ F x.1 ∈ C} =
        ∫⁻ H in A, K (moveField O Complex.I 0 H) C
          ∂gffLaw hWin (fun _ => e.sign * lam k) := by
    intro A hA C hC
    have hsm : Measurable (moveI ∘ Prod.snd : PlaneRay × Fld WallU → Fld hWin) :=
      measurable_moveI.comp measurable_snd
    have hset : MeasurableSet {y : PlaneRay × Fld WallU | moveI y.2 ∈ A ∧ y.1 ∈ C} :=
      (hsm hA).inter (measurable_fst hC)
    have h1 : wallLaw k e {x | moveI x.2 ∈ A ∧ F x.1 ∈ C} =
        exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k) B WallU
          {y | moveI y.2 ∈ A ∧ y.1 ∈ C} := by
      rw [← hmapB, Measure.map_apply_of_aemeasurable hcomp hset]
      refine measure_congr ?_
      filter_upwards [hFx] with x hx
      change (moveI x.2 ∈ A ∧ F x.1 ∈ C) = (moveI x.2 ∈ A ∧ (x.1 m).exitRay B ∈ C)
      rw [hx]
    have hG := hProper WallU (fun _ => e.sign * lam k) hU hOW
    have h2 := hG.2.2.2.2 ((moveI) ⁻¹' A) C (measurable_moveI hA) hC
    have hg : Measurable fun H : Fld hWin => K (moveField O Complex.I 0 H) C :=
      (K.measurable_coe hC).comp hmoveF
    have h3 : ∀ y : PlaneRay × Fld WallU,
        K (restrictField O y.2) C = K (moveField O Complex.I 0 (moveI y.2)) C := by
      intro y
      rw [move_moveI hOH hOW']
    rw [h1, ← hfield, setLIntegral_map hA hg hsm]
    refine h2.trans ?_
    exact lintegral_congr fun y => h3 y
  have hWint : ∀ A : Set (Fld hWin), MeasurableSet[nearFld trialDisk] A →
      ∀ C : Set Ray, MeasurableSet C →
      ∫⁻ H in A, W H C ∂gffLaw hWin (fun _ => e.sign * lam k) =
        wallLaw k e {x | moveI x.2 ∈ A ∧ x.1 ∈ C} :=
    fun A hA C hC => (hw.2 C hC).2 A hA
  have hgffP : IsProbabilityMeasure (gffLaw hWin fun _ => e.sign * lam k) := by
    rw [← map_wallLaw h22 hk e]
    exact (Measure.isProbabilityMeasure_map_iff measurable_moveI_snd.aemeasurable).2 inferInstance
  -- the two kernels on codes
  have hWm : ∀ C : Set Ray, MeasurableSet C →
      @Measurable (Fld hWin) ℝ≥0∞ (nearFld trialDisk) _ (fun H => W H C) :=
    fun C hC => (hw.2 C hC).1
  have hWp : ∀ H, IsProbabilityMeasure (W H) := hw.1
  have henc : Measurable fun v : Ray => encodePlane (F v) := measurable_encodePlane.comp hFm
  obtain ⟨κ1, hκ1⟩ : ∃ κ : @Kernel (Fld hWin) PlaneCode (nearFld trialDisk) _,
      ∀ H, κ H = (W H).map (fun v => encodePlane (F v)) := by
    refine ⟨@Kernel.mk (Fld hWin) PlaneCode (nearFld trialDisk) _
      (fun H => (W H).map (fun v => encodePlane (F v))) ?_, fun _ => rfl⟩
    refine @Measure.measurable_of_measurable_coe PlaneCode (Fld hWin) _
      (nearFld trialDisk) _ fun C hC => ?_
    simp only [Measure.map_apply henc hC]
    exact hWm _ (henc hC)
  obtain ⟨κ2, hκ2⟩ : ∃ κ : @Kernel (Fld hWin) PlaneCode (nearFld trialDisk) _,
      ∀ H, κ H = (K (moveField O Complex.I 0 H)).map encodePlane := by
    refine ⟨@Kernel.mk (Fld hWin) PlaneCode (nearFld trialDisk) _
      (fun H => (K (moveField O Complex.I 0 H)).map encodePlane) ?_, fun _ => rfl⟩
    refine @Measure.measurable_of_measurable_coe PlaneCode (Fld hWin) _
      (nearFld trialDisk) _ fun C hC => ?_
    simp only [Measure.map_apply measurable_encodePlane hC]
    exact (K.measurable_coe (measurable_encodePlane hC)).comp hmove
  have hκ1f : @IsFiniteKernel (Fld hWin) PlaneCode (nearFld trialDisk) _ κ1 := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun H => ?_⟩⟩
    have := hWp H
    rw [hκ1, Measure.map_apply henc MeasurableSet.univ]
    exact prob_le_one
  have hκ2f : @IsFiniteKernel (Fld hWin) PlaneCode (nearFld trialDisk) _ κ2 := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun H => ?_⟩⟩
    rw [hκ2, Measure.map_apply measurable_encodePlane MeasurableSet.univ]
    exact prob_le_one
  have hμf : IsFiniteMeasure ((gffLaw hWin fun _ => e.sign * lam k).trim hle) :=
    isFiniteMeasure_trim hle
  have hcp : @Measure.compProd (Fld hWin) PlaneCode (nearFld trialDisk) _
        ((gffLaw hWin fun _ => e.sign * lam k).trim hle) κ1 =
      @Measure.compProd (Fld hWin) PlaneCode (nearFld trialDisk) _
        ((gffLaw hWin fun _ => e.sign * lam k).trim hle) κ2 := by
    have hfin : @IsFiniteMeasure (Fld hWin × PlaneCode)
        (@Prod.instMeasurableSpace _ _ (nearFld trialDisk) _)
        (@Measure.compProd (Fld hWin) PlaneCode (nearFld trialDisk) _
          ((gffLaw hWin fun _ => e.sign * lam k).trim hle) κ1) := by
      infer_instance
    refine @Measure.ext_prod (Fld hWin) PlaneCode (nearFld trialDisk) _ _ _ hfin
      fun {A C} hA hC => ?_
    have hL := @Measure.compProd_apply_prod (Fld hWin) PlaneCode (nearFld trialDisk) _
      ((gffLaw hWin fun _ => e.sign * lam k).trim hle) κ1 inferInstance inferInstance A C hA hC
    have hR := @Measure.compProd_apply_prod (Fld hWin) PlaneCode (nearFld trialDisk) _
      ((gffLaw hWin fun _ => e.sign * lam k).trim hle) κ2 inferInstance inferInstance A C hA hC
    rw [hL, hR, restrict_trim hle _ hA,
      lintegral_trim hle (@Kernel.measurable_coe (Fld hWin) PlaneCode (nearFld trialDisk) _ κ1 C hC),
      lintegral_trim hle (@Kernel.measurable_coe (Fld hWin) PlaneCode (nearFld trialDisk) _ κ2 C hC)]
    have e1 : ∀ H, κ1 H C = W H (F ⁻¹' (encodePlane ⁻¹' C)) := by
      intro H
      rw [hκ1, Measure.map_apply henc hC]
      rfl
    have e2 : ∀ H, κ2 H C = K (moveField O Complex.I 0 H) (encodePlane ⁻¹' C) := by
      intro H
      rw [hκ2, Measure.map_apply measurable_encodePlane hC]
    simp only [e1, e2]
    rw [hWint A hA _ (hFm (measurable_encodePlane hC))]
    exact hmain A (hle A hA) _ (measurable_encodePlane hC)
  have hae := @Kernel.ae_eq_of_compProd_eq (Fld hWin) PlaneCode (nearFld trialDisk) _
    ((gffLaw hWin fun _ => e.sign * lam k).trim hle) κ1 κ2 _ hμf hκ1f hκ2f hcp
  -- the exit rays of the kernel are continuous
  have hKc : ∀ᵐ H ∂gffLaw hWin (fun _ => e.sign * lam k),
      K (moveField O Complex.I 0 H) N20_0.planeContᶜ = 0 := by
    have h1 := hmain univ MeasurableSet.univ _ N20_0.measurableSet_planeCont.compl
    rw [Measure.restrict_univ] at h1
    have h0 : wallLaw k e {x | moveI x.2 ∈ (univ : Set (Fld hWin)) ∧ F x.1 ∈ N20_0.planeContᶜ} =
        0 := by
      refine measure_mono_null (fun x hx => ?_) measure_empty
      exact hx.2 (hFc x.1)
    rw [h0] at h1
    exact (lintegral_eq_zero_iff
      ((K.measurable_coe N20_0.measurableSet_planeCont.compl).comp hmoveF)).1 h1.symm
  -- a null set of rays outside of which the rays are regular
  obtain ⟨enc, hencdef⟩ : ∃ enc : Ray → ℕ → PlaneCode,
      enc = fun v n => encodePlane (v n) := ⟨_, rfl⟩
  obtain ⟨dec, hdecdef⟩ : ∃ dec : (ℕ → PlaneCode) → Ray,
      dec = fun c n => decodePlane (c n) := ⟨_, rfl⟩
  have hem : Measurable enc := by
    rw [hencdef]
    exact measurable_pi_iff.2 fun n => measurable_encodePlane.comp (measurable_pi_apply n)
  have hdm : Measurable dec := by
    rw [hdecdef]
    exact measurable_pi_iff.2 fun n => measurable_decodePlane.comp (measurable_pi_apply n)
  have hde : ∀ v : Ray, (∀ n, v n ∈ N20_0.planeCont) → dec (enc v) = v := by
    intro v hv
    rw [hencdef, hdecdef]
    exact funext fun n => decodePlane_encode (hv n)
  have hQm : Measurable fun x : Ray × Fld WallU => (enc x.1, x.2) :=
    (hem.comp measurable_fst).prodMk measurable_snd
  have hQ : ∀ᵐ ω ∂(wallLaw k e).map (fun x => (enc x.1, x.2)),
      regular hWin Complex.I (dec ω.1) := by
    obtain ⟨M, hM⟩ : ∃ M : Set (Ray × Fld WallU),
        M = (toMeasurable (wallLaw k e) {x | ¬regular hWin Complex.I x.1})ᶜ := ⟨_, rfl⟩
    have hMm : MeasurableSet M := hM ▸ (measurableSet_toMeasurable _ _).compl
    have hMfull : ∀ᵐ x ∂wallLaw k e, x ∈ M := by
      rw [ae_iff, show {x | x ∉ M} =
        toMeasurable (wallLaw k e) {x | ¬regular hWin Complex.I x.1} by rw [hM]; ext; simp,
        measure_toMeasurable]
      exact ae_iff.1 (hreg.mono fun x hx => hx.1)
    have hMsub : ∀ x ∈ M, regular hWin Complex.I x.1 := by
      intro x hx
      by_contra h0
      rw [hM] at hx
      exact hx (subset_toMeasurable _ _ h0)
    have hD : ∀ᵐ ω ∂(wallLaw k e).map (fun x => (enc x.1, x.2)), (dec ω.1, ω.2) ∈ M := by
      refine (ae_map_iff hQm.aemeasurable
        (((hdm.comp measurable_fst).prodMk measurable_snd) hMm)).2 ?_
      filter_upwards [hMfull, hreg] with x hx hx'
      change (dec (enc x.1), x.2) ∈ M
      rwa [hde x.1 hx'.2]
    exact hD.mono fun ω hω => hMsub _ hω
  have hQp : IsProbabilityMeasure ((wallLaw k e).map (fun x => (enc x.1, x.2))) :=
    (Measure.isProbabilityMeasure_map_iff hQm.aemeasurable).2 inferInstance
  have hQfst : ∀ᵐ c ∂((wallLaw k e).map (fun x => (enc x.1, x.2))).map Prod.fst,
      regular hWin Complex.I (dec c) := by
    have : SigmaFinite (((wallLaw k e).map (fun x => (enc x.1, x.2))).map Prod.fst) := by
      have : IsProbabilityMeasure
          (((wallLaw k e).map (fun x => (enc x.1, x.2))).map Prod.fst) :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
      infer_instance
    have : Nonempty ((ℕ → PlaneCode) × Fld WallU) := ⟨(fun _ => default, 0)⟩
    exact ae_map_pred_sigmaFinite (p := fun c => regular hWin Complex.I (dec c))
      measurable_fst hQ
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (ℕ → PlaneCode), Z = toMeasurable
      (((wallLaw k e).map (fun x => (enc x.1, x.2))).map Prod.fst)
      {c | ¬regular hWin Complex.I (dec c)} := ⟨_, rfl⟩
  have hZm : MeasurableSet Z := hZ ▸ measurableSet_toMeasurable _ _
  have hZ0 : (wallLaw k e).map (fun x => enc x.1) Z = 0 := by
    have h1 : (((wallLaw k e).map (fun x => (enc x.1, x.2))).map Prod.fst) Z = 0 := by
      rw [hZ, measure_toMeasurable]
      exact ae_iff.1 hQfst
    rw [Measure.map_map measurable_fst hQm] at h1
    exact h1
  obtain ⟨N, hN⟩ : ∃ N : Set Ray,
      N = {v | ∃ n, v n ∉ N20_0.planeCont} ∪ enc ⁻¹' Z := ⟨_, rfl⟩
  have hNm : MeasurableSet N := by
    rw [hN]
    refine MeasurableSet.union ?_ (hem hZm)
    have e1 : {v : Ray | ∃ n, v n ∉ N20_0.planeCont} =
        ⋃ n, (fun v : Ray => v n) ⁻¹' N20_0.planeContᶜ := by
      ext v; simp
    rw [e1]
    exact MeasurableSet.iUnion fun n =>
      measurable_pi_apply n N20_0.measurableSet_planeCont.compl
  have hN0 : ∀ᵐ x ∂wallLaw k e, x.1 ∉ N := by
    have h1 : ∀ᵐ x ∂wallLaw k e, enc x.1 ∉ Z := by
      have h2 : ∀ᵐ c ∂(wallLaw k e).map (fun x => enc x.1), c ∉ Z :=
        measure_eq_zero_iff_ae_notMem.1 hZ0
      exact ae_of_ae_map (hem.comp measurable_fst).aemeasurable h2
    filter_upwards [h1, hreg] with x hx hx'
    rw [hN]
    rintro (⟨n, hn⟩ | h3)
    · exact hn (hx'.2 n)
    · exact hx h3
  have hNreg : ∀ v ∉ N, regular hWin Complex.I v ∧ ∀ n, v n ∈ N20_0.planeCont := by
    intro v hv
    rw [hN, mem_union, not_or] at hv
    have hc : ∀ n, v n ∈ N20_0.planeCont := fun n => by
      by_contra h0
      exact hv.1 ⟨n, h0⟩
    refine ⟨?_, hc⟩
    have h1 : regular hWin Complex.I (dec (enc v)) := by
      by_contra h0
      exact hv.2 (hZ ▸ subset_toMeasurable _ _ h0)
    rwa [hde v hc] at h1
  have hWN : ∀ᵐ H ∂gffLaw hWin (fun _ => e.sign * lam k), W H N = 0 := by
    have h1 := hWint univ MeasurableSet.univ N hNm
    rw [Measure.restrict_univ] at h1
    have h0 : wallLaw k e {x | moveI x.2 ∈ (univ : Set (Fld hWin)) ∧ x.1 ∈ N} = 0 :=
      measure_mono_null (fun x hx => not_not_intro hx.2) (ae_iff.1 hN0)
    rw [h0] at h1
    exact (lintegral_eq_zero_iff ((hWm N hNm).mono hle le_rfl)).1 h1
  -- the good fields
  have toTrim : ∀ (f : Fld hWin → ℝ≥0∞), @Measurable _ _ (nearFld trialDisk) _ f →
      (∀ᵐ H ∂gffLaw hWin (fun _ => e.sign * lam k), f H = 0) →
      ∀ᵐ H ∂(gffLaw hWin fun _ => e.sign * lam k).trim hle, f H = 0 := by
    intro f hf h0
    have hs : MeasurableSet[nearFld trialDisk] {H | f H ≠ 0} :=
      (hf (measurableSet_singleton 0)).compl
    rw [ae_iff, trim_measurableSet_eq hle hs]
    exact ae_iff.1 h0
  have hgood : ∀ᵐ H ∂(gffLaw hWin fun _ => e.sign * lam k).trim hle,
      κ1 H = κ2 H ∧ W H N = 0 ∧ K (moveField O Complex.I 0 H) N20_0.planeContᶜ = 0 := by
    filter_upwards [hae, toTrim _ (hWm N hNm) hWN,
      toTrim _ ((K.measurable_coe N20_0.measurableSet_planeCont.compl).comp hmove) hKc]
      with H h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨T, hTs, hTm, hT0⟩ := @exists_measurable_superset_of_null (Fld hWin)
    (nearFld trialDisk) ((gffLaw hWin fun _ => e.sign * lam k).trim hle) _ (ae_iff.1 hgood)
  refine ⟨Tᶜ, hTm.compl, ?_, fun H hH => ?_⟩
  · rw [compl_compl, ← trim_measurableSet_eq hle hTm]
    exact hT0
  have hH' : κ1 H = κ2 H ∧ W H N = 0 ∧
      K (moveField O Complex.I 0 H) N20_0.planeContᶜ = 0 := by
    by_contra h0
    exact hH (hTs h0)
  obtain ⟨h1, h2, h3⟩ := hH'
  have := hWp H
  have hWae : ∀ᵐ v ∂W H, v ∉ N := measure_eq_zero_iff_ae_notMem.1 h2
  have hex2 : ∀ᵐ v ∂W H, F v = exitRead hWin Complex.I B v := by
    refine hWae.mono fun v hv => ?_
    rw [hFv v ((hNreg v hv).2 m), hmdef]
    rfl
  have hroundtrip : ∀ ν : Measure PlaneRay, (∀ᵐ a ∂ν, a ∈ N20_0.planeCont) →
      (ν.map encodePlane).map decodePlane = ν := by
    intro ν hν
    rw [Measure.map_map measurable_decodePlane measurable_encodePlane]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    exact Measure.map_congr (hν.mono fun a ha => decodePlane_encode ha)
  have hmap : (W H).map F = K (moveField O Complex.I 0 H) := by
    have hL : ∀ᵐ a ∂(W H).map F, a ∈ N20_0.planeCont :=
      (ae_map_iff hFm.aemeasurable N20_0.measurableSet_planeCont).2 (ae_of_all _ hFc)
    have hR : ∀ᵐ a ∂K (moveField O Complex.I 0 H), a ∈ N20_0.planeCont := ae_iff.2 h3
    rw [← hroundtrip _ hL, ← hroundtrip _ hR,
      Measure.map_map measurable_encodePlane hFm]
    rw [hκ1, hκ2] at h1
    exact congrArg (Measure.map decodePlane) h1
  refine ⟨hWp H, hWae.mono fun v hv => (hNreg v hv).1,
    hFm.aemeasurable.congr hex2, ?_⟩
  rw [← hmap]
  exact Measure.map_congr (hex2.mono fun v hv => hv.symm)

end Transfer
end Items

end IGBlueprint.Lib.N27_1.Q025
