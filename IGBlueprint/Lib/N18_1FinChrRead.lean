import IGBlueprint.Lib.N18_1FinMis
import IGBlueprint.Lib.N4_5StageRead
import IGBlueprint.Lib.RawPrefixMatch

/-!
# Node 18.1: a stage of infinite lifetime is read off its path

The path of the critical counterflow is not simple, so the reader of `N4_5StageRead` does not apply.
For an infinite lifetime the path still determines the stage: a prefix match of two equal
paths identifies the initial pieces, hence the hulls, the capacities and the driver
(`driver_eq_of_path`). The theorem of Lusin and Souslin on standard Borel stage codes gives a Borel
reader of the driver (`exists_line_driver`), and the marks are the images of their seeds under the
driver (`exists_line_stage`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_5ZF
open IGBlueprint.Lib.StrongMarkov (GoodSt goodM goodM_sub mem_goodM measurableSet_goodM
  hull_eq_fillH continuous_realDriver realDriver_zero)
open InteractingSLE.Sec2.Assembly (enc)
open InteractingSLE.Certify2426 InteractingSLE.Theorem14.GW2Bh

/-! ### The path determines the driver -/

theorem raw_Iic {a : Stage} (ha : a.generated) (s : ℝ≥0) :
    raw a '' Iic (par s) = pt '' (a.η '' Icc 0 s) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu (par_lt s)
    have hle := tm_strictMonoOn.monotoneOn ⟨u.2.1, hu1⟩ ⟨(par s).2.1, par_lt s⟩ hu
    rw [tm_par] at hle
    exact ⟨_, ⟨tm u, ⟨zero_le, hle⟩, rfl⟩, (raw_lt ha hu1).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨par t, ?_, raw_par ha t⟩
    by_contra hn
    have h := tm_strictMonoOn ⟨(par s).2.1, par_lt s⟩ ⟨(par t).2.1, par_lt t⟩ (not_le.1 hn)
    rw [tm_par, tm_par] at h
    exact h.not_ge ht.2

/-- Equal paths have equal hulls at equal capacities. -/
theorem hull_eq_of_path {a b : Stage} (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (h : a.path = b.path)
    (s : ℝ≥0) : QuantumZipper.fwdHull a.toDrive.realDriver s =
      QuantumZipper.fwdHull b.toDrive.realDriver s := by
  have hraw : Curve.ofRaw (raw a) = Curve.ofRaw (raw b) := by
    rw [← path_eq_raw (good_of_generated ha.1), ← path_eq_raw (good_of_generated hb.1), h]
  obtain ⟨v, hv, hpre⟩ := N24_5.exists_match (matchCost_eq_zero_of_ofRaw_eq hraw) (par s)
  have hv1 : (v : ℝ) < 1 := by
    by_contra hn
    have e : v = 1 := Subtype.ext (le_antisymm v.2.2 (not_lt.1 hn))
    rw [e, raw_one hb.1 hb.2.1, raw_par ha.1] at hv
    simp [pole, pt] at hv
  have hvt : par (tm v) = v :=
    Subtype.ext (tm_injOn ⟨(par (tm v)).2.1, par_lt _⟩ ⟨v.2.1, hv1⟩ (tm_par _))
  rw [← hvt, raw_Iic ha.1, raw_Iic hb.1] at hpre
  have htr := OnePoint.coe_injective.image_injective hpre
  have hhull : QuantumZipper.fwdHull a.toDrive.realDriver s =
      QuantumZipper.fwdHull b.toDrive.realDriver (tm v) := by
    rw [hull_eq_fillH ha, hull_eq_fillH hb, htr]
  have hst : s = tm v := by
    have e := InteractingSLE.HPHull.hcap_congr
      (A := ⟨_, InteractingSLE.isHPHull_fwdHull (continuous_realDriver ha) s.2⟩)
      (B := ⟨_, InteractingSLE.isHPHull_fwdHull (continuous_realDriver hb) (tm v).2⟩) hhull
    rw [InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq (continuous_realDriver ha) s.2,
      InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq (continuous_realDriver hb) (tm v).2] at e
    exact NNReal.eq (mul_left_cancel₀ (two_ne_zero (α := ℝ)) e)
  rw [hhull, ← hst]

/-- **The path of an infinite stage determines its driver.** -/
theorem driver_eq_of_path {a b : Stage} (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (h : a.path = b.path) :
    a.W = b.W := by
  funext t
  have h1 := InteractingSLE.Sec6.eqOn_of_fwdHull_eq (continuous_realDriver ha)
    (continuous_realDriver hb) (realDriver_zero ha) (realDriver_zero hb) t.coe_nonneg (fun s hs => by
      have := hull_eq_of_path ha hb h s.toNNReal
      rwa [Real.coe_toNNReal s hs.1] at this)
    (show (t : ℝ) ∈ Icc (0 : ℝ) t from ⟨t.coe_nonneg, le_rfl⟩)
  have e : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  unfold Drive.realDriver at h1
  rwa [e] at h1

/-! ### A Borel reader of the driver -/

/-- The code of the driver alone, with infinite lifetime. -/
def drvCode (a : Stage) : StageCode := (⊤, enc a.W, fun _ => enc fun _ => 0, fun _ => enc fun _ => 0)

theorem measurable_drvCode : Measurable drvCode :=
  measurable_const.prodMk
    ((measurable_enc_comp fun t => (measurable_drive_W_at t).comp measurable_toDrive).prodMk
      (measurable_const.prodMk measurable_const))

/-- The codes of drivers of good stages. -/
def lineCodes : Set StageCode := {c | drvCode (decode c) = c ∧ decode c ∈ goodM}

theorem measurableSet_lineCodes : MeasurableSet lineCodes := by
  have : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  exact (measurableSet_eq_fun (measurable_drvCode.comp measurable_decode) measurable_id).inter
    (measurable_decode measurableSet_goodM)

theorem decode_drvCode {a : Stage} (ha : a ∈ GoodSt) :
    (decode (drvCode a)).W = a.W ∧ (decode (drvCode a)).η = a.η ∧
      decode (drvCode a) ∈ GoodSt := by
  obtain ⟨hg, hl, hc, h0⟩ := ha
  have hW : (decode (drvCode a)).W = a.W := regC_enc hc.1
  have hη : (decode (drvCode a)).η = a.η := by
    show StageLaw.ctrace (decodeDrive (drvCode a)) = a.η
    have hdt : (InteractingSLE.LP.drivingTrace (a.life, a.W)).2 =
        fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal :=
      congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq hg.1 hc.1.continuousOn h0
        fun _ _ => rfl)
    have e : (decodeDrive (drvCode a)).W = a.W := hW
    unfold StageLaw.ctrace
    rw [e, show (decodeDrive (drvCode a)).life = a.life from hl.symm, hdt,
      StageLaw.creg_eq (InteractingSLE.Exist.continuous_trace_min hg.1.2.1)]
    funext t
    rw [hl, min_eq_left le_top, ENNReal.toNNReal_coe]
  refine ⟨hW, hη, ?_, rfl, ⟨continuous_regC _, fun s i => continuous_regC _⟩, by rw [hW]; exact h0⟩
  unfold Stage.generated
  rw [hW, hη, show (decode (drvCode a)).life = a.life from hl.symm]
  exact hg

theorem path_congr {a b : Stage} (hl : a.life = b.life) (hη : a.η = b.η) : a.path = b.path := by
  unfold Stage.path Stage.fromTime Stage.endPoint
  rw [hl, hη]

/-- **A Borel map reads the driver of every good stage off its path.** -/
theorem exists_line_driver :
    ∃ R : Curve → ℝ≥0 → ℝ, Measurable R ∧ ∀ a ∈ GoodSt, R a.path = a.W := by
  let f : StageCode → Curve := fun c => Curve.ofRaw (raw (decode c))
  have hfm : Measurable f := measurable_path'.comp measurable_decode
  have hfp : ∀ c ∈ lineCodes, f c = (decode c).path := fun c hc =>
    (path_eq_raw (good_of_generated (goodM_sub hc.2).1)).symm
  have hi : InjOn f lineCodes := fun a ha b hb he => by
    rw [hfp a ha, hfp b hb] at he
    have hW := driver_eq_of_path (goodM_sub ha.2) (goodM_sub hb.2) he
    rw [← ha.1, ← hb.1]
    unfold drvCode
    rw [hW]
  have : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  let F : lineCodes → Curve := f ∘ Subtype.val
  have hF : MeasurableEmbedding F := by
    refine ⟨injOn_iff_injective.1 hi, hfm.comp measurable_subtype_coe, fun A hA => ?_⟩
    have hAm := (MeasurableEmbedding.subtype_coe measurableSet_lineCodes).measurableSet_image.2 hA
    have h := hAm.image_of_measurable_injOn hfm (hi.mono (Subtype.coe_image_subset _ _))
    rwa [← image_comp] at h
  obtain ⟨R, hR, hcomp⟩ := hF.exists_measurable_extend
    (g := ((↑) : lineCodes → StageCode)) measurable_subtype_coe
    (fun _ => inferInstance : Curve → Nonempty StageCode)
  refine ⟨fun c => (decode (R c)).W, measurable_decodeDrive_W.comp hR, fun a ha => ?_⟩
  obtain ⟨hW, hη, hG⟩ := decode_drvCode ha
  have hc : drvCode a ∈ lineCodes := by
    refine ⟨?_, mem_goodM hG⟩
    unfold drvCode at hW ⊢
    rw [hW]
  have hFc : F ⟨drvCode a, hc⟩ = a.path :=
    (hfp _ hc).trans (path_congr ha.2.1.symm hη)
  show (decode (R a.path)).W = a.W
  rw [← hFc, show R (F ⟨drvCode a, hc⟩) = drvCode a from congrFun hcomp ⟨_, hc⟩]
  exact hW

/-- **A Borel map reads every good regular stage off its path.** -/
theorem exists_line_stage (w : Word) :
    ∃ G : Curve → Stage, Measurable G ∧ ∀ a ∈ GoodSt, Regular w a → a.toDrive.transports w →
      G a.path = a := by
  obtain ⟨R, hR, hrec⟩ := exists_line_driver
  let p : Curve → Paths w := fun c => (⊤, R c,
    (fun i t => -rightImgRead t (-w.xL i) (fun u => -R c u)), fun j t => rightImgRead t (w.xR j) (R c))
  have hm : Measurable p := by
    have hneg : Measurable fun c => fun u => -R c u :=
      measurable_pi_iff.2 fun u => ((measurable_pi_apply u).comp hR).neg
    exact measurable_const.prodMk (hR.prodMk
      ((measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t =>
        ((measurable_rightImgRead t (-w.xL i)).comp hneg).neg).prodMk
        (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun t =>
          (measurable_rightImgRead t (w.xR j)).comp hR)))
  refine ⟨stageOfPaths w ∘ p, measurable_stageOfPaths.comp hm, fun a hg ha htr => ?_⟩
  have e := hrec a hg
  refine stageOfPaths_eq ha ⟨hg.2.1.symm, fun t ht => ?_⟩
  change R a.path t = a.W t ∧
    (∀ i, -rightImgRead t (-w.xL i) (fun u => -R a.path u) = a.toDrive.left w i t) ∧
      ∀ j, rightImgRead t (w.xR j) (R a.path) = a.toDrive.right w j t
  rw [e]
  refine ⟨rfl, fun i => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, hve⟩ := (htr t ht).1 i
    rw [hve ⟨zero_le, le_rfl⟩, (isLeftForceImage_iff.1 hv).2.2.2 t]
    rw [rightImgRead_eq _ (show ContinuousOn (fun u => -a.W u) (Iic t) from ha.1.1.neg.continuousOn)]
    congr 2
    funext s
    simp only [InteractingSLE.frozenDrive, Drive.stopW,
      Monotone.map_min (fun _ _ h => Real.toNNReal_mono h), Real.toNNReal_coe, min_comm]
  · obtain ⟨v, hv, hve⟩ := (htr t ht).2 j
    rw [hve ⟨zero_le, le_rfl⟩, (isRightForceImage_iff.1 hv).2.2.2 t,
      rightImgRead_eq _ ha.1.1.continuousOn]
    congr 1
    funext s
    simp only [InteractingSLE.frozenDrive, Drive.stopW,
      Monotone.map_min (fun _ _ h => Real.toNNReal_mono h), Real.toNNReal_coe, min_comm]

end IGBlueprint.Lib.N18_1Fin
