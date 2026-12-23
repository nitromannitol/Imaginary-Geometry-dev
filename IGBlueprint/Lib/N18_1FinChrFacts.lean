import IGBlueprint.Lib.N18_1FinChrMean
import IGBlueprint.Lib.StrongMarkovWord
import IGBlueprint.Lib.N4_5StageFacts

/-!
# Node 18.1: the facts on a stage of infinite lifetime, at every positive parameter

`N4_5StageFacts` proves that the stages of an ordinary parameter are regular and transport their marks.
At the critical parameter, which exceeds four, the same facts are read here off the measurable
events `goodM` and `wordM` of the strong Markov property (`transports_of_wordM`, `ae_fine`). With the
reader of `N18_1FinChrRead` the stage, its facts and its path are then recovered from the chord
(`exists_line_reader`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.StrongMarkov (GoodSt wordM imgSt continuous_imgSt ae_goodSt ae_wordM)
open InteractingSLE.Certify2426 InteractingSLE.Theorem14.GW2Bh
open InteractingSLE.MartChar.RealFlow
open InteractingSLE.Theorem14.GW2Sdg (imgState)

theorem frozen_agree (a : Stage) (t : ℝ≥0) :
    EqOn (InteractingSLE.frozenDrive a.W t) (fun s : ℝ => a.W s.toNNReal) (Icc 0 (t : ℝ)) :=
  fun s hs => by simp [InteractingSLE.frozenDrive, min_eq_left hs.2]

/-- The state of a stage in `wordM` at any time, as images under the driver. -/
theorem img_of_wordM {w : Word} {a : Stage} (ha : a ∈ GoodSt) (hm : a ∈ wordM w) (t : ℝ≥0) :
    (∀ i, a.toDrive.left w i t = -rightImg (fun r : ℝ => -a.W r.toNNReal) (-w.xL i) t) ∧
      ∀ j, a.toDrive.right w j t = rightImg (fun r : ℝ => a.W r.toNNReal) (w.xR j) t := by
  have hcW : Continuous fun r : ℝ => a.W r.toNNReal := ha.2.2.1.1.comp continuous_real_toNNReal
  have hq (q : ℚ) : (∀ i, a.toDrive.left w i (q : ℝ).toNNReal =
      -rightImg (fun r : ℝ => -a.W r.toNNReal) (-w.xL i) ((q : ℝ).toNNReal : ℝ≥0)) ∧
      ∀ j, a.toDrive.right w j (q : ℝ).toNNReal =
        rightImg (fun r : ℝ => a.W r.toNNReal) (w.xR j) ((q : ℝ).toNNReal : ℝ≥0) := by
    have h := hm q
    rw [imgStateRead_eq _ _ ha.2.2.1.1.continuousOn] at h
    unfold imgSt imgState at h
    simp only [Prod.mk.injEq, true_and] at h
    refine ⟨fun i => (congrFun h.1 i).trans ?_, fun j => (congrFun h.2 j).trans ?_⟩
    · exact congrArg Neg.neg (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW.neg
        (NNReal.coe_nonneg _) (fun s hs => congrArg Neg.neg (frozen_agree a _ hs)) _)
    · exact InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW (NNReal.coe_nonneg _)
        (frozen_agree a _) _
  obtain ⟨u, -, -, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto (t : ℝ)
  have hlim' : Tendsto (fun n => (u n : ℝ).toNNReal) atTop (𝓝 t) := by
    simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto (t : ℝ)).comp hlim
  have hcR (x : ℝ) : Continuous fun s : ℝ≥0 => rightImg (fun r : ℝ => a.W r.toNNReal) x s :=
    (continuousOn_rightImg hcW x).comp_continuous NNReal.continuous_coe fun s => s.coe_nonneg
  have hcL (x : ℝ) : Continuous fun s : ℝ≥0 => -rightImg (fun r : ℝ => -a.W r.toNNReal) x s :=
    ((continuousOn_rightImg hcW.neg x).comp_continuous NNReal.continuous_coe
      fun s => s.coe_nonneg).neg
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact tendsto_nhds_unique (((ha.2.2.1.2 .left i.val).tendsto t).comp hlim')
      ((((hcL (-w.xL i)).tendsto t).comp hlim').congr fun n => ((hq (u n)).1 i).symm)
  · exact tendsto_nhds_unique (((ha.2.2.1.2 .right j.val).tendsto t).comp hlim')
      ((((hcR (w.xR j)).tendsto t).comp hlim').congr fun n => ((hq (u n)).2 j).symm)

/-- **The marks of a good stage in `wordM` are transported by the driver.** -/
theorem transports_of_wordM {w : Word} (hw : w.ordered) {a : Stage} (ha : a ∈ GoodSt)
    (hm : a ∈ wordM w) : a.toDrive.transports w := by
  have hW : Continuous a.W := ha.2.2.1.1
  have hcW := hW.comp continuous_real_toNNReal
  intro t _
  have hstop : Continuous (a.stopW t) := hW.comp (continuous_const.min continuous_id)
  have hzero : a.stopW t 0 = 0 := by simp [Drive.stopW, ha.2.2.2]
  have hag {r : ℝ≥0} (hr : r ≤ t) : EqOn (fun s : ℝ => a.stopW t s.toNNReal)
      (fun s : ℝ => a.W s.toNNReal) (Icc 0 (r : ℝ)) := fun s hs =>
    (N4_5ZH.stop_agree a t s ⟨hs.1, hs.2.trans (by exact_mod_cast hr)⟩).symm
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, -⟩ := existsUnique_isLeftForceImage hstop hzero (hw.2.1 i)
    refine ⟨v, hv, fun r hr => ?_⟩
    rw [(img_of_wordM ha hm r).1 i, (isLeftForceImage_iff.1 hv).2.2.2]
    congr 1
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW.neg r.coe_nonneg
      (fun s hs => congrArg Neg.neg (hag hr.2 hs)) _).symm
  · obtain ⟨v, hv, -⟩ := existsUnique_isRightForceImage hstop hzero (hw.2.2.2 j)
    refine ⟨v, hv, fun r hr => ?_⟩
    rw [(img_of_wordM ha hm r).2 j, (isRightForceImage_iff.1 hv).2.2.2]
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW r.coe_nonneg (hag hr.2) _).symm

/-- **Almost every stage is fine**, for a positive parameter and an ordered word whose negative
weights sum to more than minus two on each side. -/
theorem ae_fine {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∀ᵐ a ∂stageLaw k w, Fine w a ∧ a ∈ GoodSt ∧ Regular w a := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hEv⟩, hfg⟩, -, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  have hV (s : Side) (i : ℕ) : Measurable fun a : Stage => a.V s i 0 :=
    (measurable_drive_V_at s i 0).comp measurable_toDrive
  have h : ∀ᵐ a ∂stageLaw k w, a.toDrive.frozen w ∧ (∀ i, a.toDrive.left w i 0 = w.xL i) ∧
      ∀ j, a.toDrive.right w j 0 = w.xR j := by
    have hm : MeasurableSet {a : Stage | a.toDrive.frozen w ∧
        (∀ i, a.toDrive.left w i 0 = w.xL i) ∧ ∀ j, a.toDrive.right w j 0 = w.xR j} := by
      refine ((N4_5FrozenObserve.measurableSet_frozen w).preimage measurable_toDrive).inter
        (measurableSet_setOfPred.2 (Measurable.and (Measurable.forall fun i => ?_)
          (Measurable.forall fun j => ?_)))
      · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (hV .left i) measurable_const)
      · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (hV .right j) measurable_const)
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable hm).2 ?_
    filter_upwards [hfg, hEv.2.2.2.2.2] with ω hf hp
    exact ⟨hf.1, hp.2.1, hp.2.2.1⟩
  filter_upwards [h, ae_goodSt hk hw hL hR, ae_wordM hk hw hL hR] with a h hg hm
  exact ⟨⟨h.1, hg.1, hg.2.2.2, transports_of_wordM hw hg hm, hg.2.1⟩, hg,
    h.1, hg.1, hg.2.2.2, h.2⟩

/-- **The stage is read off the chord**, with all its facts. -/
theorem exists_line_reader {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∃ G : Curve → Stage, Measurable G ∧ (∀ᵐ a ∂stageLaw k w, G a.path = a) ∧
      (chordal k w).map G = stageLaw k w ∧ ∀ᵐ c ∂chordal k w, (G c).path = c := by
  obtain ⟨G, hGm, hG⟩ := exists_line_stage w
  have hf := ae_fine hk hw hL hR
  have hGa : ∀ᵐ a ∂stageLaw k w, G a.path = a := by
    filter_upwards [hf] with a ha using hG a ha.2.1 ha.2.2 ha.1.trans
  have hpm : AEMeasurable Stage.path (stageLaw k w) := PathMeasurable.aemeasurable_path hk hw
  have hmap : (chordal k w).map G = stageLaw k w := by
    unfold chordal
    rw [AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hpm]
    exact (Measure.map_congr (g := id) hGa).trans Measure.map_id
  refine ⟨G, hGm, hGa, hmap, ?_⟩
  have hp : ∀ᵐ c ∂chordal k w, Curve.ofRaw (PathMeasurable.raw (G c)) = c := by
    unfold chordal
    refine (ae_map_iff hpm (measurableSet_eq_fun (PathMeasurable.measurable_path'.comp hGm)
      measurable_id)).2 ?_
    filter_upwards [hGa, hf] with a he ha
    change Curve.ofRaw (PathMeasurable.raw (G a.path)) = a.path
    rw [he, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1.gen)]
  filter_upwards [hp, ae_of_ae_map hGm.aemeasurable (hmap.symm ▸ hf)] with c hc hf
  exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hf.1.gen)).trans hc

end IGBlueprint.Lib.N18_1Fin
