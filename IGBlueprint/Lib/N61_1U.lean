import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.N2_1
import IGBlueprint.Lib.N2_5Stage

/-!
# Node 61.1, step (U): identification of chordal laws

* A generated stage with a continuous driver started at `0` has the trace read off its driver
  (`ctrace_killed`, Leo's `LP.drivingTrace_eq`), and this reading only sees the driver before the
  lifetime, so the path is a measurable function `pathOf` of the killed drive (`pathOf_killed`).
* The law of the killed drive does not depend on the evolution (`N2_1.law_eq`), so every chordal
  law of the word `w` is `chordal q w` (`isChordal_eq`).
* With the dilated stage law (`isStageLaw_sdil`) and the dilated path (`path_sdil`), the chordal law
  of a dilated word is the dilated chordal law (`chordal_wdil`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.StageLaw IGBlueprint.Lib.PathMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The stage read off a drive. -/
def mkStage (b : Drive) : Stage := { toDrive := b, η := ctrace b }

/-- The path read off a drive. -/
def pathOf (b : Drive) : Curve := Curve.ofRaw (raw (mkStage b))

theorem measurable_ctrace : Measurable ctrace := by
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  have hW : Measurable fun d : Drive => d.W := measurable_fst.comp hD
  have hl : Measurable fun d : Drive => d.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hD))
  have hdt : Measurable fun d : Drive => (InteractingSLE.LP.drivingTrace (d.life, d.W)).2 :=
    measurable_snd.comp (InteractingSLE.LP.measurable_drivingTrace.comp (hl.prodMk hW))
  exact measurable_creg fun s => (measurable_pi_apply s).comp hdt

theorem measurable_mkStage : Measurable mkStage := by
  refine measurable_of_comap ?_
  simp only [Function.comp_def, mkStage]
  refine measurable_id.prodMk (measurable_ctrace.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext b
  exact decide_eq_true (continuous_creg _)

theorem measurable_pathOf : Measurable pathOf := measurable_path'.comp measurable_mkStage

/-- `raw` only reads the trace and the lifetime. -/
theorem raw_congr {s a : Stage} (h1 : s.η = a.η) (h2 : s.life = a.life) : raw s = raw a := by
  have hg : s ∈ good ↔ a ∈ good := by
    simp only [good, Tail, endPt, endC, mem_setOf_eq, h1, h2]
  have hf : ∀ u : ℝ, s.fromTime u = a.fromTime u := fun u => by
    simp only [Stage.fromTime, Stage.endPoint, h1, h2]
  ext u
  rw [raw_apply, raw_apply, hg, hf]

/-- The trace of a generated stage is read off its killed driver. -/
theorem ctrace_killed {a : Stage} (w : Word) (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) : ctrace (a.toDrive.killed w) = a.η := by
  unfold ctrace
  have hdt := InteractingSLE.LP.drivingTrace_eq hg.1 hW.continuousOn hW0
    (w' := (a.toDrive.killed w).W) fun s hs => if_pos hs
  rw [show (a.toDrive.killed w).life = a.life from rfl, hdt]
  have e : (fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal) = a.η := funext fun t => by
    rcases le_total (t : ℝ≥0∞) a.life with h | h
    · rw [min_eq_left h, ENNReal.toNNReal_coe]
    · rw [min_eq_right h, ← hg.2.2.1 t h]
  rw [e]
  exact creg_eq (N2_5.continuous_eta_of_generated hg)

/-- The path of a generated stage is read off its killed drive. -/
theorem pathOf_killed {a : Stage} (w : Word) (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) : pathOf (a.toDrive.killed w) = a.path := by
  rw [path_eq_raw (good_of_generated hg)]
  exact congrArg Curve.ofRaw (raw_congr (ctrace_killed w hg hW hW0) rfl)

/-- The path law of a stage law is the image by `pathOf` of a killed-drive law. -/
theorem map_path_eq {q : ℝ} {w : Word} (hq : 0 < q) {ν : Measure Stage} (hν : IsStageLaw q w ν)
    (hp : AEMeasurable Stage.path ν) :
    ∃ (e : Experiment) (X : e.space → Drive) (F : MeasureTheory.Filtration ℝ≥0 e.sigma)
      (B : ℝ≥0 → e.space → ℝ), Evolves q w e.law F X B ∧
      ν.map Stage.path = (e.law.map fun ω => (X ω).killed w).map pathOf := by
  obtain ⟨e, Y, ⟨hYm, ⟨F, B, hEv⟩, hae⟩, -, hlaw⟩ := hν
  subst hlaw
  refine ⟨e, Stage.toDrive ∘ Y, F, B, hEv, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hp hYm.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable
      (N2_1.aemeasurable_killed hq hEv)]
  refine Measure.map_congr ?_
  filter_upwards [hae, hEv.2.2.2.2.2] with ω h h3
  exact (pathOf_killed w h.2 h.1.1 h3.1).symm

/-- **(U)** Every chordal law of an ordered word `w` is `chordal q w`. -/
theorem isChordal_eq {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) {J : Measure Curve}
    (hJ : IsChordal q w J) : J = chordal q w := by
  obtain ⟨ν, hν, hp, rfl⟩ := hJ
  have hS : IsStageLaw q w (stageLaw q w) := Classical.epsilon_spec (exists_isStageLaw hq hw)
  obtain ⟨e₁, X₁, F₁, B₁, h₁, E₁⟩ := map_path_eq hq hν hp
  obtain ⟨e₂, X₂, F₂, B₂, h₂, E₂⟩ := map_path_eq hq hS (aemeasurable_path hq hw)
  show ν.map Stage.path = (stageLaw q w).map Stage.path
  rw [E₁, E₂, N2_1.law_eq hq hw h₁ h₂]

theorem aemeasurable_path_of {q : ℝ} {w : Word} {μ : Measure Stage} (hμ : IsStageLaw q w μ) :
    AEMeasurable Stage.path μ := by
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hμ
  refine ⟨fun a => Curve.ofRaw (raw a), measurable_path', ?_⟩
  have hgood : ∀ᵐ a ∂μ, a ∈ good := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ good) hXa measurableSet_good]
    filter_upwards [hae] with ω h
    exact good_of_generated h.2
  filter_upwards [hgood] with a ha
  exact path_eq_raw ha

theorem ordered_wdil {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : (wdil k w).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  unfold Word.ordered
  rw [xL_wdil, xR_wdil]
  unfold InteractingSLE.IsOrderedForceWord
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 (show Fin.cast _ i ≤ Fin.cast _ j from hij)) hk.le
  · have := h2 (Fin.cast (length_left k w).symm i)
    show k * _ ≤ 0
    nlinarith
  · exact mul_le_mul_of_nonneg_left (h3 (show Fin.cast _ i ≤ Fin.cast _ j from hij)) hk.le
  · have := h4 (Fin.cast (length_right k w).symm i)
    show 0 ≤ k * _
    nlinarith

theorem map_eq_ofRaw {f : Sph → Sph} (hf : Continuous f) (A : Curve) :
    A.map f = Curve.ofRaw ((ContinuousMap.mk f hf).comp A.rep) := by
  have hR : (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = (f ∘ A.run) u) =
      (ContinuousMap.mk f hf).comp A.rep := by
    refine ContinuousMap.ext fun u => ?_
    rw [N1_2.ofFun_spec (hf.comp_continuousOn (N1_2.continuousOn_run _)) u,
      ContinuousMap.comp_apply, Function.comp_apply, N1_2.run_eq_rep]
    rfl
  rw [← hR]
  rfl

theorem measurable_cmap {f : Sph → Sph} (hf : Continuous f) : Measurable fun A : Curve => A.map f := by
  have e : (fun A : Curve => A.map f) =
      fun A => Curve.ofRaw ((ContinuousMap.mk f hf).comp A.rep) := funext (map_eq_ofRaw hf)
  rw [e]
  exact continuous_ofRaw.measurable.comp
    ((ContinuousMap.continuous_postcomp _).measurable.comp CurveRepMeasurable.measurable_rep)

/-- **(U), dilation form.** The chordal law of the dilated word is the dilated chordal law. -/
theorem chordal_wdil {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) {c : ℝ≥0} (hc : c ≠ 0) :
    chordal q (wdil (√(c : ℝ))⁻¹ w) = (chordal q w).map fun A => A.map (dilation (√(c : ℝ))⁻¹) := by
  have hpos : 0 < (√(c : ℝ))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)))
  have hS : IsStageLaw q w (stageLaw q w) := Classical.epsilon_spec (exists_isStageLaw hq hw)
  have hS' := isStageLaw_sdil hc hS
  have hp' := aemeasurable_path_of hS'
  have hp := aemeasurable_path_of hS
  have hDm := measurable_cmap (continuous_dilation hpos.ne')
  rw [← isChordal_eq hq (ordered_wdil hpos hw) ⟨_, hS', hp', rfl⟩]
  show ((stageLaw q w).map (sdil c)).map Stage.path =
    ((stageLaw q w).map Stage.path).map fun A => A.map (dilation (√(c : ℝ))⁻¹)
  obtain ⟨e, Y, ⟨hYm, -, hae⟩, -, hlaw⟩ := hS
  rw [← hlaw] at hp hp' ⊢
  rw [Measure.map_map (measurable_sdil hc) hYm] at hp' ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hp' ((measurable_sdil hc).comp hYm).aemeasurable,
    AEMeasurable.map_map_of_aemeasurable hp hYm.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable hDm.aemeasurable (hp.comp_aemeasurable hYm.aemeasurable)]
  refine Measure.map_congr ?_
  filter_upwards [hae] with ω h
  exact path_sdil hc h.2

end IGBlueprint.Lib.N61_1
