import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N2_3KK
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import LQGMetric.Field.StandardBorelRange

/-! # Node 4.6: almost sure statements on a realization transfer to the coupled law

The restart clauses of node 4.6 are almost sure statements over `coupled k w` about events that
are not known to be measurable (they quantify over all cut times). They are proved on a standard
Borel realization of the coupling. To transfer them to the law, the image of a full-measure Borel
set is analytic, hence null-measurable (Lusin; `InteractingSLE.nullMeasurableSet_image_of_measurable`),
read through an observation that is injective on a measurable set carrying the law.

* **`ae_map_of_injOn`**: the transfer through an injective observation into a standard Borel
  space.
* `stageObs`: the values of a stage at a dense sequence of times, injective on stages with
  continuous processes (`injOn_stageObs`).
* **`ae_map_stage`**: the transfer for laws on `Stage × HField` carried by continuous stages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint
open scoped Classical

/-- **Transfer of an almost sure statement to an image law.** If `f` maps a standard Borel
probability space into `Y`, and an observation `e` of `Y` into a standard Borel space is injective
on a measurable set `C` carrying `f`, then a property holding almost surely along `f` holds almost
everywhere under the law of `f`, measurable or not. -/
theorem ae_map_of_injOn {Ω Y Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → Y} (hf : Measurable f) {e : Y → Z} (he : Measurable e)
    {C : Set Y} (hC : MeasurableSet C) (hinj : InjOn e C) (hfC : ∀ᵐ ω ∂P, f ω ∈ C)
    {Q : Y → Prop} (hQ : ∀ᵐ ω ∂P, Q (f ω)) : ∀ᵐ y ∂P.map f, Q y := by
  set g : Ω → Z := e ∘ f with hg
  have hgm : Measurable g := he.comp hf
  -- a Borel set of full measure along which the property holds
  have hN : P {ω | ¬ (f ω ∈ C ∧ Q (f ω))} = 0 := ae_iff.1 (hfC.and hQ)
  obtain ⟨N, hNsup, hNm, hN0⟩ := exists_measurable_superset_of_null hN
  set G := Nᶜ with hGdef
  have hG : ∀ ω ∈ G, f ω ∈ C ∧ Q (f ω) := fun ω hω => by
    by_contra h
    exact hω (hNsup h)
  set S := g '' G with hSdef
  have hS : NullMeasurableSet S (P.map g) :=
    InteractingSLE.nullMeasurableSet_image_of_measurable hgm hNm.compl _
  obtain ⟨B, hBS, hBm, hBae⟩ := hS.exists_measurable_subset_ae_eq
  have hSc : (P.map g) Sᶜ = 0 := by
    rw [Measure.map_apply₀ hgm.aemeasurable hS.compl]
    refine measure_mono_null (fun ω hω => ?_) hN0
    by_contra h
    exact hω ⟨ω, h, rfl⟩
  have hBc : (P.map g) Bᶜ = 0 := by
    rw [measure_congr hBae.compl]
    exact hSc
  have hB : ∀ᵐ ω ∂P, g ω ∈ B := by
    refine (ae_map_iff hgm.aemeasurable hBm).1 ?_
    show B ∈ ae (P.map g)
    rw [← compl_compl B, compl_mem_ae_iff]
    exact hBc
  have hA : MeasurableSet (e ⁻¹' B ∩ C) := (he hBm).inter hC
  have hfA : ∀ᵐ y ∂P.map f, y ∈ e ⁻¹' B ∩ C := by
    refine (ae_map_iff hf.aemeasurable hA).2 ?_
    filter_upwards [hB, hfC] with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hfA] with y ⟨hyB, hyC⟩
  obtain ⟨ω, hωG, hω⟩ := hBS hyB
  obtain ⟨hωC, hωQ⟩ := hG ω hωG
  have : f ω = y := hinj hωC hyC hω
  rw [← this]
  exact hωQ

/-! ### The observation of a stage at a dense sequence of times -/

/-- A dense sequence of times. -/
def tq : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

/-- The stages whose processes are continuous. -/
def ContStage : Set Stage :=
  {a | Continuous a.W ∧ (∀ s i, Continuous (a.V s i)) ∧ Continuous a.η}

/-- The values of a stage at the dense times, and its lifetime. -/
def stageObs (a : Stage) : (ℕ → ℝ) × (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ) × ℝ≥0∞ × (ℕ → ℂ) :=
  (fun q => a.W (tq q), fun i q => a.V .left i (tq q), fun i q => a.V .right i (tq q), a.life,
    fun q => a.η (tq q))

theorem measurable_stage_parts :
    Measurable (fun a : Stage => a.W) ∧ Measurable (fun a : Stage => a.V) ∧
      Measurable (fun a : Stage => a.life) ∧
      Measurable (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) ∧
      Measurable (fun a : Stage => a.η) ∧ Measurable (fun a : Stage => decide (Continuous a.η)) := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have hD := hDr.comp (measurable_fst.comp hS)
  exact ⟨measurable_fst.comp hD, measurable_fst.comp (measurable_snd.comp hD),
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hD)),
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hD)),
    measurable_fst.comp (measurable_snd.comp hS), measurable_snd.comp (measurable_snd.comp hS)⟩

theorem measurable_stageObs : Measurable stageObs := by
  obtain ⟨hW, hV, hl, -, hη, -⟩ := measurable_stage_parts
  have hVs : ∀ s : Side, Measurable fun a : Stage => a.V s := fun s =>
    (measurable_pi_apply s).comp hV
  refine (measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp hW).prodMk
    ((measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp (hVs .left))).prodMk
    ((measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp (hVs .right))).prodMk
    (hl.prodMk (measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp hη))))

theorem measurableSet_contStage : MeasurableSet ContStage := by
  obtain ⟨-, -, -, hd, -, hdη⟩ := measurable_stage_parts
  have e : ContStage = (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)))
      ⁻¹' {true} ∩ (fun a : Stage => decide (Continuous a.η)) ⁻¹' {true} := by
    ext a
    simp only [ContStage, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
      decide_eq_true_eq, and_assoc]
  rw [e]
  exact (hd (measurableSet_singleton _)).inter (hdη (measurableSet_singleton _))

theorem eq_of_dense {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℝ≥0 → X}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ q, f (tq q) = g (tq q)) : f = g :=
  Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) hf hg (by
    rintro _ ⟨q, rfl⟩
    exact h q)

theorem injOn_stageObs : InjOn stageObs ContStage := by
  rintro ⟨⟨W, V, l⟩, η⟩ ⟨hW, hV, hη⟩ ⟨⟨W', V', l'⟩, η'⟩ ⟨hW', hV', hη'⟩ h
  simp only [stageObs, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have eW : W = W' := eq_of_dense hW hW' fun q => congrFun h1 q
  have eη : η = η' := eq_of_dense hη hη' fun q => congrFun h5 q
  have eV : V = V' := by
    funext s i
    cases s
    · exact eq_of_dense (hV _ i) (hV' _ i) fun q => congrFun (congrFun h2 i) q
    · exact eq_of_dense (hV _ i) (hV' _ i) fun q => congrFun (congrFun h3 i) q
  subst eW eη eV h4
  rfl

/-- **Transfer to a law on `Stage × HField` carried by continuous stages.** -/
theorem ae_map_stage {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → Stage × HField} (hf : Measurable f)
    (hfC : ∀ᵐ ω ∂P, (f ω).1 ∈ ContStage) {Q : Stage × HField → Prop}
    (hQ : ∀ᵐ ω ∂P, Q (f ω)) : ∀ᵐ y ∂P.map f, Q y := by
  letI : StandardBorelSpace (ℝ≥0∞ × (ℕ → ℂ)) := StandardBorelSpace.prod
  letI : StandardBorelSpace ((ℕ → ℕ → ℝ) × ℝ≥0∞ × (ℕ → ℂ)) := StandardBorelSpace.prod
  letI : StandardBorelSpace ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ) × ℝ≥0∞ × (ℕ → ℂ)) :=
    StandardBorelSpace.prod
  letI : StandardBorelSpace ((ℕ → ℝ) × (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ) × ℝ≥0∞ × (ℕ → ℂ)) :=
    StandardBorelSpace.prod
  letI : StandardBorelSpace (((ℕ → ℝ) × (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ) × ℝ≥0∞ × (ℕ → ℂ)) × HField) :=
    StandardBorelSpace.prod
  refine ae_map_of_injOn hf (measurable_stageObs.prodMap measurable_id)
    (measurableSet_contStage.prod MeasurableSet.univ) ?_ (by
      filter_upwards [hfC] with ω hω
      exact ⟨hω, trivial⟩) hQ
  rintro ⟨a, T⟩ ⟨ha, -⟩ ⟨b, U⟩ ⟨hb, -⟩ h
  simp only [Prod.map, Prod.mk.injEq, id] at h
  have e1 : a = b := injOn_stageObs ha hb h.1
  rw [e1, h.2]

end IGBlueprint.Lib.N4_6

namespace IGBlueprint.Lib.N4_6

open IGBlueprint IGBlueprint.Lib.N2_3KK InteractingSLE.Exist.Staged InteractingSLE.Sec2.Assembly
open LQGMetric InteractingSLE.Exist.Param12 InteractingSLE

theorem contStage_stageN {nL nR : ℕ} (θ : WordData nL nR) (x : XCode nL nR) :
    stageN θ x ∈ ContStage := by
  refine ⟨StageLaw.continuous_frzPath _ _ _, fun s i => ?_, StageLaw.continuous_creg _⟩
  show Continuous (mkVn θ.1.1 θ.1.2 (cζ x) (cvL x) (cvR x) s i)
  cases s
  · by_cases h : i < nL
    · simp only [mkVn, dif_pos h]; exact StageLaw.continuous_frzPath _ _ _
    · simp only [mkVn, dif_neg h]; exact continuous_const
  · by_cases h : i < nR
    · simp only [mkVn, dif_pos h]; exact StageLaw.continuous_frzPath _ _ _
    · simp only [mkVn, dif_neg h]; exact continuous_const

/-- **M1: almost sure statements on the canonical realization hold under the coupled law.** For an
ordered word and a canonical coupling law `π` of its data, a property that holds for almost every
canonical sample `(code, field)` read through `stageN` holds `coupled k w`-almost everywhere. No
measurability of the property is needed. -/
theorem ae_coupled_of_canon {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {π : Measure (XCode w.left.length w.right.length × DistOn upperHalfPlaneOpens)}
    [IsProbabilityMeasure π] (hC : CanonCond k (wdOf w) π) {Q : Stage × HField → Prop}
    (hQ : ∀ᵐ y ∂π, Q (stageN (wdOf w) y.1, (y.2 : HField))) : ∀ᵐ p ∂coupled k w, Q p := by
  let _ : StandardBorelSpace (XCode w.left.length w.right.length × DistOn upperHalfPlaneOpens) :=
    StandardBorelSpace.prod
  rw [coupled_eq_canon hk hw hC]
  exact ae_map_stage ((measurable_stageN.comp (measurable_const.prodMk measurable_fst)).prodMk
    measurable_snd) (ae_of_all _ fun y => contStage_stageN _ _) hQ

end IGBlueprint.Lib.N4_6
