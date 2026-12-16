import IGBlueprint.Lib.StageMarkovW
import IGBlueprint.Restart

/-!
# The Markov property of a stage law at a fixed time

* (M3) `PastMeasurable w t B`: `B` is measurable for Leo's `killedDrivingSigma` of the stage up to
  time `t`. Its pull-back by a run lies in the run's filtration at `t` (`measurableSet_of_past`).
* `stage_markov_of`: the stage Markov property of report 0351, from the identification (M2) of
  the lifted future with the path of the restarted history (taken as the hypothesis `hlift`).
  The proof pulls back to an experiment, applies `hist_markov` and reads the kernel through
  `chordal_wd` (M1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StageMarkov

open IGBlueprint InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

theorem stW (t : ℝ≥0) : Measurable fun a : Stage => a.W t := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hD : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp (hD.comp (measurable_fst.comp hS)))

theorem stV (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun a : Stage => a.V s i t := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hD : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have hV : Measurable fun a : Stage => a.V :=
    measurable_fst.comp (measurable_snd.comp (hD.comp (measurable_fst.comp hS)))
  exact measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_pi_iff.1 hV s) i) t

/-- The restarted killed history of a stage. -/
abbrev stSh (w : Word) (t : ℝ≥0) : Stage → HistorySpace w.left.length w.right.length :=
  shiftHist (fun s (a : Stage) => a.W s) (fun i s (a : Stage) => a.toDrive.left w i s)
    (fun j s (a : Stage) => a.toDrive.right w j s) (fun a : Stage => a.life) t

/-- The mark positions of a stage at time `t`, relative to the tip. -/
abbrev stSt (w : Word) (t : ℝ≥0) : Stage → St w.left.length w.right.length :=
  startAt (fun s (a : Stage) => a.W s) (fun i s (a : Stage) => a.toDrive.left w i s)
    (fun j s (a : Stage) => a.toDrive.right w j s) t

/-- **(M3) Past events**: measurable for the killed driving σ-algebra up to `t`. -/
def PastMeasurable (w : Word) (t : ℝ≥0) (B : Set Stage) : Prop :=
  MeasurableSet[InteractingSLE.killedDrivingSigma (fun s (a : Stage) => a.W s)
    (fun i s (a : Stage) => a.toDrive.left w i s) (fun j s (a : Stage) => a.toDrive.right w j s)
    (fun a : Stage => a.life) t] B

theorem measurable_killed_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ} (hX : InteractingSLE.AdaptedBefore 𝓕 ζ X) (r : ℝ≥0) :
    Measurable[𝓕 r] fun ω => if (r : ℝ≥0∞) < ζ ω then X r ω else 0 := by
  intro A hA
  have h1 : MeasurableSet[𝓕 r] {ω | (r : ℝ≥0∞) < ζ ω ∧ X r ω ∈ A} := hX r A hA
  have h2 : MeasurableSet[𝓕 r] {ω | (r : ℝ≥0∞) < ζ ω} := by
    simpa using hX r univ MeasurableSet.univ
  by_cases h0 : (0 : ℝ) ∈ A
  · convert h1.union h2.compl using 1
    ext ω; by_cases hω : (r : ℝ≥0∞) < ζ ω <;> simp [hω, h0]
  · convert h1 using 1
    ext ω; by_cases hω : (r : ℝ≥0∞) < ζ ω <;> simp [hω, h0]

/-- The pull-back of a past event by a run lies in the filtration at `t`. -/
theorem measurableSet_of_past {w : Word} {t : ℝ≥0} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
    (hW : InteractingSLE.AdaptedBefore 𝓕 (fun ω => (X ω).life) (fun s ω => (X ω).W s))
    (hL : ∀ i, InteractingSLE.AdaptedBefore 𝓕 (fun ω => (X ω).life)
      (fun s ω => (X ω).toDrive.left w i s))
    (hR : ∀ j, InteractingSLE.AdaptedBefore 𝓕 (fun ω => (X ω).life)
      (fun s ω => (X ω).toDrive.right w j s))
    {B : Set Stage} (hB : PastMeasurable w t B) : MeasurableSet[𝓕 t] (X ⁻¹' B) := by
  have hle : InteractingSLE.killedDrivingSigma (fun s (a : Stage) => a.W s)
      (fun i s (a : Stage) => a.toDrive.left w i s) (fun j s (a : Stage) => a.toDrive.right w j s)
      (fun a : Stage => a.life) t ≤ MeasurableSpace.map X (𝓕 t) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨r, hr, A, hA, rfl⟩
    show MeasurableSet[𝓕 t] (X ⁻¹' _)
    have kW := measurable_killed_le hW r
    have kL := fun i => measurable_killed_le (hL i) r
    have kR := fun j => measurable_killed_le (hR j) r
    have hg : Measurable[𝓕 r] fun ω =>
        ((if (r : ℝ≥0∞) < (X ω).life then (X ω).W r else 0),
          (fun i => if (r : ℝ≥0∞) < (X ω).life then (X ω).toDrive.left w i r else 0),
          (fun j => if (r : ℝ≥0∞) < (X ω).life then (X ω).toDrive.right w j r else 0)) := by
      letI : MeasurableSpace Ω := 𝓕 r
      exact kW.prodMk ((measurable_pi_iff.2 kL).prodMk (measurable_pi_iff.2 kR))
    have hζ : MeasurableSet[𝓕 r] {ω | (r : ℝ≥0∞) < (X ω).life} := by
      simpa using hW r univ MeasurableSet.univ
    refine 𝓕.mono hr _ ?_
    convert hζ.inter (hg hA) using 1
    ext ω
    by_cases hω : (r : ℝ≥0∞) < (X ω).life <;> simp [hω]
  exact hle B hB

/-- Ordered separated positions at a fixed positive time before the lifetime. -/
theorem ae_startAt_good {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : ℝ≥0∞) < ζ ω → startAt W VL VR t ω ∈ GoodStart := by
  filter_upwards [hE.2.2.2.2] with ω hp htζ
  refine ⟨⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩, ?_⟩
  · have h := hp.2.2.2.2.2.2.1 t htζ hij
    simp only [startAt]
    simp only at h
    linarith
  · have h := hp.2.2.2.2.2.2.2.1 t htζ i
    simp only [startAt]
    linarith
  · have h := hp.2.2.2.2.2.2.2.2.2.1 t htζ hij
    simp only [startAt]
    simp only at h
    linarith
  · have h := hp.2.2.2.2.2.2.2.2.1 t htζ j
    simp only [startAt]
    linarith
  · exact InteractingSLE.Sec2.Restart.sepStart_restart hp ht htζ

/-- **The stage Markov property at a fixed time**, given the identification (M2) of the lifted
future with the path of the restarted history. -/
theorem stage_markov_of {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {B : Set Stage} (hB : PastMeasurable w t B) {A : Set Curve} (hA : MeasurableSet A)
    (hlift : ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life →
      a.liftedFuture t = N61_1.pathOf (Ψ w (stSh w t a))) :
    stageLaw K w {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ a.liftedFuture t ∈ A} =
      ∫⁻ a in {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life}, chordal K (a.reword w t) A ∂stageLaw K w := by
  have hf : Measurable (N61_1.pathOf ∘ Ψ w) := N61_1.measurable_pathOf.comp (measurable_Ψ w)
  have hlife := PathMeasurable.measurable_life
  have hWa := N2_1.adapted_const (X := fun s (a : Stage) => a.W s) hlife fun s => stW s
  have hLa : ∀ i : Fin w.left.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.left w i s) :=
    fun i => N2_1.adapted_const hlife fun s => stV .left i.val s
  have hRa : ∀ j : Fin w.right.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.right w j s) :=
    fun j => N2_1.adapted_const hlife fun s => stV .right j.val s
  have hBm : MeasurableSet B := measurableSet_of_past (X := id) hWa hLa hRa hB
  have hE₁ : MeasurableSet {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life} :=
    hBm.inter (measurableSet_lt measurable_const hlife)
  have hSh : Measurable (stSh w t) :=
    measurable_killedHistory (isMeasurableKilledDriving_shift hWa hLa hRa t)
  have hSt : Measurable (stSt w t) :=
    (measurable_pi_iff.2 fun (i : Fin w.left.length) => (stV .left i.val t).sub (stW t)).prodMk
      (measurable_pi_iff.2 fun (j : Fin w.right.length) => (stV .right j.val t).sub (stW t))
  have hg : Measurable fun a => histLaw K w.ρL w.ρR (stSt w t a) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) :=
    (measurable_histLaw_apply hK (hf hA)).comp hSt
  -- replace the lifted future by the restarted path
  have hL : stageLaw K w {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ a.liftedFuture t ∈ A} =
      stageLaw K w ({a | a ∈ B ∧ (t : ℝ≥0∞) < a.life} ∩ stSh w t ⁻¹' ((N61_1.pathOf ∘ Ψ w) ⁻¹' A)) := by
    refine measure_congr ?_
    filter_upwards [hlift] with a ha
    show (a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ a.liftedFuture t ∈ A) =
      ((a ∈ B ∧ (t : ℝ≥0∞) < a.life) ∧ N61_1.pathOf (Ψ w (stSh w t a)) ∈ A)
    by_cases h2 : (t : ℝ≥0∞) < a.life
    · rw [ha h2]
      exact propext and_assoc.symm
    · simp [h2]
  -- an experiment
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, -⟩, -, hlaw⟩ := hS
  haveI := hEv.1
  have hA₀ : MeasurableSet[F t] (X ⁻¹' {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life}) := by
    have h1 : MeasurableSet[F t] (X ⁻¹' B) :=
      measurableSet_of_past hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 hB
    have h2 : MeasurableSet[F t] {ω | (t : ℝ≥0∞) < (X ω).life} := by
      simpa using hEv.2.2.1 t univ MeasurableSet.univ
    exact h1.inter h2
  have hgood : ∀ᵐ a ∂(e.law.map X), a ∈ {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life} →
      stSt w t a ∈ GoodStart := by
    have e1 : {a : Stage | a ∈ {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life} →
        stSt w t a ∈ GoodStart} =
        {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life}ᶜ ∪ stSt w t ⁻¹' GoodStart := by
      ext a
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    have hm : MeasurableSet {a : Stage | a ∈ {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life} →
        stSt w t a ∈ GoodStart} := by
      rw [e1]
      exact hE₁.compl.union (hSt measurableSet_goodStart)
    rw [ae_map_iff hXm.aemeasurable hm]
    filter_upwards [ae_startAt_good hEv.2 ht] with ω h hω
    exact h hω.2
  rw [hL, ← hlaw, Measure.map_apply hXm (hE₁.inter (hSh (hf hA)))]
  calc e.law (X ⁻¹' ({a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life} ∩
        stSh w t ⁻¹' ((N61_1.pathOf ∘ Ψ w) ⁻¹' A)))
      = ∫⁻ ω in X ⁻¹' {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life},
          histLaw K w.ρL w.ρR (stSt w t (X ω)) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) ∂e.law :=
        hist_markov hK hEv.2 ht hA₀ (fun ω h => h.2) (hf hA)
    _ = ∫⁻ a in {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life},
          histLaw K w.ρL w.ρR (stSt w t a) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) ∂(e.law.map X) :=
        (setLIntegral_map hE₁ hg hXm).symm
    _ = ∫⁻ a in {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life}, chordal K (a.reword w t) A
          ∂(e.law.map X) := by
        refine setLIntegral_congr_fun_ae hE₁ ?_
        filter_upwards [hgood] with a ha haE
        show _ = chordal K (wd w (stSt w t a)) A
        rw [chordal_wd hK (ha haE), Measure.map_apply hf hA]

end IGBlueprint.Lib.StageMarkov
