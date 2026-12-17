import IGBlueprint.Lib.StrongMarkov
import IGBlueprint.Lib.StageMarkovM2

/-!
# The strong Markov property of a stage law

The stage Markov property `StageMarkov.stage_markov_restart` at a stopping time.

* `ContStage`: the measurable set of stages whose driver and marks are continuous; the stages of a
  run lie in it almost surely (they are frozen). On it the driver read through `cW`, `cV` is the
  driver itself, and `cW`, `cV` are jointly measurable in time and stage.
* `cSh w T`, `cSt w T`: the killed history restarted at the random time `T` and the positions at
  `T`, read through `cW`, `cV` (measurable). `rpathAt w T a`: the path of the restarted history,
  i.e. the chord driven by `W(T+·) − W(T)` in the chart of the cut at `T`.
* **`stage_strong_markov`**: for a finite stopping time `T` of the killed driving filtration
  (`{T ≤ t}` past-measurable at `t`) and an event `B` of `𝓕_T` inside `{0 < T < life}`, the
  restarted path at `T` is distributed, given `B`, as the chord of the restarted word
  `a.reword w (T a)`.
* `stage_strong_markov_lifted`: the same for `a.liftedFuture (T a)`, given (M2) on the event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint InteractingSLE.LawUnique IGBlueprint.Lib.N2_1 IGBlueprint.Lib.StageMarkov

/-! ### Continuous stages -/

/-- Stages whose driver and marks are continuous. -/
def ContStage : Set Stage := {a | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)}

theorem measurableSet_contStage : MeasurableSet ContStage := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hD : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have hb : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    measurable_snd.snd.snd.comp (hD.comp (measurable_fst.comp hS))
  have e : ContStage =
      (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) ⁻¹' {true} := by
    ext a
    simp [ContStage]
  rw [e]
  exact hb (measurableSet_singleton true)

/-- The driver, read as `0` off the continuous stages. -/
def cW (a : Stage) (t : ℝ≥0) : ℝ := if a ∈ ContStage then a.W t else 0

/-- The marks, read as `0` off the continuous stages. -/
def cV (s : Side) (i : ℕ) (a : Stage) (t : ℝ≥0) : ℝ := if a ∈ ContStage then a.V s i t else 0

theorem continuous_cW (a : Stage) : Continuous (cW a) := by
  by_cases h : a ∈ ContStage
  · have e : cW a = a.W := funext fun t => if_pos h
    rw [e]
    exact h.1
  · have e : cW a = fun _ => 0 := funext fun t => if_neg h
    rw [e]
    exact continuous_const

theorem continuous_cV (s : Side) (i : ℕ) (a : Stage) : Continuous (cV s i a) := by
  by_cases h : a ∈ ContStage
  · have e : cV s i a = a.V s i := funext fun t => if_pos h
    rw [e]
    exact h.2 s i
  · have e : cV s i a = fun _ => 0 := funext fun t => if_neg h
    rw [e]
    exact continuous_const

theorem measurable_cW_uncurry : Measurable (Function.uncurry fun (t : ℝ≥0) (a : Stage) => cW a t) :=
  measurable_uncurry_of_continuous_of_measurable (fun a => continuous_cW a)
    fun t => Measurable.ite measurableSet_contStage (stW t) measurable_const

theorem measurable_cV_uncurry (s : Side) (i : ℕ) :
    Measurable (Function.uncurry fun (t : ℝ≥0) (a : Stage) => cV s i a t) :=
  measurable_uncurry_of_continuous_of_measurable (fun a => continuous_cV s i a)
    fun t => Measurable.ite measurableSet_contStage (stV s i t) measurable_const

/-! ### The restart at a random time -/

/-- The killed history restarted at `T`, read through `cW`, `cV`. -/
def cSh (w : Word) (T : Stage → ℝ≥0) : Stage → HistorySpace w.left.length w.right.length :=
  shiftHistAt (fun s a => cW a s) (fun i s a => cV .left i.val a s)
    (fun j s a => cV .right j.val a s) (fun a : Stage => a.life) T

/-- The positions at `T` relative to the tip, read through `cW`, `cV`. -/
def cSt (w : Word) (T : Stage → ℝ≥0) : Stage → St w.left.length w.right.length :=
  startAtT (fun s a => cW a s) (fun i s a => cV .left i.val a s)
    (fun j s a => cV .right j.val a s) T

/-- **The restarted path at `T`.** -/
def rpathAt (w : Word) (T : Stage → ℝ≥0) (a : Stage) : Curve := N61_1.pathOf (Ψ w (cSh w T a))

theorem measurable_cSh (w : Word) {T : Stage → ℝ≥0} (hT : Measurable T) :
    Measurable (cSh w T) :=
  measurable_shiftHistAt measurable_cW_uncurry (fun i => measurable_cV_uncurry .left i.val)
    (fun j => measurable_cV_uncurry .right j.val) PathMeasurable.measurable_life hT

theorem measurable_cSt (w : Word) {T : Stage → ℝ≥0} (hT : Measurable T) :
    Measurable (cSt w T) :=
  measurable_startAtT measurable_cW_uncurry (fun i => measurable_cV_uncurry .left i.val)
    (fun j => measurable_cV_uncurry .right j.val) hT

theorem measurable_rpathAt (w : Word) {T : Stage → ℝ≥0} (hT : Measurable T) :
    Measurable (rpathAt w T) :=
  (N61_1.measurable_pathOf.comp (measurable_Ψ w)).comp (measurable_cSh w hT)

theorem cSh_eq (w : Word) (T : Stage → ℝ≥0) {a : Stage} (h : a ∈ ContStage) :
    cSh w T a = shiftHistAt (fun s (b : Stage) => b.W s) (fun i s (b : Stage) => b.toDrive.left w i s)
      (fun j s (b : Stage) => b.toDrive.right w j s) (fun b : Stage => b.life) T a := by
  simp only [cSh, shiftHistAt, killedHistory, cW, cV, if_pos h]
  rfl

theorem cSt_eq (w : Word) (T : Stage → ℝ≥0) {a : Stage} (h : a ∈ ContStage) :
    cSt w T a = stSt w (T a) a := by
  simp only [cSt, startAtT, startAt, cW, cV, if_pos h]
  rfl

theorem rpathAt_eq_rpath (w : Word) (t : ℝ≥0) {a : Stage} (h : a ∈ ContStage) :
    rpathAt w (fun _ => t) a = rpath w t a := by
  unfold rpathAt rpath
  rw [cSh_eq w _ h]
  rfl

/-- **The strong Markov property of a stage law.** -/
theorem stage_strong_markov {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    {T : Stage → ℝ≥0} (hTm : Measurable T) (hT : ∀ t : ℝ≥0, PastMeasurable w t {a | T a ≤ t})
    {B : Set Stage} (hBm : MeasurableSet B)
    (hB : ∀ t : ℝ≥0, PastMeasurable w t (B ∩ {a | T a ≤ t}))
    (hBT : ∀ a ∈ B, 0 < T a ∧ (T a : ℝ≥0∞) < a.life) {A : Set Curve} (hA : MeasurableSet A) :
    stageLaw K w {a | a ∈ B ∧ rpathAt w T a ∈ A} =
      ∫⁻ a in B, chordal K (a.reword w (T a)) A ∂stageLaw K w := by
  have hf : Measurable (N61_1.pathOf ∘ Ψ w) := N61_1.measurable_pathOf.comp (measurable_Ψ w)
  have hcSh := measurable_cSh w hTm
  have hcSt := measurable_cSt w hTm
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, hfrz⟩, -, hlaw⟩ := hS
  haveI := hEv.1
  have hcont : ∀ᵐ ω ∂e.law, X ω ∈ ContStage := by
    filter_upwards [hfrz] with ω h
    exact ⟨h.1.1, h.1.2.1⟩
  -- the stopping time and the event on the experiment
  have hT' : IsStoppingTime F (fun ω => ((T (X ω) : ℝ≥0) : WithTop ℝ≥0)) := by
    intro i
    have e1 : {ω | ((T (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ i} = X ⁻¹' {a | T a ≤ i} := by
      ext ω
      simp only [mem_setOf_eq, mem_preimage]
      constructor <;> intro h <;> exact_mod_cast h
    rw [e1]
    exact measurableSet_of_past hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 (hT i)
  have hA' : MeasurableSet[hT'.measurableSpace] (X ⁻¹' B) := by
    have hpi : ∀ i : ℝ≥0, MeasurableSet[F i] (X ⁻¹' (B ∩ {a | T a ≤ i})) := fun i =>
      measurableSet_of_past hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 (hB i)
    have hsup : MeasurableSet[⨆ i, F i] (X ⁻¹' B) := by
      have e2 : X ⁻¹' B = ⋃ n : ℕ, X ⁻¹' (B ∩ {a | T a ≤ (n : ℝ≥0)}) := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
        constructor
        · intro h
          obtain ⟨n, hn⟩ := exists_nat_ge (T (X ω))
          exact ⟨n, h, hn⟩
        · rintro ⟨n, h, -⟩
          exact h
      rw [e2]
      exact MeasurableSet.iUnion fun n =>
        (le_iSup (fun i => (F i : MeasurableSpace e.space)) (n : ℝ≥0)) _ (hpi n)
    refine (hT'.measurableSet (X ⁻¹' B)).2 ⟨hsup, fun i => ?_⟩
    have e1 : X ⁻¹' B ∩ {ω | ((T (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ i} =
        X ⁻¹' (B ∩ {a | T a ≤ i}) := by
      ext ω
      simp only [mem_setOf_eq, mem_preimage, mem_inter_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by exact_mod_cast h2⟩
    rw [e1]
    exact hpi i
  have hsh : AEMeasurable (shiftHistAt (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t)
      (fun ω => (X ω).life) (fun ω => T (X ω))) (e.law.restrict (X ⁻¹' B)) := by
    refine (hcSh.comp hXm).aemeasurable.congr (ae_restrict_of_ae ?_)
    filter_upwards [hcont] with ω h
    exact cSh_eq w T h
  have hst : AEMeasurable (startAtT (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t)
      (fun ω => T (X ω))) (e.law.restrict (X ⁻¹' B)) := by
    refine (hcSt.comp hXm).aemeasurable.congr (ae_restrict_of_ae ?_)
    filter_upwards [hcont] with ω h
    exact cSt_eq w T h
  have hmk := hist_strong_markov hK hEv.2 hT' hA' (fun ω h => ⟨(hBT _ h).2, (hBT _ h).1⟩)
    hsh hst (hf hA)
  -- good starts on the stage space
  have hGm : MeasurableSet {a : Stage | a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart)} := by
    have e1 : {a : Stage | a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart)} =
        ContStage ∩ (Bᶜ ∪ cSt w T ⁻¹' GoodStart) := by
      ext a
      simp only [mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [e1]
    exact measurableSet_contStage.inter (hBm.compl.union (hcSt measurableSet_goodStart))
  have hgood : ∀ᵐ a ∂stageLaw K w, a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart) := by
    rw [← hlaw, ae_map_iff hXm.aemeasurable hGm]
    filter_upwards [hcont, ae_startAtT_good hEv.2 (fun ω => T (X ω))] with ω h1 h2
    refine ⟨h1, fun hb => ?_⟩
    rw [cSt_eq w T h1]
    exact h2 (hBT _ hb).1 (hBT _ hb).2
  have hEm : MeasurableSet {a | a ∈ B ∧ rpathAt w T a ∈ A} :=
    hBm.inter (measurable_rpathAt w hTm hA)
  have hg : Measurable fun a => histLaw K w.ρL w.ρR (cSt w T a) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) :=
    (measurable_histLaw_apply hK (hf hA)).comp hcSt
  rw [← hlaw, Measure.map_apply hXm hEm]
  calc e.law (X ⁻¹' {a | a ∈ B ∧ rpathAt w T a ∈ A})
      = e.law (X ⁻¹' B ∩ shiftHistAt (fun t ω => (X ω).W t)
          (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t)
          (fun ω => (X ω).life) (fun ω => T (X ω)) ⁻¹' ((N61_1.pathOf ∘ Ψ w) ⁻¹' A)) := by
        refine measure_congr ?_
        filter_upwards [hcont] with ω h
        show (X ω ∈ B ∧ N61_1.pathOf (Ψ w (cSh w T (X ω))) ∈ A) = (X ω ∈ B ∧ _)
        rw [cSh_eq w T h]
        rfl
    _ = ∫⁻ ω in X ⁻¹' B, histLaw K w.ρL w.ρR (startAtT (fun t ω => (X ω).W t)
          (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t)
          (fun ω => T (X ω)) ω) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) ∂e.law := hmk
    _ = ∫⁻ ω in X ⁻¹' B, histLaw K w.ρL w.ρR (cSt w T (X ω)) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A)
          ∂e.law := by
        refine setLIntegral_congr_fun_ae (hXm hBm) ?_
        filter_upwards [hcont] with ω h _
        rw [cSt_eq w T h]
        rfl
    _ = ∫⁻ a in B, histLaw K w.ρL w.ρR (cSt w T a) ((N61_1.pathOf ∘ Ψ w) ⁻¹' A)
          ∂(e.law.map X) := (setLIntegral_map hBm hg hXm).symm
    _ = ∫⁻ a in B, chordal K (a.reword w (T a)) A ∂(e.law.map X) := by
        refine setLIntegral_congr_fun_ae hBm ?_
        rw [hlaw]
        filter_upwards [hgood] with a ha haB
        have hgs := ha.2 haB
        rw [cSt_eq w T ha.1] at hgs ⊢
        show _ = chordal K (wd w (stSt w (T a) a)) A
        rw [chordal_wd hK hgs, Measure.map_apply hf hA]

/-- **The strong Markov property for the lifted future**, given the identification (M2) of the
lifted future at `T` with the restarted path on the event. -/
theorem stage_strong_markov_lifted {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    {T : Stage → ℝ≥0} (hTm : Measurable T) (hT : ∀ t : ℝ≥0, PastMeasurable w t {a | T a ≤ t})
    {B : Set Stage} (hBm : MeasurableSet B)
    (hB : ∀ t : ℝ≥0, PastMeasurable w t (B ∩ {a | T a ≤ t}))
    (hBT : ∀ a ∈ B, 0 < T a ∧ (T a : ℝ≥0∞) < a.life)
    (hM2 : ∀ᵐ a ∂stageLaw K w, a ∈ B → a.liftedFuture (T a) = rpathAt w T a)
    {A : Set Curve} (hA : MeasurableSet A) :
    stageLaw K w {a | a ∈ B ∧ a.liftedFuture (T a) ∈ A} =
      ∫⁻ a in B, chordal K (a.reword w (T a)) A ∂stageLaw K w := by
  rw [← stage_strong_markov hK hw hTm hT hBm hB hBT hA]
  refine measure_congr ?_
  filter_upwards [hM2] with a ha
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ha h1) ▸ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ha h1).symm ▸ h2⟩

end IGBlueprint.Lib.StrongMarkov
