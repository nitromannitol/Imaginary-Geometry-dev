import IGBlueprint.Lib.StageMarkovR
import InteractingSLE.Spec.Zhan.ConstDriftTraceRs
import InteractingSLE.Spec.Dimension.TraceBridge

/-!
# The stage Markov property in the restart chart

* `rpath w t a`: the path of the restarted killed history of the stage `a` at time `t`, i.e. the
  chord driven by `W(t+·) − W(t)` in the chart of the cut at `t`.
* `stage_markov_restart`: the stage Markov property with no hypothesis left, stated for the
  restarted path. Given a past event `B`, the restarted path is distributed as the chord of the
  restarted word `reword a w t`.
* `stage_markov_of_restart`: any curve-valued map that agrees a.s. with the restarted path
  (for example the lifted future, once (M2) is known) has the same Markov property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StageMarkov

open IGBlueprint InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

/-- The path of the restarted killed history. -/
def rpath (w : Word) (t : ℝ≥0) (a : Stage) : Curve := N61_1.pathOf (Ψ w (stSh w t a))

/-- **The stage Markov property in the restart chart.** -/
theorem stage_markov_restart {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0}
    (ht : 0 < t) {B : Set Stage} (hB : PastMeasurable w t B) {A : Set Curve}
    (hA : MeasurableSet A) :
    stageLaw K w {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ rpath w t a ∈ A} =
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
  have hL : {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ rpath w t a ∈ A} =
      {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life} ∩ stSh w t ⁻¹' ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) := by
    ext a
    exact and_assoc.symm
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

/-- **Transfer**: a future that agrees a.s. with the restarted path before the lifetime has the
same Markov property. -/
theorem stage_markov_of_restart {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0}
    (ht : 0 < t) {B : Set Stage} (hB : PastMeasurable w t B) {A : Set Curve}
    (hA : MeasurableSet A) {G : Stage → Curve}
    (hG : ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → G a = rpath w t a) :
    stageLaw K w {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ G a ∈ A} =
      ∫⁻ a in {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life}, chordal K (a.reword w t) A ∂stageLaw K w := by
  rw [← stage_markov_restart hK hw ht hB hA]
  refine measure_congr ?_
  filter_upwards [hG] with a ha
  show (a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ G a ∈ A) = (a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ rpath w t a ∈ A)
  by_cases h2 : (t : ℝ≥0∞) < a.life
  · rw [ha h2]
  · simp [h2]

/-! ### The history form -/

/-- The killed history of a stage, with the marks indexed by `w`. -/
abbrev stKh (w : Word) : Stage → HistorySpace w.left.length w.right.length :=
  killedHistory (fun s (b : Stage) => b.W s) (fun i s (b : Stage) => b.toDrive.left w i s)
    (fun j s (b : Stage) => b.toDrive.right w j s) (fun b : Stage => b.life)

theorem measurable_stKh (w : Word) : Measurable (stKh w) := by
  refine measurable_killedHistory ?_
  intro r K hK
  have hg : Measurable fun b : Stage =>
      (b.W r, fun (i : Fin w.left.length) => b.toDrive.left w i r,
        fun (j : Fin w.right.length) => b.toDrive.right w j r) :=
    (stW r).prodMk ((measurable_pi_iff.2 fun (i : Fin w.left.length) => stV .left i.val r).prodMk
      (measurable_pi_iff.2 fun (j : Fin w.right.length) => stV .right j.val r))
  exact (measurableSet_lt measurable_const PathMeasurable.measurable_life).inter (hg hK)

/-- The history kernel is the law of the killed history under the stage law of the word at the
positions `s`. -/
theorem histLaw_eq_stage {K : ℝ} (hK : 0 < K) {w : Word} {s : St w.left.length w.right.length}
    (hs : s ∈ GoodStart) {S : Set (HistorySpace w.left.length w.right.length)}
    (hS : MeasurableSet S) :
    histLaw K w.ρL w.ρR s S = stageLaw K (wd w s) (stKh w ⁻¹' S) := by
  have hw' := ordered_wd hs
  have hSt : IsStageLaw K (wd w s) (stageLaw K (wd w s)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw')
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hEv⟩, -⟩, -, hlaw⟩ := hSt
  haveI := hEv.1
  have hE' : InteractingSLE.IsIntegratedSLEEvolution K s.1 s.2 w.ρL w.ρR e.law F
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) :=
    evol_reindex (length_left_wd (s := s)).symm (length_right_wd (s := s)).symm
      (fun i => by rw [xL_wd]; rfl) (fun j => by rw [xR_wd]; rfl)
      (fun i => by rw [ρL_wd]; rfl) (fun j => by rw [ρR_wd]; rfl)
      (fun i => by rfl) (fun j => by rfl) hEv.2
  have hm := measurable_killedHistory
    (InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE')
  rw [← histLaw_eq_map hK hs hE', ← hlaw, Measure.map_apply hXm ((measurable_stKh w) hS),
    Measure.map_apply hm hS]
  try rfl

/-- **The stage Markov property for history events**: given a past event, the killed history of
the restarted drive is distributed as the killed history under the stage law of the restarted
word. -/
theorem stage_markov_hist {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0}
    (ht : 0 < t) {B : Set Stage} (hB : PastMeasurable w t B)
    {S : Set (HistorySpace w.left.length w.right.length)} (hS : MeasurableSet S) :
    stageLaw K w {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ stSh w t a ∈ S} =
      ∫⁻ a in {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life},
        stageLaw K (a.reword w t) (stKh w ⁻¹' S) ∂stageLaw K w := by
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
  have hg : Measurable fun a => histLaw K w.ρL w.ρR (stSt w t a) S :=
    (measurable_histLaw_apply hK hS).comp hSt
  have hL : {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ stSh w t a ∈ S} =
      {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life} ∩ stSh w t ⁻¹' S := by
    ext a
    exact and_assoc.symm
  have hS' : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, -⟩, -, hlaw⟩ := hS'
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
  rw [hL, ← hlaw, Measure.map_apply hXm (hE₁.inter (hSh hS))]
  calc e.law (X ⁻¹' ({a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life} ∩ stSh w t ⁻¹' S))
      = ∫⁻ ω in X ⁻¹' {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life},
          histLaw K w.ρL w.ρR (stSt w t (X ω)) S ∂e.law :=
        hist_markov hK hEv.2 ht hA₀ (fun ω h => h.2) hS
    _ = ∫⁻ a in {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life},
          histLaw K w.ρL w.ρR (stSt w t a) S ∂(e.law.map X) :=
        (setLIntegral_map hE₁ hg hXm).symm
    _ = ∫⁻ a in {a : Stage | a ∈ B ∧ (t : ℝ≥0∞) < a.life},
          stageLaw K (a.reword w t) (stKh w ⁻¹' S) ∂(e.law.map X) := by
        refine setLIntegral_congr_fun_ae hE₁ ?_
        filter_upwards [hgood] with a ha haE
        show _ = stageLaw K (wd w (stSt w t a)) _
        exact histLaw_eq_stage hK (ha haE) hS

/-! ### The restart chart, pointwise -/

/-- **The restart chart before the lifetime** ([Yua22] Corollary 1.3): the tips of the chain of
the shifted driver `w(a + ·) − w(a)`, mapped back by the extended inverse map at `a`, are the
original trace. -/
theorem extendFrom_shiftTip {w : ℝ≥0 → ℝ} {T : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace w T η) (hw : ContinuousOn w {s | (s : ℝ≥0∞) < T})
    (hw0 : w 0 = 0) {a u : ℝ≥0} (hau : ((a + u : ℝ≥0) : ℝ≥0∞) < T) :
    extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (fun s : ℝ => w s.toNNReal) a)
      (InteractingSLE.Zhan.shiftTip w a u) = η (a + u) := by
  obtain ⟨t₂, hut₂, ht₂T⟩ := InteractingSLE.exists_real_btwn_of_lt hau
  have hau' : (a : ℝ) + u < t₂ := by simpa using hut₂
  have ht₂ : 0 ≤ t₂ := by linarith [a.coe_nonneg, u.coe_nonneg]
  have hL := hη.isLoewnerTraceLT ht₂T
  have hWc := InteractingSLE.continuous_frozenDrive_of_lt hw ht₂T
  have hW0 : InteractingSLE.frozenDrive w t₂ 0 = 0 := by
    rw [InteractingSLE.frozenDrive_zero ht₂, hw0]
  obtain ⟨-, hrel⟩ := hL.isLoewnerTraceLT_shift hWc hW0 a.coe_nonneg
  have h := hrel u u.coe_nonneg (by linarith)
  have hagree : ∀ r ∈ Icc (0 : ℝ) (t₂ - a),
      QuantumZipper.RS.shiftDrive (InteractingSLE.frozenDrive w t₂) a r =
        (fun s : ℝ => InteractingSLE.Sec7.shiftNN w a s.toNNReal) r :=
    fun r hr => InteractingSLE.Zhan.shiftDrive_frozenDrive_eq hr
  have htip : InteractingSLE.Zhan.shiftTip w a u =
      InteractingSLE.loewnerTip (QuantumZipper.RS.shiftDrive (InteractingSLE.frozenDrive w t₂) a) u := by
    simp only [InteractingSLE.Zhan.shiftTip, InteractingSLE.loewnerTip]
    rw [InteractingSLE.fwdMapInv_eq_of_eqOn u.coe_nonneg (by linarith) hagree]
  have hfwd : QuantumZipper.fwdMapInv (InteractingSLE.frozenDrive w t₂) a =
      QuantumZipper.fwdMapInv (fun s : ℝ => w s.toNNReal) a :=
    InteractingSLE.fwdMapInv_eq_of_eqOn (t₂ := t₂) a.coe_nonneg (by linarith [u.coe_nonneg])
      fun r hr => by simp only [InteractingSLE.frozenDrive, min_eq_left hr.2]
  rw [htip, ← hfwd, h]
  show η ((a : ℝ) + u).toNNReal = η (a + u)
  rw [← NNReal.coe_add, Real.toNNReal_coe]

/-- **The restart chart of a generated stage**: `η(t + u) = F̄_t(γ_t(u))` before the lifetime,
with `F̄_t` the extension of `a.unzip t` and `γ_t` the tips of the shifted driver. -/
theorem stage_extendFrom_shiftTip {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t u : ℝ≥0} (h : ((t + u : ℝ≥0) : ℝ≥0∞) < a.life) :
    extendFrom QuantumZipper.H (a.unzip t) (InteractingSLE.Zhan.shiftTip a.W t u) = a.η (t + u) :=
  extendFrom_shiftTip hg.1 hW.continuousOn hW0 h

/-- The restart chart holds almost surely along every run. -/
theorem ae_extendFrom_shiftTip {K : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs K w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t u : ℝ≥0, ((t + u : ℝ≥0) : ℝ≥0∞) < (X ω).life →
      extendFrom QuantumZipper.H ((X ω).unzip t) (InteractingSLE.Zhan.shiftTip (X ω).W t u) =
        (X ω).η (t + u) := by
  obtain ⟨-, ⟨F, B, hEv⟩, hfg⟩ := hR
  filter_upwards [hfg, hEv.2.2.2.2.2] with ω h hp t u htu
  exact stage_extendFrom_shiftTip h.2 h.1.1 hp.1 htu

end IGBlueprint.Lib.StageMarkov
