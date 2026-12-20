import IGBlueprint.Lib.StageMarkovM2

/-!
# Node 61.1, step (R): the stage Markov property for joint past–future events

The restarted test of (R) is applied to events that depend both on the past at the cut (the null
set transported to the restart chart, the boxes of the restarted word) and on the restarted path.

* `pσ w t`: the past σ-algebra at `t` on stages (Leo's `killedDrivingSigma`), `PSt w t` the stages
  carrying it, and `toP w t : Stage → PSt w t` the identity.
* `kP hK w t`: the history kernel of the restarted word, as a finite kernel on `PSt w t`.
* `markov_prod`: the joint law of the past and the restarted path `rpath w t` on `{t < life}` is
  the composition product of the past law with `kP`.
* `markov_joint`: for every event `E` measurable for the past and the curve,
  `P(t < life, (a, rpath a) ∈ E) = ∫_{t < life} chordal K (reword a w t) (E_a) dP(a)`.
* `markov_null`, `ae_markov_null`: if every section of `E` is null for the chordal law of the
  restarted word, then a.s. on `{t < life}` the pair `(a, rpath a)` avoids `E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

/-- The past σ-algebra at `t` on stages. -/
abbrev pσ (w : Word) (t : ℝ≥0) : MeasurableSpace Stage :=
  InteractingSLE.killedDrivingSigma (fun s (a : Stage) => a.W s)
    (fun i s (a : Stage) => a.toDrive.left w i s) (fun j s (a : Stage) => a.toDrive.right w j s)
    (fun a : Stage => a.life) t

theorem past_le (w : Word) (t : ℝ≥0) : pσ w t ≤ (inferInstance : MeasurableSpace Stage) := by
  intro B hB
  have hlife := PathMeasurable.measurable_life
  have hWa := N2_1.adapted_const (X := fun s (a : Stage) => a.W s) hlife fun s => stW s
  have hLa : ∀ i : Fin w.left.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.left w i s) :=
    fun i => N2_1.adapted_const hlife fun s => stV .left i.val s
  have hRa : ∀ j : Fin w.right.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.right w j s) :=
    fun j => N2_1.adapted_const hlife fun s => stV .right j.val s
  have hB' : PastMeasurable w t B := hB
  have hBm : MeasurableSet B := measurableSet_of_past (X := id) hWa hLa hRa hB'
  exact hBm

/-- The driving values at `t`, killed at the lifetime. -/
def kv (w : Word) (t : ℝ≥0) (a : Stage) :
    ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) :=
  if (t : ℝ≥0∞) < a.life then
    (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t) else 0

theorem gen_mem (w : Word) (t : ℝ≥0)
    {A : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ))} (hA : MeasurableSet A) :
    MeasurableSet[pσ w t] {a : Stage | (t : ℝ≥0∞) < a.life ∧
      (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t) ∈ A} :=
  MeasurableSpace.measurableSet_generateFrom ⟨t, le_rfl, A, hA, rfl⟩

theorem past_life (w : Word) (t : ℝ≥0) :
    MeasurableSet[pσ w t] {a : Stage | (t : ℝ≥0∞) < a.life} := by
  have h := gen_mem w t MeasurableSet.univ
  simpa only [mem_univ, and_true] using h

theorem measurable_kv (w : Word) (t : ℝ≥0) : Measurable[pσ w t] (kv w t) := by
  intro A hA
  have h1 := gen_mem w t hA
  have h2 := past_life w t
  by_cases h0 : (0 : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)) ∈ A
  · convert h1.union h2.compl using 1
    ext a
    by_cases ha : (t : ℝ≥0∞) < a.life <;> simp [kv, ha, h0]
  · convert h1 using 1
    ext a
    by_cases ha : (t : ℝ≥0∞) < a.life <;> simp [kv, ha, h0]

/-- Positions relative to the tip. -/
def pos {nL nR : ℕ} (p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)) : St nL nR :=
  (fun i => p.2.1 i - p.1, fun j => p.2.2 j - p.1)

theorem measurable_pos {nL nR : ℕ} : Measurable (pos (nL := nL) (nR := nR)) :=
  (measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_snd.fst).sub
    measurable_fst).prodMk
    (measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp measurable_snd.snd).sub
      measurable_fst)

theorem pos_kv (w : Word) (t : ℝ≥0) {a : Stage} (h : (t : ℝ≥0∞) < a.life) :
    pos (kv w t a) = stSt w t a := by
  simp only [kv, if_pos h]
  rfl

/-- The chordal law of the word at positions `s`, read off the history kernel. -/
def κ0 (K : ℝ) (w : Word) (s : St w.left.length w.right.length) : Measure Curve :=
  (histLaw K w.ρL w.ρR s).map (pathOf ∘ Ψ w)

theorem measurable_pΨ (w : Word) : Measurable (pathOf ∘ Ψ w) :=
  measurable_pathOf.comp (measurable_Ψ w)

theorem measurable_κ0 {K : ℝ} (hK : 0 < K) (w : Word) : Measurable (κ0 K w) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun s => κ0 K w s A) = fun s => histLaw K w.ρL w.ρR s ((pathOf ∘ Ψ w) ⁻¹' A) := by
    funext s
    exact Measure.map_apply (measurable_pΨ w) hA
  rw [e]
  exact measurable_histLaw_apply hK (measurable_pΨ w hA)

theorem κ0_univ_le (K : ℝ) (w : Word) (s : St w.left.length w.right.length) :
    κ0 K w s univ ≤ 1 := by
  rw [κ0, Measure.map_apply (measurable_pΨ w) MeasurableSet.univ, preimage_univ]
  exact histLaw_univ_le s

/-- On ordered separated positions, `κ0` is the chordal law of the restarted word. -/
theorem κ0_eq {K : ℝ} (hK : 0 < K) {w : Word} {t : ℝ≥0} {a : Stage}
    (hs : stSt w t a ∈ GoodStart) : κ0 K w (stSt w t a) = chordal K (a.reword w t) := by
  show _ = chordal K (wd w (stSt w t a))
  rw [chordal_wd hK hs]
  rfl

/-- Stages carrying the past σ-algebra at `t`. -/
def PSt (_w : Word) (_t : ℝ≥0) := Stage

instance instPSt (w : Word) (t : ℝ≥0) : MeasurableSpace (PSt w t) := pσ w t

/-- The identity, from stages to stages with the past σ-algebra. -/
def toP (w : Word) (t : ℝ≥0) : Stage → PSt w t := id

theorem measurable_toP (w : Word) (t : ℝ≥0) : Measurable (toP w t) :=
  fun B hB => past_le w t B hB

/-- The history kernel of the restarted word, on the past. -/
def kP {K : ℝ} (hK : 0 < K) (w : Word) (t : ℝ≥0) : Kernel (PSt w t) Curve where
  toFun a := κ0 K w (pos (kv w t a))
  measurable' := (measurable_κ0 hK w).comp (measurable_pos.comp (measurable_kv w t))

theorem kP_apply {K : ℝ} (hK : 0 < K) (w : Word) (t : ℝ≥0) (a : Stage) :
    kP hK w t (toP w t a) = κ0 K w (pos (kv w t a)) := rfl

theorem isFiniteKernel_kP {K : ℝ} (hK : 0 < K) (w : Word) (t : ℝ≥0) :
    IsFiniteKernel (kP hK w t) :=
  ⟨⟨1, ENNReal.one_lt_top, fun _ => κ0_univ_le _ _ _⟩⟩

theorem measurable_rpath (w : Word) (t : ℝ≥0) : Measurable (rpath w t) := by
  have hlife := PathMeasurable.measurable_life
  have hWa := N2_1.adapted_const (X := fun s (a : Stage) => a.W s) hlife fun s => stW s
  have hLa : ∀ i : Fin w.left.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.left w i s) :=
    fun i => N2_1.adapted_const hlife fun s => stV .left i.val s
  have hRa : ∀ j : Fin w.right.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.right w j s) :=
    fun j => N2_1.adapted_const hlife fun s => stV .right j.val s
  have hSh : Measurable (stSh w t) :=
    measurable_killedHistory (isMeasurableKilledDriving_shift hWa hLa hRa t)
  exact (measurable_pΨ w).comp hSh

/-- Positions at a positive time before the lifetime are ordered and separated. -/
theorem ae_good {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → stSt w t a ∈ GoodStart := by
  have hlife := PathMeasurable.measurable_life
  have hSt : Measurable (stSt w t) :=
    (measurable_pi_iff.2 fun (i : Fin w.left.length) => (stV .left i.val t).sub (stW t)).prodMk
      (measurable_pi_iff.2 fun (j : Fin w.right.length) => (stV .right j.val t).sub (stW t))
  have hS' : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, -⟩, -, hlaw⟩ := hS'
  haveI := hEv.1
  have hm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life → stSt w t a ∈ GoodStart} := by
    have e1 : {a : Stage | (t : ℝ≥0∞) < a.life → stSt w t a ∈ GoodStart} =
        {a : Stage | (t : ℝ≥0∞) < a.life}ᶜ ∪ stSt w t ⁻¹' GoodStart := by
      ext a
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [e1]
    exact (measurableSet_lt measurable_const hlife).compl.union (hSt measurableSet_goodStart)
  rw [← hlaw, ae_map_iff hXm.aemeasurable hm]
  filter_upwards [ae_startAt_good hEv.2 ht] with ω h hω
  exact h hω

/-- **The joint law of the past and the restarted path** is the composition product of the past
law with the history kernel of the restarted word. -/
theorem markov_prod {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t) :
    ((stageLaw K w).restrict {a | (t : ℝ≥0∞) < a.life}).map
        (fun a => (toP w t a, rpath w t a)) =
      (((stageLaw K w).restrict {a | (t : ℝ≥0∞) < a.life}).map (toP w t)) ⊗ₘ kP hK w t := by
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  haveI := StageLaw.isProbabilityMeasure_stageLaw hK hw
  haveI : IsFiniteKernel (kP hK w t) := isFiniteKernel_kP hK w t
  have hmp : Measurable fun a => (toP w t a, rpath w t a) :=
    (measurable_toP w t).prodMk (measurable_rpath w t)
  have hrect : ∀ (B : Set (PSt w t)) (A : Set Curve), MeasurableSet B → MeasurableSet A →
      ((stageLaw K w).restrict {a | (t : ℝ≥0∞) < a.life}).map
        (fun a => (toP w t a, rpath w t a)) (B ×ˢ A) =
      ((((stageLaw K w).restrict {a | (t : ℝ≥0∞) < a.life}).map (toP w t)) ⊗ₘ kP hK w t)
        (B ×ˢ A) := by
    intro B A hB hA
    let B' : Set Stage := toP w t ⁻¹' B
    have hB' : PastMeasurable w t B' := hB
    have hBm : MeasurableSet B' := measurable_toP w t hB
    rw [Measure.map_apply hmp (hB.prod hA), Measure.restrict_apply (hmp (hB.prod hA)),
      Measure.compProd_apply_prod hB hA, Measure.restrict_map (measurable_toP w t) hB,
      lintegral_map ((kP hK w t).measurable_coe hA) (measurable_toP w t),
      Measure.restrict_restrict hBm]
    have e1 : (fun a => (toP w t a, rpath w t a)) ⁻¹' (B ×ˢ A) ∩
        {a : Stage | (t : ℝ≥0∞) < a.life} =
        {a | a ∈ B' ∧ (t : ℝ≥0∞) < a.life ∧ rpath w t a ∈ A} := by
      ext a
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hM := stage_markov_restart hK hw ht hB' hA
    rw [e1, hM]
    refine (setLIntegral_congr_fun_ae (hBm.inter hSm) ?_).symm
    filter_upwards [ae_good hK hw ht] with a ha haE
    rw [kP_apply, pos_kv w t haE.2, κ0_eq hK (ha haE.2)]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨B, hB, A, hA, rfl⟩
    exact hrect B A hB hA
  · rw [← univ_prod_univ]
    exact hrect univ univ MeasurableSet.univ MeasurableSet.univ

/-- **The stage Markov property for joint events.** -/
theorem markov_joint {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {E : Set (PSt w t × Curve)} (hE : MeasurableSet E) :
    stageLaw K w {a | (t : ℝ≥0∞) < a.life ∧ (toP w t a, rpath w t a) ∈ E} =
      ∫⁻ a in {a | (t : ℝ≥0∞) < a.life},
        chordal K (a.reword w t) (Prod.mk (toP w t a) ⁻¹' E) ∂stageLaw K w := by
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  haveI := StageLaw.isProbabilityMeasure_stageLaw hK hw
  haveI : IsFiniteKernel (kP hK w t) := isFiniteKernel_kP hK w t
  have hmp : Measurable fun a => (toP w t a, rpath w t a) :=
    (measurable_toP w t).prodMk (measurable_rpath w t)
  have h := congrArg (fun μ : Measure (PSt w t × Curve) => μ E) (markov_prod hK hw ht)
  rw [Measure.map_apply hmp hE, Measure.restrict_apply (hmp hE), Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) (measurable_toP w t)] at h
  have e1 : {a : Stage | (t : ℝ≥0∞) < a.life ∧ (toP w t a, rpath w t a) ∈ E} =
      (fun a => (toP w t a, rpath w t a)) ⁻¹' E ∩ {a : Stage | (t : ℝ≥0∞) < a.life} := by
    ext a
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
  rw [e1, h]
  refine setLIntegral_congr_fun_ae hSm ?_
  filter_upwards [ae_good hK hw ht] with a ha haS
  rw [kP_apply, pos_kv w t haS, κ0_eq hK (ha haS)]

/-- **Conditional nullity**: if every section of a joint event is null for the chordal law of the
restarted word, the joint event is null on `{t < life}`. -/
theorem markov_null {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {E : Set (PSt w t × Curve)} (hE : MeasurableSet E)
    (h0 : ∀ a : Stage, (t : ℝ≥0∞) < a.life → stSt w t a ∈ GoodStart →
      chordal K (a.reword w t) (Prod.mk (toP w t a) ⁻¹' E) = 0) :
    stageLaw K w {a | (t : ℝ≥0∞) < a.life ∧ (toP w t a, rpath w t a) ∈ E} = 0 := by
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  rw [markov_joint hK hw ht hE]
  have h : ∫⁻ a in {a | (t : ℝ≥0∞) < a.life},
      chordal K (a.reword w t) (Prod.mk (toP w t a) ⁻¹' E) ∂stageLaw K w =
      ∫⁻ _ in {a | (t : ℝ≥0∞) < a.life}, 0 ∂stageLaw K w := by
    refine setLIntegral_congr_fun_ae hSm ?_
    filter_upwards [ae_good hK hw ht] with a ha haS
    exact h0 a haS (ha haS)
  rw [h, lintegral_zero]

/-- **Conditional nullity, almost sure form.** -/
theorem ae_markov_null {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {E : Set (PSt w t × Curve)} (hE : MeasurableSet E)
    (h0 : ∀ a : Stage, (t : ℝ≥0∞) < a.life → stSt w t a ∈ GoodStart →
      chordal K (a.reword w t) (Prod.mk (toP w t a) ⁻¹' E) = 0) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → (toP w t a, rpath w t a) ∉ E := by
  rw [ae_iff]
  have e : {a : Stage | ¬((t : ℝ≥0∞) < a.life → (toP w t a, rpath w t a) ∉ E)} =
      {a | (t : ℝ≥0∞) < a.life ∧ (toP w t a, rpath w t a) ∈ E} := by
    ext a
    simp only [mem_setOf_eq, not_imp, not_not]
  rw [e]
  exact markov_null hK hw ht hE h0

end IGBlueprint.Lib.N61_1
