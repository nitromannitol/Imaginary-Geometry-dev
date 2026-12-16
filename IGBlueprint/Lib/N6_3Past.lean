import IGBlueprint.Lib.N6_3Null
import IGBlueprint.Lib.StageMarkovM2

/-!
# Node 6.3: the restart at a fixed time, jointly with a past function

IG.tex 2353-2356 conditions on one initial stub. The stub of radius `r ≤ 1` is read off the driver
on the fixed window `[0, r²]` (`N6_3Zero.G`), so a restart at the deterministic time `r²`
suffices; no stopping time is needed.

* `rker hK w t`: the restart kernel at time `t`, the law of the restarted path given the stage,
  read off the killed-history kernel `histLaw` (a finite kernel, `isFiniteKernel_rker`).
* `ae_rker`: almost surely before the lifetime it is the chord of the restarted word
  (`StageMarkov.chordal_wd`).
* `markov_joint`: for a measurable past function `Φ` (its preimages are past events at `t`)
  with values in any measurable space `X`, and a measurable `E ⊆ X × Curve`,
  `stageLaw{t < ζ, (Φ a, rpath a) ∈ E} = ∫_{t < ζ} rker a (E_{Φ a})`. This is
  `StageMarkov.stage_markov_restart` on rectangles, extended by the π-λ theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N2_1 InteractingSLE.LawUnique

theorem measurable_stSt (w : Word) (t : ℝ≥0) : Measurable (stSt w t) :=
  (measurable_pi_iff.2 fun (i : Fin w.left.length) => (stV .left i.val t).sub (stW t)).prodMk
    (measurable_pi_iff.2 fun (j : Fin w.right.length) => (stV .right j.val t).sub (stW t))

theorem measurable_pathΨ (w : Word) : Measurable (N61_1.pathOf ∘ Ψ w) :=
  N61_1.measurable_pathOf.comp (measurable_Ψ w)

/-- The restart kernel at time `t`. -/
def rker {K : ℝ} (hK : 0 < K) (w : Word) (t : ℝ≥0) : Kernel Stage Curve :=
  Kernel.comap (Kernel.map (⟨histLaw K w.ρL w.ρR, measurable_histLaw hK⟩ :
    Kernel (St w.left.length w.right.length) (HistorySpace w.left.length w.right.length))
    (N61_1.pathOf ∘ Ψ w)) (stSt w t) (measurable_stSt w t)

theorem rker_apply {K : ℝ} (hK : 0 < K) (w : Word) (t : ℝ≥0) (a : Stage) :
    rker hK w t a = (histLaw K w.ρL w.ρR (stSt w t a)).map (N61_1.pathOf ∘ Ψ w) := by
  rw [rker, Kernel.comap_apply, Kernel.map_apply _ (measurable_pathΨ w)]
  rfl

theorem isFiniteKernel_rker {K : ℝ} (hK : 0 < K) (w : Word) (t : ℝ≥0) :
    IsFiniteKernel (rker hK w t) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun a => ?_⟩⟩
  rw [rker_apply, Measure.map_apply (measurable_pathΨ w) MeasurableSet.univ, preimage_univ]
  exact histLaw_univ_le _

theorem measurable_stSh (w : Word) (t : ℝ≥0) : Measurable (stSh w t) := by
  have hlife := PathMeasurable.measurable_life
  have hWa := N2_1.adapted_const (X := fun s (a : Stage) => a.W s) hlife fun s => stW s
  have hLa : ∀ i : Fin w.left.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.left w i s) :=
    fun i => N2_1.adapted_const hlife fun s => stV .left i.val s
  have hRa : ∀ j : Fin w.right.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.right w j s) :=
    fun j => N2_1.adapted_const hlife fun s => stV .right j.val s
  exact measurable_killedHistory (isMeasurableKilledDriving_shift hWa hLa hRa t)

theorem measurable_rpath (w : Word) (t : ℝ≥0) : Measurable (rpath w t) :=
  (measurable_pathΨ w).comp (measurable_stSh w t)

/-- Ordered separated positions at a fixed positive time, under the stage law. -/
theorem ae_goodStart {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → stSt w t a ∈ GoodStart := by
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, -⟩, -, hlaw⟩ := hS
  have hm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life → stSt w t a ∈ GoodStart} := by
    have e1 : {a : Stage | (t : ℝ≥0∞) < a.life → stSt w t a ∈ GoodStart} =
        {a : Stage | (t : ℝ≥0∞) < a.life}ᶜ ∪ stSt w t ⁻¹' GoodStart := by
      ext a
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, not_lt]
      constructor
      · intro h
        by_cases h' : (t : ℝ≥0∞) < a.life
        · exact Or.inr (h h')
        · exact Or.inl (not_lt.1 h')
      · rintro (h | h) h'
        · exact absurd h' (not_lt.2 h)
        · exact h
    rw [e1]
    exact (measurableSet_lt measurable_const PathMeasurable.measurable_life).compl.union
      ((measurable_stSt w t) measurableSet_goodStart)
  rw [← hlaw, ae_map_iff hXm.aemeasurable hm]
  filter_upwards [ae_startAt_good hEv.2 ht] with ω h hω
  exact h hω

/-- Before the lifetime the restart kernel is the chord of the restarted word. -/
theorem ae_rker {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → chordal K (a.reword w t) = rker hK w t a := by
  filter_upwards [ae_goodStart hK hw ht] with a ha hl
  show chordal K (wd w (stSt w t a)) = _
  rw [chordal_wd hK (ha hl), rker_apply]

variable {X : Type*} [mX : MeasurableSpace X]

/-- The section measure of the restart kernel along a past function is measurable. -/
theorem measurable_sect {K : ℝ} (hK : 0 < K) (w : Word) (t : ℝ≥0) {Φ : Stage → X}
    (hΦm : Measurable Φ) {E : Set (X × Curve)} (hE : MeasurableSet E) :
    Measurable fun a => rker hK w t a (Prod.mk (Φ a) ⁻¹' E) := by
  have := isFiniteKernel_rker hK w t
  have hE' : MeasurableSet {p : Stage × Curve | (Φ p.1, p.2) ∈ E} :=
    (hΦm.prodMap measurable_id) hE
  exact Kernel.measurable_kernel_prodMk_left hE'

/-- **The joint restart identity on rectangles.** -/
theorem markov_rect {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {Φ : Stage → X} (hΦ : ∀ S, MeasurableSet S → PastMeasurable w t (Φ ⁻¹' S))
    (hΦm : Measurable Φ) {S : Set X} {A : Set Curve} (hS : MeasurableSet S)
    (hA : MeasurableSet A) :
    stageLaw K w {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ S ×ˢ A} =
      ∫⁻ a in {a | (t : ℝ≥0∞) < a.life}, rker hK w t a (Prod.mk (Φ a) ⁻¹' (S ×ˢ A))
        ∂stageLaw K w := by
  have hT : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  have hB : MeasurableSet (Φ ⁻¹' S) := hΦm hS
  have e1 : {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ S ×ˢ A} =
      {a | a ∈ Φ ⁻¹' S ∧ (t : ℝ≥0∞) < a.life ∧ rpath w t a ∈ A} := by
    ext a
    simp only [mem_setOf_eq, mem_prod, mem_preimage]
    tauto
  rw [e1, stage_markov_restart hK hw ht (hΦ S hS) hA]
  have e2 : {a : Stage | a ∈ Φ ⁻¹' S ∧ (t : ℝ≥0∞) < a.life} =
      Φ ⁻¹' S ∩ {a : Stage | (t : ℝ≥0∞) < a.life} := rfl
  rw [e2, ← Measure.restrict_restrict hB, ← lintegral_indicator hB]
  refine setLIntegral_congr_fun_ae hT ?_
  filter_upwards [ae_rker hK hw ht] with a ha hl
  by_cases h : Φ a ∈ S
  · rw [indicator_of_mem (show a ∈ Φ ⁻¹' S from h), ha hl, mk_preimage_prod_right h]
  · rw [indicator_of_notMem (show a ∉ Φ ⁻¹' S from h), mk_preimage_prod_right_eq_empty h,
      measure_empty]

/-- **The joint restart identity**: given a past function `Φ`, the restarted path has the
restart kernel as conditional law, jointly with `Φ`. -/
theorem markov_joint {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {Φ : Stage → X} (hΦ : ∀ S, MeasurableSet S → PastMeasurable w t (Φ ⁻¹' S))
    (hΦm : Measurable Φ) {E : Set (X × Curve)} (hE : MeasurableSet E) :
    stageLaw K w {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ E} =
      ∫⁻ a in {a | (t : ℝ≥0∞) < a.life}, rker hK w t a (Prod.mk (Φ a) ⁻¹' E) ∂stageLaw K w := by
  haveI := isFiniteKernel_rker hK w t
  haveI := StageLaw.isProbabilityMeasure_stageLaw hK hw
  have hT : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  have hset : ∀ E : Set (X × Curve), MeasurableSet E →
      MeasurableSet {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ E} := fun E hE =>
    hT.inter ((hΦm.prodMk (measurable_rpath w t)) hE)
  induction E, hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm
    isPiSystem_prod with
  | empty => simp
  | basic E hE =>
    obtain ⟨S, hS, A, hA, rfl⟩ := hE
    exact markov_rect hK hw ht hΦ hΦm hS hA
  | compl E hE ih =>
    have huniv := markov_rect hK hw ht hΦ hΦm MeasurableSet.univ MeasurableSet.univ
    rw [univ_prod_univ] at huniv
    have e1 : {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ Eᶜ} =
        {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ (univ : Set (X × Curve))} \
          {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ E} := by
      ext a
      simp only [mem_setOf_eq, mem_compl_iff, mem_univ, and_true, mem_diff, not_and]
      tauto
    have hsub : {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ E} ⊆
        {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ (univ : Set (X × Curve))} :=
      fun a h => ⟨h.1, mem_univ _⟩
    rw [e1, measure_diff hsub (hset E hE).nullMeasurableSet (measure_ne_top _ _), huniv, ih]
    have hfin : ∫⁻ a in {a : Stage | (t : ℝ≥0∞) < a.life},
        rker hK w t a (Prod.mk (Φ a) ⁻¹' E) ∂stageLaw K w ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in {a : Stage | (t : ℝ≥0∞) < a.life}, 1
        ∂stageLaw K w) ?_ (lintegral_mono fun a => ?_)
      · rw [lintegral_one]
        exact measure_ne_top _ _
      · rw [rker_apply]
        exact (measure_mono (subset_univ _)).trans
          (by rw [Measure.map_apply (measurable_pathΨ w) MeasurableSet.univ, preimage_univ]
              exact histLaw_univ_le _)
    simp only [preimage_univ]
    rw [← lintegral_sub (measurable_sect hK w t hΦm hE) hfin
      (Eventually.of_forall fun a => measure_mono (subset_univ _))]
    refine lintegral_congr fun a => ?_
    rw [preimage_compl, measure_compl (measurable_prodMk_left hE) (measure_ne_top _ _)]
  | iUnion f hdisj hf ih =>
    have e1 : {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ ⋃ i, f i} =
        ⋃ i, {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ f i} := by
      ext a
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨h1, i, h2⟩
        exact ⟨i, h1, h2⟩
      · rintro ⟨i, h1, h2⟩
        exact ⟨h1, i, h2⟩
    rw [e1, measure_iUnion (fun i j hij => ?_) (fun i => hset _ (hf i))]
    · simp_rw [ih]
      rw [← lintegral_tsum (fun i => (measurable_sect hK w t hΦm (hf i)).aemeasurable)]
      refine lintegral_congr fun a => ?_
      rw [preimage_iUnion, measure_iUnion (fun i j hij => (hdisj hij).preimage _)
        (fun i => measurable_prodMk_left (hf i))]
    · exact Disjoint.mono (fun a h => h.2) (fun a h => h.2) ((hdisj hij).preimage _)

end IGBlueprint.Lib.N6_3
