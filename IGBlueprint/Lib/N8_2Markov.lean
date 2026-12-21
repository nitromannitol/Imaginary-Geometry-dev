import IGBlueprint.Lib.N8_2Iter
import IGBlueprint.Lib.N8_2ReadMeas
import IGBlueprint.Lib.N1_1Cond

/-!
# 8.2: one fresh step as a kernel step (row 12, Markov representation, generic part)

Each active step and each connector of a pass is a deterministic function of the current state
and the current field, and by 7.3 the field is fresh given the state. So the law of the next state
is the law of the current state, composed with a Markov kernel (`map_step_of_given`). Iterating
this (with the identity on finished states) makes the pass law a `N8_2Iter.chainLaw`, which
`N8_2Iter.tvLe_chain` compares.

The open part of row 12 is the measurable coding of the cursor state (N1's `CodedCursor`,
`stepCode`, `measurable_stepCode`, `stepCode_matches_cursor`) and the stopped iteration on it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N8_2Markov
open IGBlueprint IGBlueprint.Lib

variable {Ω S Y : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]

/-- **A composition-product pushed forward** is a bind against the pushed kernels. -/
theorem compProd_map_eq_bind (μ : Measure S) [SFinite μ] (κ : Kernel S Y) [IsMarkovKernel κ]
    {Z : Type} [MeasurableSpace Z] {T : S × Y → Z} (hT : Measurable T) :
    (μ.compProd κ).map T = μ.bind fun x => (κ x).map fun y => T (x, y) := by
  have hm : Measurable fun x => (κ x).map fun y => T (x, y) :=
    N8_2ReadMeas.measurable_map_section κ.measurable (fun _ => inferInstance) hT
  ext s hs
  rw [Measure.map_apply hT hs, Measure.compProd_apply (hT hs),
    Measure.bind_apply hs hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply (f := fun y => T (x, y)) (hT.comp measurable_prodMk_left) hs] <;> rfl

/-- **One fresh step.** If `G` is fresh given `F` with kernel `K`, then the law of `T (F, G)` is the
law of `F` composed with a Markov version of `K` pushed by `T (x, ·)`. -/
theorem map_step_of_given [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → S}
    {G : Ω → Y} {K : S → Measure Y} (hg : Given P F G K) {Z : Type} [MeasurableSpace Z]
    {T : S × Y → Z} (hT : Measurable T) :
    ∃ κ : Kernel S Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      P.map (fun ω => T (F ω, G ω)) = (P.map F).bind fun x => (κ x).map fun y => T (x, y) := by
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hg
  haveI := hκ
  refine ⟨κ, hκ, hκK, ?_⟩
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hg.1.prodMk hg.2.1
  rw [← compProd_map_eq_bind (P.map F) κ hT]
  show P.map (fun ω => T (F ω, G ω)) = (Measure.compProd (P.map F) κ).map T
  rw [← hpair, AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hFG] <;> rfl

/-- The step kernel: the identity on finished states, the fresh step otherwise. -/
def stopKernel (D : Set S) (κ : Kernel S Y) (T : S × Y → S) (x : S) : Measure S :=
  if x ∈ D then Measure.dirac x else (κ x).map fun y => T (x, y)

theorem measurable_stopKernel {D : Set S} (hD : MeasurableSet D) (κ : Kernel S Y)
    [IsMarkovKernel κ] {T : S × Y → S} (hT : Measurable T) : Measurable (stopKernel D κ T) := by
  unfold stopKernel
  exact Measurable.ite hD Measure.measurable_dirac
    (N8_2ReadMeas.measurable_map_section κ.measurable (fun _ => inferInstance) hT)

theorem isProbabilityMeasure_stopKernel (D : Set S) (κ : Kernel S Y) [IsMarkovKernel κ]
    (T : S × Y → S) (x : S) : IsProbabilityMeasure (stopKernel D κ T x) := by
  unfold stopKernel
  split_ifs <;> infer_instance

/-- **One stopped fresh step.** Finished states stay; otherwise the next state is `T` of the
state and a fresh input. -/
theorem map_stop_step [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F F' : Ω → S}
    {G : Ω → Y} {K : S → Measure Y} (hF : Measurable F) (hF' : Measurable F') {D : Set S}
    (hD : MeasurableSet D) {T : S × Y → S} (hT : Measurable T)
    (hstep : ∀ ω, F' ω = if F ω ∈ D then F ω else T (F ω, G ω))
    (hg : Given (P.restrict (F ⁻¹' D)ᶜ) F G K) :
    ∃ κ : Kernel S Y, IsMarkovKernel κ ∧ P.map F' = (P.map F).bind (stopKernel D κ T) := by
  obtain ⟨κ, hκ, -, hmap⟩ := map_step_of_given hg hT
  haveI := hκ
  refine ⟨κ, hκ, ?_⟩
  have hA : MeasurableSet (F ⁻¹' D) := hF hD
  have hsk := measurable_stopKernel hD κ hT
  have hpush : Measurable fun x => (κ x).map fun y => T (x, y) :=
    N8_2ReadMeas.measurable_map_section κ.measurable (fun _ => inferInstance) hT
  ext s hs
  have hint : ∫⁻ x, stopKernel D κ T x s ∂(P.map F) = ∫⁻ ω, stopKernel D κ T (F ω) s ∂P :=
    lintegral_map ((Measure.measurable_coe hs).comp hsk) hF
  rw [Measure.map_apply hF' hs, Measure.bind_apply hs hsk.aemeasurable, hint,
    ← measure_inter_add_sdiff (F' ⁻¹' s) hA, ← lintegral_add_compl _ hA]
  congr 1
  · -- finished states do not move
    have e1 : F' ⁻¹' s ∩ F ⁻¹' D = F ⁻¹' s ∩ F ⁻¹' D := by
      ext ω
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hstep ω, if_pos h2] at h1
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [hstep ω, if_pos h2]
        exact ⟨h1, h2⟩
    have e2 : ∫⁻ ω in F ⁻¹' D, stopKernel D κ T (F ω) s ∂P =
        ∫⁻ ω in F ⁻¹' D, (F ⁻¹' s).indicator 1 ω ∂P := by
      refine setLIntegral_congr_fun hA fun ω hω => ?_
      have hωD : F ω ∈ D := hω
      by_cases h : F ω ∈ s
      · rw [Set.indicator_of_mem (show ω ∈ F ⁻¹' s from h), Pi.one_apply]
        simp only [stopKernel, if_pos hωD]
        exact Measure.dirac_apply_of_mem h
      · rw [Set.indicator_of_notMem (show ω ∉ F ⁻¹' s from h)]
        simp only [stopKernel, if_pos hωD]
        rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h]
    rw [e1, e2, lintegral_indicator_one (hF hs), Measure.restrict_apply (hF hs)]
  · -- unfinished states take the fresh step
    have e3 : ∫⁻ ω in (F ⁻¹' D)ᶜ, stopKernel D κ T (F ω) s ∂P =
        ∫⁻ ω in (F ⁻¹' D)ᶜ, ((κ (F ω)).map fun y => T (F ω, y)) s ∂P := by
      refine setLIntegral_congr_fun hA.compl fun ω hω => ?_
      have hωD : F ω ∉ D := hω
      simp only [stopKernel, if_neg hωD]
    have hTm : AEMeasurable (fun ω => T (F ω, G ω)) (P.restrict (F ⁻¹' D)ᶜ) :=
      hT.comp_aemeasurable (hg.1.prodMk hg.2.1)
    have e4 : ∫⁻ ω in (F ⁻¹' D)ᶜ, ((κ (F ω)).map fun y => T (F ω, y)) s ∂P =
        (P.restrict (F ⁻¹' D)ᶜ) ((fun ω => T (F ω, G ω)) ⁻¹' s) := by
      have hint2 : ∫⁻ x, ((κ x).map fun y => T (x, y)) s ∂((P.restrict (F ⁻¹' D)ᶜ).map F) =
          ∫⁻ ω, ((κ (F ω)).map fun y => T (F ω, y)) s ∂(P.restrict (F ⁻¹' D)ᶜ) :=
        lintegral_map ((Measure.measurable_coe hs).comp hpush) hF
      rw [← Measure.map_apply_of_aemeasurable hTm hs, hmap,
        Measure.bind_apply hs hpush.aemeasurable, hint2]
    have e5 : F' ⁻¹' s \ F ⁻¹' D = (fun ω => T (F ω, G ω)) ⁻¹' s ∩ (F ⁻¹' D)ᶜ := by
      ext ω
      simp only [mem_diff, mem_inter_iff, mem_preimage, mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hstep ω, if_neg h2] at h1
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [hstep ω, if_neg h2]
        exact ⟨h1, h2⟩
    rw [e3, e4, e5, Measure.restrict_apply' hA.compl]

/-- **Iterated stopped fresh steps form a chain.** The law of the state after `n` steps is the
`n`-step `chainLaw` of Markov stop kernels. -/
theorem map_iterate_of_given [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → S} {H : ℕ → Ω → Y} {K : S → Measure Y} (hX : ∀ n, Measurable (X n))
    {D : Set S} (hD : MeasurableSet D) {T : S × Y → S} (hT : Measurable T)
    (hstep : ∀ n ω, X (n + 1) ω = if X n ω ∈ D then X n ω else T (X n ω, H n ω))
    (hg : ∀ n, Given (P.restrict (X n ⁻¹' D)ᶜ) (X n) (H n) K) :
    ∃ κ : ℕ → Kernel S Y, (∀ n, IsMarkovKernel (κ n)) ∧
      ∀ n, P.map (X n) = N8_2Iter.chainLaw (P.map (X 0)) (fun m => stopKernel D (κ m) T) n := by
  choose κ hκ hmap using fun n => map_stop_step (hX n) (hX (n + 1)) hD hT (hstep n) (hg n)
  refine ⟨κ, hκ, fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [N8_2Iter.chainLaw_succ, ← ih]
    exact hmap n

end IGBlueprint.Lib.N8_2Markov
