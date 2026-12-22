import IGBlueprint.Lib.N8_2Lift
import IGBlueprint.Lib.N8_2Down
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N62_4ReadyCarrier

/-!
# 8.2: the record chain of a pass

This module gives the step law of the walk as used by the IG proof of `lem:inwardshieldlimit`: one
universal kernel drives every pass, and only the starting word differs.

* `cursor_succ`, `step_of_ready`, `step_of_unready`, `cursor_succ_of_ready`: the deterministic step.
  A cursor that is not done and has a ready word takes `N8_2Lift.stepWith` with its sampled stage;
  otherwise it connects.
* `given_stage_of_field`: a Dirichlet field with the law of a ready word, through the sampler,
  gives a stage with the stage law of that word (`N42_1Sampler.sampler_given`, `coupled_stage`).
* Import hygiene: `N15_6`, `N14_1Given` and `N37_3KillK` reach `IGBlueprint.S08`, which the 8.2 body
  lives in. `coupled_stage` (as the stage marginal in `N4_5ZT.paired_fst`), `given_pair_fst`
  (as `N14_1.given_fst`) and `given_restrict_pre` (as `N37_3Kl.given_restrictK` for a preimage) are
  restated over `S08`-free imports, with distinct names.
* `stage_given`: **the conditional stage law along a pass.** Under clause 1 of `Pass.fresh` (the
  7.3 conclusion), on the event that step `n` is live and its word is ready, the sampled stage has
  conditional law `stageLaw k word` given the prior, the history to `n` and the word.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Chain
open IGBlueprint IGBlueprint.Lib

theorem step_of_ready {C : Cursor} (k : ℝ) (s : Side) (hd : C.done = false) (hr : C.w.ready) :
    C.step k s = N8_2Lift.stepWith C k (sampleStage (k, C.w, C.h)) := by
  have h1 : ¬ (C.done = true) := by
    rw [hd]
    exact Bool.false_ne_true
  unfold Cursor.step
  rw [if_neg h1, if_pos hr]
  exact N8_2Lift.activeStep_eq C k

theorem step_of_unready {C : Cursor} (k : ℝ) (s : Side) (hd : C.done = false)
    (hr : ¬ C.w.ready) : C.step k s = C.connect k s := by
  have h1 : ¬ (C.done = true) := by
    rw [hd]
    exact Bool.false_ne_true
  unfold Cursor.step
  rw [if_neg h1, if_neg hr]

theorem cursor_succ (p : Pass) (n : ℕ) : p.cursor (n + 1) = (p.cursor n).step p.k p.side := by
  exact Function.iterate_succ_apply' (fun c : Cursor => c.step p.k p.side) n _

/-- **A live ready step is the active step with the sampled stage.** -/
theorem cursor_succ_of_ready (p : Pass) (n : ℕ) (hd : (p.cursor n).done = false)
    (hr : (p.cursor n).w.ready) :
    p.cursor (n + 1) =
      N8_2Lift.stepWith (p.cursor n) p.k (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)) := by
  rw [cursor_succ, step_of_ready _ _ hd hr]

/-- The stage marginal of the coupled law is the stage law (as in `N4_5ZT.paired_fst`). -/
theorem coupled_stage {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (coupled k w).map Prod.fst = stageLaw k w := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, hXh, hlaw⟩ :
      IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists
  rw [← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXh]
  exact N4_5ZN.map_stageLaw hk hw hC hXm hfg

/-- The first coordinate of a conditionally distributed pair (as `N14_1.given_fst`). -/
theorem given_pair_fst {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {H : Ω → Z}
    {K : X → Measure (Y × Z)} (h : Given P F (fun ω => (G ω, H ω)) K) :
    Given P F G (fun x => (K x).map Prod.fst) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, measurable_fst.comp_aemeasurable h2,
    (Measure.measurable_map _ measurable_fst).comp_aemeasurable h3, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h4] with x hx
    haveI := hx
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  · have e : {ω | F ω ∈ A ∧ G ω ∈ B} = {ω | F ω ∈ A ∧ (G ω, H ω) ∈ B ×ˢ (univ : Set Z)} := by
      ext ω
      simp
    rw [e, h5 A _ hA (hB.prod MeasurableSet.univ)]
    refine lintegral_congr fun ω => ?_
    show K (F ω) (B ×ˢ univ) = (K (F ω)).map Prod.fst B
    rw [Measure.map_apply measurable_fst hB, ← Set.prod_univ]

/-- Image laws are monotone in the measure (as `N37_3Kl.map_le_of_le`). -/
theorem map_le_of_le_ae {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {μ ν : Measure Ω}
    {f : Ω → X} (h : μ ≤ ν) (hf : AEMeasurable f ν) : μ.map f ≤ ν.map f := by
  have hμ : f =ᵐ[μ] hf.mk f := Measure.AbsolutelyContinuous.ae_le
    (Measure.absolutelyContinuous_of_le h) hf.ae_eq_mk
  rw [Measure.map_congr hμ, Measure.map_congr hf.ae_eq_mk]
  exact Measure.map_mono h hf.measurable_mk

/-- Restriction of a conditional law to an event of the conditioning variable
(as `N37_3Kl.given_restrictK` with `E = Z ⁻¹' A₀`). -/
theorem given_restrict_pre {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {Q : Measure Ω} {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y}
    (h : Given Q Z F K) {A₀ : Set X} (hA₀ : MeasurableSet A₀) :
    Given (Q.restrict (Z ⁻¹' A₀)) Z F K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hE : NullMeasurableSet (Z ⁻¹' A₀) Q := h1.nullMeasurableSet_preimage hA₀
  have hle : (Q.restrict (Z ⁻¹' A₀)).map Z ≤ Q.map Z :=
    map_le_of_le_ae Measure.restrict_le_self h1
  have hac := Measure.absolutelyContinuous_of_le hle
  refine ⟨h1.restrict, h2.restrict, h3.mono_ac hac, hac.ae_le h4, fun A B hA hB => ?_⟩
  have hZA : NullMeasurableSet (Z ⁻¹' A) (Q.restrict (Z ⁻¹' A₀)) :=
    h1.restrict.nullMeasurable hA
  rw [Measure.restrict_apply₀' hE, Measure.restrict_restrict₀ hZA]
  have e1 : {ω | Z ω ∈ A ∧ F ω ∈ B} ∩ Z ⁻¹' A₀ = {ω | Z ω ∈ A ∩ A₀ ∧ F ω ∈ B} := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage]
    tauto
  have e2 : Z ⁻¹' A ∩ Z ⁻¹' A₀ = Z ⁻¹' (A ∩ A₀) := (preimage_inter).symm
  rw [e1, h5 _ B (hA.inter hA₀) hB, e2]

/-- **A field with the law of a ready word samples the stage law.** -/
theorem given_stage_of_field {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {Q : Measure Ω} [IsFiniteMeasure Q] {k : ℝ} (hk : ordinary k) {Z : Ω → X} {H : Ω → HField}
    {w : X → Word} (hw : Measurable w) (h : Given Q Z H (fun x => (w x).field k)) :
    Given (Q.restrict {ω | (w (Z ω)).ready}) Z (fun ω => sampleStage (k, w (Z ω), H ω))
      (fun x => stageLaw k (w x)) := by
  have hA : MeasurableSet {x | (w x).ready} := hw N62_4.measurableSet_ready_word
  have hE : NullMeasurableSet {ω | (w (Z ω)).ready} Q := h.1.nullMeasurableSet_preimage hA
  have h2 : Given (Q.restrict {ω | (w (Z ω)).ready}) Z H (fun x => (w x).field k) :=
    given_restrict_pre h hA
  have hR : ∀ᵐ x ∂(Q.restrict {ω | (w (Z ω)).ready}).map Z, (w x).ready := by
    rw [MeasureTheory.ae_map_iff h2.1 hA]
    filter_upwards [ae_restrict_mem₀ hE] with ω hω
    exact hω
  have h3 := N42_1Sampler.sampler_given hw hk hR h2
  have h4 := given_pair_fst h3
  refine N8_2Down.given_congr_kernel h4 ?_
  filter_upwards [hR] with x hx
  exact coupled_stage hk.1 hx.1

/-- **The conditional stage law along a pass** (7.3 fresh clause 1 + the sampler). -/
theorem stage_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℝ} (hk : ordinary k) {prior : Ω → X} {F : Ω → Pass}
    (hf : Pass.fresh P k prior F) (n : ℕ) :
    Given ((P.restrict {ω | ((F ω).cursor n).done = false}).restrict
        {ω | ((F ω).cursor n).w.ready})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h))
      (fun z => stageLaw k z.2.2) :=
  given_stage_of_field hk measurable_snd.snd (hf.1 n)

end IGBlueprint.Lib.N8_2Chain
