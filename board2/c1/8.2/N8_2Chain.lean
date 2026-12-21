import IGBlueprint.Lib.N8_2Lift
import IGBlueprint.Lib.N8_2Down
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N37_3KillK
import IGBlueprint.Lib.N62_4ReadyCarrier

/-!
# 8.2: the record chain of a pass

This module gives the step law of the walk as used by the IG proof of `lem:inwardshieldlimit`: one
universal kernel drives every pass, and only the starting word differs.

* `cursor_succ`, `step_of_ready`, `step_of_unready`, `cursor_succ_of_ready`: the deterministic step.
  A cursor that is not done and has a ready word takes `N8_2Lift.stepWith` with its sampled stage;
  otherwise it connects.
* `given_stage_of_field`: a Dirichlet field with the law of a ready word, through the sampler,
  gives a stage with the stage law of that word (`N42_1Sampler.sampler_given`,
  `N15_6.coupled_fst`).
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

/-- **A field with the law of a ready word samples the stage law.** -/
theorem given_stage_of_field {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {Q : Measure Ω} [IsFiniteMeasure Q] {k : ℝ} (hk : ordinary k) {Z : Ω → X} {H : Ω → HField}
    {w : X → Word} (hw : Measurable w) (h : Given Q Z H (fun x => (w x).field k)) :
    Given (Q.restrict {ω | (w (Z ω)).ready}) Z (fun ω => sampleStage (k, w (Z ω), H ω))
      (fun x => stageLaw k (w x)) := by
  have hA : MeasurableSet {x | (w x).ready} := hw N62_4.measurableSet_ready_word
  have hE : NullMeasurableSet {ω | (w (Z ω)).ready} Q := h.1.nullMeasurableSet_preimage hA
  have h2 : Given (Q.restrict {ω | (w (Z ω)).ready}) Z H (fun x => (w x).field k) :=
    N37_3Kl.given_restrictK h hA hE (Eventually.of_forall fun _ => Iff.rfl)
  have hR : ∀ᵐ x ∂(Q.restrict {ω | (w (Z ω)).ready}).map Z, (w x).ready := by
    rw [MeasureTheory.ae_map_iff h2.1 hA]
    filter_upwards [ae_restrict_mem₀ hE] with ω hω
    exact hω
  have h3 := N42_1Sampler.sampler_given hw hk hR h2
  have h4 := N14_1.given_fst h3
  refine N8_2Down.given_congr_kernel h4 ?_
  filter_upwards [hR] with x hx
  exact N15_6.coupled_fst hk.1 hx.1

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
