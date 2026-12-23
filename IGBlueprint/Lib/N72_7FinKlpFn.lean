import IGBlueprint.Lib.N72_7FinFplFn
import IGBlueprint.Lib.N42_1FinInit

/-!
# Node 72.7, `LineP`: the strands of a program end when their word is not ready

`ae_fn_all`: `Fpl.ae_fn`, which is about one word, holds almost surely for all stages of a program.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Klp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {P : Measure HField} {C : HField → Outward} {b : Steps} {u : BoundaryPlan} {n : ℕ}

/-- The strand of a turn, also for a state that is done. -/
def sg (k φ : ℝ) (c : Outward) : Stage := sampleStage (k, c.state.turn k φ, shift (gfld c) (φ * chi k))

theorem sg_eq {c : Outward} (h : c.state.done = false) (φ : ℝ) : sg k φ c = c.state.strand k φ := by
  unfold sg; rw [gfld_live h]; rfl

/-- The three facts on a strand. -/
def Fa (v : Word) (a : Stage) : Prop := v.ordered ∧ N40_1Fin.Ok v a ∧ Fpl.Fn v a

theorem null_stage [StandardBorelSpace HField] [IsFiniteMeasure P] (h : MO C P) (i : BoundaryTurn) :
    NullMeasurableSet {ω | (C ω).state.done = false → ((C ω).state.turn k i.θ).ready → Fa ((C ω).state.turn k i.θ) (sg k i.θ (C ω))} P := by
  have a1 := aem_turn (k := k) h i
  have a3 : AEMeasurable (fun ω => sg k i.θ (C ω)) P :=
    sampler.1.comp_aemeasurable (aemeasurable_const.prodMk (a1.prodMk ((measurable_shift (i.θ * chi k)).comp_aemeasurable h.fld)))
  have h0 : NullMeasurableSet {ω | (C ω).state.done = false} P := h.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  have h1 : NullMeasurableSet {ω | ((C ω).state.turn k i.θ).ready} P := by
    refine ((measurableSet_ready a1.measurable_mk).nullMeasurableSet (μ := P)).congr ?_
    filter_upwards [a1.ae_eq_mk] with ω h2
    show (_ : Prop) = _
    rw [h2]
  have h3 : NullMeasurableSet {ω | Fa ((C ω).state.turn k i.θ) (sg k i.θ (C ω))} P := by
    refine (Fpl.null_fn P a1.measurable_mk a3.measurable_mk).congr ?_
    filter_upwards [a1.ae_eq_mk, a3.ae_eq_mk] with ω b1 b3
    show (_ : Prop) = _
    rw [b1, b3]; rfl
  exact (h0.compl.union (h1.compl.union h3)).congr (Eventually.of_forall fun ω => propext (by
    show (¬ _ ∨ (¬ _ ∨ _)) ↔ (_ → _ → _)
    rw [← imp_iff_not_or, ← imp_iff_not_or]; rfl))

theorem inv_fn [StandardBorelSpace HField] [IsProbabilityMeasure P] (hk : flowing k) {Γ : Type} [MeasurableSpace Γ] [StandardBorelSpace Γ] {d : HField → Γ}
    {Φ : Γ → Skel} {γ : WordLog → Γ} (h : Inv P k b u C n d Φ γ) (i : BoundaryTurn) :
    ∀ᵐ ω ∂P, (C ω).state.done = false → ((C ω).state.turn k i.θ).ready → Fa ((C ω).state.turn k i.θ) (sg k i.θ (C ω)) := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_stage h.mo i).compl ?_
  filter_upwards [h.fibers] with ω₀ ⟨_, a2, a3⟩
  set S := Φ (d ω₀) with hS
  have eturn : ∀ ω, Same (C ω) (S.out ω) → (C ω).state.turn k i.θ = S.turn k i := fun ω c2 => by rw [turn_eq, c2.w, c2.l]; rfl
  by_cases hd : S.done = false
  swap
  · filter_upwards [a2] with ω c2 h1
    exact absurd (c2.done.symm.trans h1) hd
  by_cases hr : (S.turn k i).ready
  swap
  · filter_upwards [a2] with ω c2 _ h1
    exact absurd (eturn ω c2 ▸ h1) hr
  have hfix := Fpl.ae_fn hk hr
  have hlaw : (fib P d ω₀).map (S.src k i) = (S.turn k i).field k := by
    have h1 := congrArg (Measure.map Prod.snd) (strand_law hk a3 hd hr)
    rw [N37_3.coupled_snd hk.1 hr.1, Measure.map_map measurable_snd ((a3.sst.meas_strand hd i).prodMk (a3.sst.meas_src hd i))] at h1
    exact h1
  rw [← hlaw] at hfix
  filter_upwards [ae_of_ae_map (a3.sst.meas_src hd i).aemeasurable hfix, a2] with ω c1 c2 h1 _
  have efld : (C ω).state.h = S.fld ω := c2.h h1
  unfold sg
  rw [gfld_live h1, eturn ω c2, efld]
  exact c1

/-- **At all stages the strand of each ready turn is `Fn`.** -/
theorem ae_fn_all (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) : ∀ᵐ ω ∂b.law, ∀ n, ∀ i ∈ u,
    (Outward.atStage k b u ω n).state.runs k i.θ → Fpl.Fn ((Outward.atStage k b u ω n).state.turn k i.θ) ((Outward.atStage k b u ω n).state.strand k i.θ) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := prob_law hk hb
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨Γ, _, _, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
  have h1 := (ae_ball_iff (μ := b.law) (S := {i | i ∈ u}) (List.finite_toSet u).countable).2 fun i _ => inv_fn hk h i
  filter_upwards [h1] with ω h2 i hi hr
  have h3 := (h2 i hi hr.1 hr.2).2.2
  rw [sg_eq hr.1] at h3
  exact h3

end IGBlueprint.Lib.N72_7Fin.Klp
