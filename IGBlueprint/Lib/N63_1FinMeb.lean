import IGBlueprint.Lib.N63_1FinLau
import IGBlueprint.Lib.N62_7FinMea
import IGBlueprint.Lib.N43_4FinFrm
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N51_3FinMec
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N39_2FinMeas
import IGBlueprint.Lib.N47_2FinWalWrd

/-!
# Node 63.1: the two arcs are measurable functions of the two depths and the field

`meas_words'`: words of step data with measurable values. `meas_lau`: the word of the arc. `meas_arc`, `meas_outer`, `meas_chd`: the arc, the
boundary path and the closing chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint (jointGraph)
open InteractingSLE.PiecewiseConstantBoundaryData (rightLim)

variable {K : ℝ}

/-- **Words of step data with measurable values.** -/
theorem meas_words' (hK : 0 < K) {X : Type} [MeasurableSpace X] {b : X → Steps} (hb : ∀ x, (b x).valid)
    (hm : ∀ y : ℝ, Measurable fun x => (b x).value y) : Measurable fun x => (b x).word K 0 0 := by
  refine N47_2Fin.Wal.measurable_words hK hb fun q => ?_
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (x : X) => (b x).value ((q : ℝ) + 1 / ((n : ℝ) + 1))) (fun n => hm _)
    (tendsto_pi_nhds.2 fun x => ?_)
  have h1 := N5_2Fin.eventually_limR (hb x) (q : ℝ)
  have h2 : Tendsto (fun n : ℕ => (q : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (q : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (q : ℝ)
    · show (q : ℝ) < q + 1 / ((n : ℝ) + 1)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h2.eventually h1] with n hn
  exact hn.2.symm

theorem meas_single {X : Type} [MeasurableSpace X] {f : X → ℝ × ℝ} (hf : Measurable f) : Measurable fun x => ([f x] : Marks) := by
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  cases i with
  | zero => exact N42_1Fin.measurable_some₁ hf
  | succ n => exact measurable_const

theorem meas_wd (K : ℝ) : Measurable (wd K) :=
  N42_1Fin.measurable_word (meas_single ((measurable_pi_apply _).prodMk measurable_const))
    (meas_single ((measurable_pi_apply _).prodMk measurable_const))

theorem meas_pos (s : Side) : Measurable fun e : Side → ℝ => pos e s := by
  simp only [pos_eq]
  exact (measurable_pi_apply _).inv.neg

theorem meas_val (K : ℝ) {X : Type} [MeasurableSpace X] {e : X → Side → ℝ} (he : Measurable e) {y : X → ℝ} (hy : Measurable y) :
    Measurable fun x => (outS K (wd K (e x))).value (y x) := by
  show Measurable fun x => InteractingSLE.Sec7.StripSysField.returnData _ _ _ (y x)
  unfold InteractingSLE.Sec7.StripSysField.returnData InteractingSLE.Sec7.StripSysField.liftBoundary
  have h1 : Measurable fun x => (wd K (e x)).heights K (-(y x)⁻¹) := N42_1Fin.measurable_heights ((meas_wd K).comp he) K hy.inv.neg
  exact (h1.neg.add_const _).add (measurable_const.mul (Measurable.ite (measurableSet_lt hy measurable_const) measurable_const measurable_const))

/-- The outward word at the origin. -/
def out0 (K : ℝ) (e : Side → ℝ) : Word := (outS K (wd K e)).word (dual K) 0 0

theorem meas_out0 (hK : narrow K) : Measurable (out0 K) :=
  meas_words' (dual_flow hK).1 (fun _ => outS_valid) fun _ => meas_val K measurable_id measurable_const

theorem meas_lau (hK : narrow K) (s : Side) : Measurable fun e => lau K e s := by
  let b : (Side → ℝ) → Steps := fun e => ((outS K (wd K e)).moved (pos e s)).withHeight (s.θ * chi (dual K))
  have hb : ∀ e, (b e).valid := fun e => N43_3Fin.valid_height (N47_2Fin.moved_valid outS_valid _) _
  have e1 : (fun e => lau K e s) = fun e => (b e).word (dual K) 0 0 := funext fun e => by
    rw [lau_eq, ← N43_4Fin.word_height (hb e) (dual K) s.θ]
    refine congrArg (fun b : Steps => b.word (dual K) 0 s.θ) ?_
    show _ = Steps.mk _ _
    have : ∀ b : Steps, b = Steps.mk (fun y => b.value y + s.θ * chi (dual K) + -(s.θ * chi (dual K))) b.changes := fun b => by
      cases b; simp
    exact this _
  rw [e1]
  refine meas_words' (dual_flow hK).1 hb fun y => ?_
  exact (meas_val K measurable_id (measurable_const.add (meas_pos s))).add_const _

/-- The pairs of depths and a field. -/
abbrev EG : Type := (Side → ℝ) × HField

theorem meas_nat (K : ℝ) (s : Side) : Measurable fun g : HField => nat K g s :=
  (N14_1.measurable_shift_c _).comp (N56_9Fin.meas_out _)

theorem meas_pre (hK : narrow K) (s : Side) : Measurable fun p : EG => pre K p.1 p.2 s := by
  refine N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk ((meas_lau hK s).comp measurable_fst)).prodMk ?_)
  exact N62_7Fin.meas_moveF.comp (((meas_nat K s).comp measurable_snd).prodMk ((meas_pos s).comp measurable_fst))

theorem meas_ft (s : Side) : Measurable fun e : Side → ℝ => ft e s := by
  have h1 : Measurable fun e : Side → ℝ => realPt (e s.opp) :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp (measurable_pi_apply _)
  exact N17_2Rev.continuous_exchange.measurable.comp h1

section Curves
variable {X : Type} [MeasurableSpace X] {F : X → Sph} {P : X → Curve} {x : X → ℝ}

theorem meas_two (c : Curve) (h1 : Measurable F) : Measurable fun e : X => (c, F e) := measurable_const.prodMk h1

theorem meas_first' (c : Curve) (h : Measurable fun e : X => (c, F e)) :
    Measurable ((fun z : Curve × Sph => z.1.firstTime {z.2}) ∘ fun e : X => (c, F e)) := N14_1.measurable_firstTime_point.comp h

theorem meas_first (c : Curve) (h1 : Measurable F) : Measurable fun e : X => c.firstTime {F e} := meas_first' c (meas_two c h1)

theorem meas_thr (c : Curve) (h1 : Measurable F) : Measurable fun e : X => c.through {F e} :=
  N51_3Fin.meas_part (f := fun _ => c) measurable_const (meas_first c h1)

theorem meas_mov' (h : Measurable fun p : X => (((x p : ℝ) : ℂ), P p)) :
    Measurable ((fun z : ℂ × Curve => z.2.map (translate z.1)) ∘ fun p : X => (((x p : ℝ) : ℂ), P p)) := N39_2Fin.measurable_map_tr.comp h

theorem meas_mov (hP : Measurable P) (hx : Measurable x) : Measurable fun p : X => (P p).map (translate ((x p : ℝ) : ℂ)) :=
  meas_mov' ((Complex.measurable_ofReal.comp hx).prodMk hP)

theorem meas_cas (h1 : Measurable F) (hP : Measurable P) : Measurable fun p : X => if F p ≠ pole then P p else Curve.const pole :=
  Measurable.ite (h1 (measurableSet_singleton pole)).compl hP measurable_const

end Curves

theorem meas_arc (hK : narrow K) (s : Side) : Measurable fun p : EG => arc K p.1 p.2 s :=
  meas_cas (F := fun p : EG => ft p.1 s) ((meas_ft s).comp measurable_fst) (meas_mov (meas_pre hK s) ((meas_pos s).comp measurable_fst))

theorem meas_olS (s : Side) : Measurable fun e : Side → ℝ => olS e s := meas_thr _ (meas_ft s)

/-- The boundary path, through the measurable join. -/
def outC (K : ℝ) (p : EG) (s : Side) : Curve := N1_1J.joinC (olS p.1 s, arc K p.1 p.2 s)

theorem meas_outC (hK : narrow K) (s : Side) : Measurable fun p : EG => outC K p s :=
  N1_1J.measurable_joinC.comp (((meas_olS s).comp measurable_fst).prodMk (meas_arc hK s))

theorem meas_chd (K : ℝ) : Measurable fun p : EG => chd K p.1 p.2 :=
  N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk ((meas_wd K).comp measurable_fst)).prodMk measurable_snd)

end IGBlueprint.Lib.N63_1Fin
