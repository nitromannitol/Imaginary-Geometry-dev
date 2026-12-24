import IGBlueprint.Lib.PrintedP8eStage
import IGBlueprint.Lib.N42_1PrefixRead
import IGBlueprint.Lib.N2_3Stage

/-!
# The stopped stage of a flow line is a Borel function of its stopped path and lifetime

The closed record of a stage at `σ ≤` lifetime has the trace `s - x`, where `s` is the path stopped
at `σ`. The driver is read off the trace, and the marks are read off the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1ClosedRead IGBlueprint.Lib.N42_1PrefixRead
open InteractingSLE.Exist.StagedLaw

/-- The times which increase to `l`, strictly below `l` if `l > 0`. -/
def below (l : ℝ≥0∞) (n : ℕ) : ℝ≥0 :=
  if l = ⊤ then n else l.toNNReal * ((n : ℝ≥0) / (n + 1))

theorem measurable_below (n : ℕ) : Measurable fun l : ℝ≥0∞ => below l n :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (ENNReal.measurable_toNNReal.mul_const _)

theorem min_below_lt {l : ℝ≥0∞} (hl : l ≠ 0) (t : ℝ≥0) (n : ℕ) :
    ((min t (below l n) : ℝ≥0) : ℝ≥0∞) < l := by
  by_cases h : l = ⊤
  · rw [h]
    exact ENNReal.coe_lt_top
  · have h0 : 0 < l.toNNReal := ENNReal.toNNReal_pos hl h
    have hlt : below l n < l.toNNReal := by
      rw [below, ite_eq_right h]
      refine mul_lt_of_lt_one_right h0 ?_
      rw [div_lt_one (by positivity)]
      exact lt_add_one _
    exact (ENNReal.coe_lt_coe.2 ((min_le_right _ _).trans_lt hlt)).trans_eq
      (ENNReal.coe_toNNReal h)

theorem tendsto_below (l : ℝ≥0∞) (t : ℝ≥0) :
    Tendsto (fun n => min t (below l n)) atTop (𝓝 (min (t : ℝ≥0∞) l).toNNReal) := by
  by_cases h : l = ⊤
  · have e : (min (t : ℝ≥0∞) l).toNNReal = t := by simp [h]
    rw [e]
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [below, ite_eq_left h, min_eq_left (hN.trans (by exact_mod_cast hn))]
  · have e : (min (t : ℝ≥0∞) l).toNNReal = min t l.toNNReal := by
      conv_lhs => rw [← ENNReal.coe_toNNReal h, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
    rw [e]
    have hb : Tendsto (fun n => below l n) atTop (𝓝 l.toNNReal) := by
      simp only [below, ite_eq_right h]
      simpa using (tendsto_natCast_div_add_atTop (1 : ℝ≥0)).const_mul l.toNNReal
    exact tendsto_const_nhds.min hb

/-- The driver of the stopped stage, read off the stopped path. -/
def dRaw (x : ℝ) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) (t : ℝ≥0) : ℝ :=
  if o.2 = 0 then 0 else
    liminf (fun n => Lib.N4_1Stage.driverOf (o.2, fun s => o.1 s - x) (min t (below o.2 n))) atTop

def dReg (x : ℝ) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) : ℝ≥0 → ℝ := StageLaw.reg (dRaw x o)

def dReal (x : ℝ) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) (s : ℝ) : ℝ := dReg x o s.toNNReal - dReg x o 0

/-- The force points of the stopped stage, read off the driver. -/
def vRaw (w : Word) (x : ℝ) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) : Side → ℕ → ℝ≥0 → ℝ
  | .left, i, t => if h : i < w.left.length then
      liminf (fun n => dReal x o (min t (below o.2 n)) +
        markPosL (dReal x o) (min t (below o.2 n)) (w.xL ⟨i, h⟩)) atTop else 0
  | .right, i, t => if h : i < w.right.length then
      liminf (fun n => dReal x o (min t (below o.2 n)) +
        markPos (dReal x o) (min t (below o.2 n)) (w.xR ⟨i, h⟩)) atTop else 0

/-- The data of the stopped stage as a function of the stopped path and lifetime. -/
def pathData (w : Word) (x : ℝ) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) : PrefixData :=
  (dRaw x o, vRaw w x o, fun t => o.1 t - x, o.2)

def pathStage (w : Word) (x : ℝ) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) : Stage := stageOfPrefix (pathData w x o)

theorem measurable_dRaw (x : ℝ) (t : ℝ≥0) :
    Measurable fun o : (ℝ≥0 → ℂ) × ℝ≥0∞ => dRaw x o t := by
  refine Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
    (Measurable.liminf fun n => ?_)
  have hp : Measurable fun o : (ℝ≥0 → ℂ) × ℝ≥0∞ => (o.2, fun s => o.1 s - (x : ℂ)) :=
    measurable_snd.prodMk (measurable_pi_iff.2 fun s =>
      ((measurable_pi_apply s).comp measurable_fst).sub_const _)
  have hu : Measurable fun o : (ℝ≥0 → ℂ) × ℝ≥0∞ => min t (below o.2 n) :=
    measurable_const.min ((measurable_below n).comp measurable_snd)
  unfold Lib.N4_1Stage.driverOf
  exact InteractingSLE.Sec2.Assembly.measurable_dec.comp
    ((measurable_snd.comp (InteractingSLE.Exist.Staged.measurable_dInv.comp
      (InteractingSLE.Exist.Staged.measurable_outCode.comp hp))).prodMk hu)

theorem continuous_dReal (x : ℝ) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) : Continuous (dReal x o) :=
  ((StageLaw.continuous_reg _).comp continuous_real_toNNReal).sub continuous_const

theorem dReal_zero (x : ℝ) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) : dReal x o 0 = 0 := by simp [dReal]

theorem measurable_dReal (x s : ℝ) :
    Measurable fun o : (ℝ≥0 → ℂ) × ℝ≥0∞ => dReal x o s := by
  have h (u : ℝ≥0) : Measurable fun o => dReg x o u :=
    (measurable_pi_apply u).comp (StageLaw.measurable_reg (measurable_dRaw x))
  exact (h _).sub (h _)

theorem measurable_pathStage (w : Word) (x : ℝ) : Measurable (pathStage w x) := by
  refine measurable_stageOfPrefix.comp ?_
  have hd (s : ℝ) : Measurable fun o => dReal x o s := measurable_dReal x s
  have hm (t : ℝ≥0) (n : ℕ) : Measurable fun o : (ℝ≥0 → ℂ) × ℝ≥0∞ =>
      ((min t (below o.2 n) : ℝ≥0) : ℝ) :=
    (measurable_const.min ((measurable_below n).comp measurable_snd)).coe_nnreal_real
  have hdm (t : ℝ≥0) (n : ℕ) : Measurable fun o : (ℝ≥0 → ℂ) × ℝ≥0∞ =>
      dReal x o (min t (below o.2 n)) := by
    have h : Measurable (Function.uncurry fun (u : ℝ≥0) o => dReg x o u) :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (u : ℝ≥0) (o : (ℝ≥0 → ℂ) × ℝ≥0∞) => dReg x o u)
        (fun _ => StageLaw.continuous_reg _) (fun u => (measurable_pi_apply u).comp
          (StageLaw.measurable_reg (measurable_dRaw x)))
    have h1 : Measurable fun o : (ℝ≥0 → ℂ) × ℝ≥0∞ => dReg x o (min t (below o.2 n)) :=
      h.comp ((measurable_const.min ((measurable_below n).comp measurable_snd)).prodMk measurable_id)
    have h0 : Measurable fun o => dReg x o 0 :=
      (measurable_pi_apply 0).comp (StageLaw.measurable_reg (measurable_dRaw x))
    have e : (fun o => dReal x o (min t (below o.2 n))) =
        fun o => dReg x o (min t (below o.2 n)) - dReg x o 0 := by
      funext o
      rw [dReal, ← NNReal.coe_min, Real.toNNReal_coe]
    rw [e]
    exact h1.sub h0
  refine (measurable_pi_iff.2 (measurable_dRaw x)).prodMk (Measurable.prodMk ?_
    ((measurable_pi_iff.2 fun t => ((measurable_pi_apply t).comp measurable_fst).sub_const _).prodMk
      measurable_snd))
  refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => ?_
  cases s
  · change Measurable fun o => dite (i < w.left.length) _ _
    split_ifs with h
    · refine Measurable.liminf fun n => (hdm t n).add ?_
      exact measurable_markPosL (continuous_dReal x) hd (dReal_zero x) (hm t n)
        (fun _ => NNReal.coe_nonneg _) measurable_const
    · exact measurable_const
  · change Measurable fun o => dite (i < w.right.length) _ _
    split_ifs with h
    · refine Measurable.liminf fun n => (hdm t n).add ?_
      exact measurable_markPos (continuous_dReal x) hd (dReal_zero x) (hm t n)
        (fun _ => NNReal.coe_nonneg _) measurable_const
    · exact measurable_const

end IGBlueprint.PrintedIV.Segment
