import MoT.LevDriftDef
import MoT.SrfRad

/-!
# L2, part A: gluing at the first zero, for single paths

`glueP (w, y)` is the path `w` read backwards from its first zero, followed by `w 0 + y`; it is written with truncated subtraction as
`u ↦ w (T - u) + y (u - T)`, `T` the first zero of `w`, which is right if `y 0 = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L2

theorem toC_apply {f : ℝ≥0 → ℝ} (h : Continuous f) (t : ℝ≥0) : Lev.toC f t = f t := by
  simp [Lev.toC, h]

theorem measurable_evalP (t : ℝ≥0) : Measurable fun w : HalfPath => w t := ContinuousMap.measurable_eval t

/-- Gluing at the time `T`. -/
def glueT (q : ℝ≥0 × HalfPath × HalfPath) : HalfPath := ⟨fun u => q.2.1 (q.1 - u) + q.2.2 (u - q.1), by fun_prop⟩

theorem continuous_glueT : Continuous glueT := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ≥0 × HalfPath × HalfPath) × ℝ≥0 => p.1.2.1 (p.1.1 - p.2) + p.1.2.2 (p.2 - p.1.1)
  fun_prop

/-- Gluing at the first zero of the first path. -/
def glueP (p : HalfPath × HalfPath) : HalfPath := glueT (Lev.hitZero p.1, p.1, p.2)

theorem measurable_hitZero : Measurable fun w : HalfPath => Lev.hitZero w :=
  QuantumZipper.Williams.measurable_hitLevel_gen (f := fun (w : HalfPath) t => w t) (fun w => w.continuous) measurable_evalP 0

theorem measurable_lastVisit (b : ℝ) : Measurable fun w : HalfPath => Lev.lastVisit w b := by
  have h := QuantumZipper.Williams.measurable_lastPass (f := fun (w : HalfPath) t => w t - b)
    (fun w => w.continuous.sub continuous_const) (fun t => (measurable_evalP t).sub_const b)
  simpa only [QuantumZipper.Williams.lastPass, sub_eq_zero, Lev.lastVisit] using h

theorem measurable_glueP : Measurable glueP :=
  continuous_glueT.measurable.comp ((measurable_hitZero.comp measurable_fst).prodMk measurable_id)

/-- Reading backwards from a time. -/
def backT (q : ℝ≥0 × HalfPath) : HalfPath := ⟨fun u => q.2 (q.1 - u), by fun_prop⟩

/-- Reading forwards from a time, less a constant. -/
def fwdT (b : ℝ) (q : ℝ≥0 × HalfPath) : HalfPath := ⟨fun u => q.2 (q.1 + u) - b, by fun_prop⟩

/-- Stopping at a time. -/
def stopT (q : ℝ≥0 × HalfPath) : HalfPath := ⟨fun u => q.2 (min u q.1), by fun_prop⟩

theorem continuous_backT : Continuous backT := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ≥0 × HalfPath) × ℝ≥0 => p.1.2 (p.1.1 - p.2)
  fun_prop

theorem continuous_fwdT (b : ℝ) : Continuous (fwdT b) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ≥0 × HalfPath) × ℝ≥0 => p.1.2 (p.1.1 + p.2) - b
  fun_prop

theorem continuous_stopT : Continuous stopT := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ≥0 × HalfPath) × ℝ≥0 => p.1.2 (min p.2 p.1.1)
  fun_prop

/-- The map of the statement: last visit to `b`, path before it read backwards, path after it. -/
def splitP (b : ℝ) (x : HalfPath) : (ℝ≥0 × HalfPath) × HalfPath :=
  ((Lev.lastVisit x b, backT (Lev.lastVisit x b, x)), fwdT b (Lev.lastVisit x b, x))

theorem splitP_eq (b : ℝ) : splitP b = fun x : C(ℝ≥0, ℝ) =>
    ((Lev.lastVisit x b, Lev.toC fun u => x (Lev.lastVisit x b - u)), Lev.toC fun u => x (Lev.lastVisit x b + u) - b) := by
  funext x
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · ext u; exact (toC_apply (f := fun u => x (Lev.lastVisit x b - u)) (by fun_prop) u).symm
  · ext u; exact (toC_apply (f := fun u => x (Lev.lastVisit x b + u) - b) (by fun_prop) u).symm

theorem measurable_splitP (b : ℝ) : Measurable (splitP b) := by
  have h : Measurable fun x : HalfPath => (Lev.lastVisit x b, x) := (measurable_lastVisit b).prodMk measurable_id
  exact ((measurable_lastVisit b).prodMk (continuous_backT.measurable.comp h)).prodMk ((continuous_fwdT b).measurable.comp h)

/-- The map of `Lev.stoppedLaw`. -/
def stopP (x : HalfPath) : ℝ≥0 × HalfPath := (Lev.hitZero x, stopT (Lev.hitZero x, x))

theorem stopP_eq : stopP = fun x : C(ℝ≥0, ℝ) => (Lev.hitZero x, Lev.toC fun u => x (min u (Lev.hitZero x))) := by
  funext x
  refine Prod.ext rfl ?_
  ext u; exact (toC_apply (f := fun u => x (min u (Lev.hitZero x))) (by fun_prop) u).symm

theorem measurable_stopP : Measurable stopP :=
  measurable_hitZero.prodMk (continuous_stopT.measurable.comp (measurable_hitZero.prodMk measurable_id))

/-- **The last visit to `b` of the glued path is the gluing time.** -/
theorem isGreatest_glueP {b : ℝ} {w y : HalfPath} (hw : w 0 = b) (hy0 : y 0 = 0) (hy : ∀ u : ℝ≥0, 0 < u → 0 < y u) :
    IsGreatest {t | glueP (w, y) t = b} (Lev.hitZero w) := by
  constructor
  · show w (Lev.hitZero w - Lev.hitZero w) + y (Lev.hitZero w - Lev.hitZero w) = b
    simp [hw, hy0]
  · intro t ht
    by_contra h
    have h : Lev.hitZero w < t := not_le.1 h
    have ht : w (Lev.hitZero w - t) + y (t - Lev.hitZero w) = b := ht
    rw [tsub_eq_zero_of_le h.le, hw] at ht
    linarith [hy _ (tsub_pos_of_lt h)]

/-- The glued path gives back its two parts. -/
theorem splitP_glueP {b : ℝ} {w y : HalfPath} (hw : w 0 = b) (hy0 : y 0 = 0) (hy : ∀ u : ℝ≥0, 0 < u → 0 < y u) :
    splitP b (glueP (w, y)) = (stopP w, y) := by
  have hL : Lev.lastVisit (glueP (w, y)) b = Lev.hitZero w := (isGreatest_glueP hw hy0 hy).csSup_eq
  simp only [splitP, hL]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · ext u
    show w (Lev.hitZero w - (Lev.hitZero w - u)) + y (Lev.hitZero w - u - Lev.hitZero w) = w (min u (Lev.hitZero w))
    rw [tsub_eq_zero_of_le tsub_le_self, hy0, add_zero, tsub_tsub_eq_min, min_comm]
  · ext u
    show w (Lev.hitZero w - (Lev.hitZero w + u)) + y (Lev.hitZero w + u - Lev.hitZero w) - b = y u
    have h : Lev.hitZero w + u - Lev.hitZero w = u := add_tsub_cancel_left _ _
    rw [tsub_eq_zero_of_le le_self_add, hw, h]; ring

/-- The first zeros of the paths `x - d t` converge to that of `x`, as `d ↓ 0`. -/
theorem tendsto_hitZero {x : HalfPath} {X : ℕ → HalfPath} {d : ℕ → ℝ} (hX : ∀ n t, X n t = x t - d n * t) (hd : ∀ n, 0 ≤ d n)
    (hd0 : Tendsto d atTop (𝓝 0)) (hx : 0 < x 0) (hz : ∃ t, x t = 0) :
    Tendsto (fun n => Lev.hitZero (X n)) atTop (𝓝 (Lev.hitZero x)) := by
  have hT : x (Lev.hitZero x) = 0 := QuantumZipper.Williams.hitLevel_mem x.continuous hz
  have hpos : ∀ t < Lev.hitZero x, 0 < x t := by
    intro t ht
    by_contra h
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t) x.continuous.continuousOn ⟨not_lt.1 h, hx.le⟩
    exact absurd (csInf_le (OrderBot.bddBelow _) hs0 : Lev.hitZero x ≤ s) (not_le.2 (hs.2.trans_lt ht))
  have hzn : ∀ n, ∃ t ≤ Lev.hitZero x, X n t = 0 := by
    intro n
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ Lev.hitZero x) (X n).continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (X n (Lev.hitZero x)) (X n 0) from
        ⟨by rw [hX, hT, zero_sub, neg_nonpos]; exact mul_nonneg (hd n) (NNReal.coe_nonneg _), by rw [hX]; simpa using hx.le⟩)
    exact ⟨s, hs.2, hs0⟩
  rw [tendsto_order]
  constructor
  · intro s hs
    obtain ⟨m, hm, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) s)).exists_isMinOn ⟨0, left_mem_Icc.2 zero_le⟩
      x.continuous.continuousOn
    have hm0 : 0 < x m := hpos m (hm.2.trans_lt hs)
    have hlim : Tendsto (fun n => d n * s) atTop (𝓝 0) := by simpa using hd0.mul_const (s : ℝ)
    filter_upwards [hlim.eventually_lt_const hm0] with n hn
    by_contra h
    have h : Lev.hitZero (X n) ≤ s := not_lt.1 h
    obtain ⟨t, -, ht⟩ := hzn n
    have h0 : X n (Lev.hitZero (X n)) = 0 := QuantumZipper.Williams.hitLevel_mem (X n).continuous ⟨t, ht⟩
    rw [hX] at h0
    have h1 : x m ≤ x (Lev.hitZero (X n)) := hmin ⟨zero_le, h⟩
    have h2 : d n * (Lev.hitZero (X n) : ℝ) ≤ d n * s := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h) (hd n)
    linarith
  · intro s hs
    refine Eventually.of_forall fun n => ?_
    obtain ⟨t, ht, ht0⟩ := hzn n
    exact (csInf_le (OrderBot.bddBelow _) ht0 : Lev.hitZero (X n) ≤ t).trans_lt (ht.trans_lt hs)

end MoT.S04L2
