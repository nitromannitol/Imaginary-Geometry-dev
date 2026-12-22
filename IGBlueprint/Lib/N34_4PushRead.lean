import IGBlueprint.Lib.N34_4PullPlane

/-!
# Node 34.4: the pushed test and the drift as measurable functions of the chart

Both are read from the values of the lifted chart and from the argument at one point, without
inverting the chart: values of the lift are read along a grid, the pushed test is read by
mollification through the change of variables.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Classical
open TopologicalSpace (Opens)

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib N25_6 N29_8 SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal

/-- The point of the grid of mesh `1/(n+1)` below a point. -/
def gridPt (n : ℕ) (x : ℂ) : ℂ :=
  (((⌊x.re * (n + 1)⌋ : ℝ) / (n + 1) : ℝ) : ℂ) +
    (((⌊x.im * (n + 1)⌋ : ℝ) / (n + 1) : ℝ) : ℂ) * Complex.I

theorem tendsto_floor_div (a : ℝ) :
    Tendsto (fun n : ℕ => (⌊a * (n + 1)⌋ : ℝ) / (n + 1)) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 := Int.floor_le (a * (n + 1))
  have h2 := Int.lt_floor_add_one (a * (n + 1))
  have e : (⌊a * (n + 1)⌋ : ℝ) / (n + 1) - a = ((⌊a * (n + 1)⌋ : ℝ) - a * (n + 1)) / (n + 1) := by
    field_simp
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hn.le

theorem tendsto_gridPt (x : ℂ) : Tendsto (fun n => gridPt n x) atTop (𝓝 x) := by
  have h := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_floor_div x.re)).add
    (((Complex.continuous_ofReal.tendsto _).comp (tendsto_floor_div x.im)).mul_const Complex.I)
  rwa [Complex.re_add_im] at h

/-- The limit of the values along the grid. -/
def gridLim {D E : Type*} [TopologicalSpace E] [Nonempty E] (Φ : D → ℂ → E) (d : D) (x : ℂ) : E :=
  limUnder atTop fun n => Φ d (gridPt n x)

theorem measurable_gridLim {D E : Type*} [MeasurableSpace D] [TopologicalSpace E] [Nonempty E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Φ : D → ℂ → E} (hΦ : ∀ w, Measurable fun d => Φ d w) :
    StronglyMeasurable fun p : D × ℂ => gridLim Φ p.1 p.2 := by
  refine StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_
  let g : D × (ℤ × ℤ) → E := fun q => Φ q.1
    ((((q.2.1 : ℝ) / (n + 1) : ℝ) : ℂ) + (((q.2.2 : ℝ) / (n + 1) : ℝ) : ℂ) * Complex.I)
  have hg : Measurable g := measurable_from_prod_countable_left fun j => by
    show Measurable fun d => Φ d
      ((((j.1 : ℝ) / (n + 1) : ℝ) : ℂ) + (((j.2 : ℝ) / (n + 1) : ℝ) : ℂ) * Complex.I)
    exact hΦ _
  have hj : Measurable fun p : D × ℂ =>
      (p.1, (⌊p.2.re * (n + 1)⌋, ⌊p.2.im * (n + 1)⌋)) := by
    refine measurable_fst.prodMk (Measurable.prodMk ?_ ?_)
    · exact Int.measurable_floor.comp
        ((Complex.measurable_re.comp measurable_snd).mul_const _)
    · exact Int.measurable_floor.comp
        ((Complex.measurable_im.comp measurable_snd).mul_const _)
  exact hg.comp hj

theorem gridLim_eq {D E : Type*} [TopologicalSpace E] [Nonempty E] [T2Space E] {Φ : D → ℂ → E}
    {d : D} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn (Φ d) U) {x : ℂ} (hx : x ∈ U) :
    gridLim Φ d x = Φ d x :=
  ((hc.continuousAt (hU.mem_nhds hx)).tendsto.comp (tendsto_gridPt x)).limUnder_eq

/-- The turn read from the values of the lift is the argument, up to the turn at `(1,2)`. -/
theorem argRead_zero {l : Lens} (hv : l.valid) {z : ℂ} (hz : z ∈ H) :
    argRead l.liftMap 0 z = l.argument z - l.turn 1 2 := by
  have hturn := hv.2.2.2.2
  have hstep : ∀ n : ℕ, l.turn 1 2 + readTurn (pairRatio l.liftMap z n)
      = l.turn z (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
    intro n
    have hB : ContinuousOn (fun r => l.turn (lowPath z r) (highPath z n r)) (Icc 0 1) := by
      have h1 : Continuous fun r => (lowPath z r, highPath z n r) :=
        (continuous_lowPath z).prodMk (continuous_highPath z n)
      exact hturn.1.comp h1.continuousOn fun r _ =>
        ⟨lowPath_mem hz r, highPath_mem hz n r, lowPath_ne_highPath z n r⟩
    have h2 := readTurn_eq hB (V := pairRatio l.liftMap z n) fun r _ =>
      (hturn.2 _ (lowPath_mem hz r) _ (highPath_mem hz n r) (lowPath_ne_highPath z n r)).1
    have h0c : clamp 0 = 0 := clamp_eq ⟨le_rfl, zero_le_one⟩
    have h1c : clamp 1 = 1 := clamp_eq ⟨zero_le_one, le_rfl⟩
    have hl0 : lowPath z 0 = 1 := by simp [lowPath, h0c]
    have hh0 : highPath z n 0 = 2 := by
      rw [highPath, hl0, h0c]
      norm_num
    have hl1 : lowPath z 1 = z := by simp [lowPath, h1c]
    have hh1 : highPath z n 1 = z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      rw [highPath, hl1, h1c]
      norm_num
    rw [h2]
    simp only [hl0, hh0, hl1, hh1]
    ring
  have hseq : Tendsto (fun n : ℕ => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.const_add z
      rwa [Complex.ofReal_zero, add_zero] at h2
    · have h1 : z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = z := h
      have h2 : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by
        have h3 : z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = z + 0 := by rw [h1, add_zero]
        exact add_left_cancel h3
      have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact h4.ne' (Complex.ofReal_eq_zero.1 h2)
  have hfin := (tendsto_turn hv hz).comp hseq
  unfold argRead readTerminal
  refine Tendsto.limUnder_eq ?_
  refine (hfin.sub_const (l.turn 1 2)).congr fun n => ?_
  simp only [comp_apply]
  rw [← hstep n]
  ring

section Read

variable {D : Type} [MeasurableSpace D] (Φ : D → ℂ → ℂ) (a : D → ℝ)

/-- The turn read from the values, inside the half plane. -/
def turnF (d : D) (w : ℂ) : ℝ := if w ∈ H then argRead (Φ d) 0 w else 0

theorem measurable_turnF (hΦ : ∀ w, Measurable fun d => Φ d w) (w : ℂ) :
    Measurable fun d => turnF Φ d w := by
  unfold turnF
  by_cases hw : w ∈ H
  · simp only [if_pos hw]
    exact measurable_argRead (fun w _ => hΦ w) measurable_const hw
  · simp only [if_neg hw]
    exact measurable_const

/-- The drift read from the values of the lift and the argument at `i`. -/
def driftF (k : ℝ) (d : D) (w : ℂ) : ℝ :=
  (0 : ℝ) * (Seed.flow k 0 0).σ -
    ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (gridLim Φ d w).im -
    (Seed.flow k 0 0).b * (gridLim Φ d w).re -
    (Seed.flow k 0 0).σ * (a d + gridLim (turnF Φ) d w - turnF Φ d Complex.I)

/-- The integral of the drift against a test. -/
def driftRead (k : ℝ) (φ : HTest) (d : D) : ℝ := ∫ w, driftF Φ a k d w * φ w

theorem measurable_driftRead (hΦ : ∀ w, Measurable fun d => Φ d w) (ha : Measurable a)
    (k : ℝ) (φ : HTest) : Measurable (driftRead Φ a k φ) := by
  have h1 := (measurable_gridLim hΦ).measurable
  have h2 := (measurable_gridLim (measurable_turnF Φ hΦ)).measurable
  have h3 : Measurable fun p : D × ℂ => driftF Φ a k p.1 p.2 * φ p.2 := by
    refine Measurable.mul ?_ (φ.continuous.measurable.comp measurable_snd)
    unfold driftF
    refine ((measurable_const.sub (measurable_const.mul
      (Complex.measurable_im.comp h1))).sub (measurable_const.mul
      (Complex.measurable_re.comp h1))).sub (measurable_const.mul
      (((ha.comp measurable_fst).add h2).sub ?_))
    exact (measurable_turnF Φ hΦ Complex.I).comp measurable_fst
  exact (h3.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The bump of radius `1/(n+1)`. -/
def readBump (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have : (0 : ℝ) < n + 1 := by positivity
    linarith

/-- The pushed test at a point, read by mollification. -/
def pushRead (z : ℂ) (φ : HTest) (d : D) (y : ℂ) : ℝ :=
  limUnder atTop fun n =>
    ∫ w, (readBump n).normed volume (Complex.exp (gridLim Φ d w) + z - y) * φ w

theorem measurable_pushRead (hΦ : ∀ w, Measurable fun d => Φ d w) (z : ℂ) (φ : HTest) (y : ℂ) :
    Measurable fun d => pushRead Φ z φ d y := by
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  have h1 := (measurable_gridLim hΦ).measurable
  have h3 : Measurable fun p : D × ℂ =>
      (readBump n).normed volume (Complex.exp (gridLim Φ p.1 p.2) + z - y) * φ p.2 := by
    refine Measurable.mul ?_ (φ.continuous.measurable.comp measurable_snd)
    refine (ContDiffBump.continuous_normed (readBump n)).measurable.comp ?_
    exact ((Complex.continuous_exp.measurable.comp h1).add_const z).sub_const y
  exact h3.stronglyMeasurable.integral_prod_right' (ν := volume)

variable {Φ a} {d : D} {l : Lens}

theorem gridLim_lift (hv : l.valid) (hΦd : EqOn (Φ d) l.liftMap (closure H \ {0})) {w : ℂ}
    (hw : w ∈ H) : gridLim Φ d w = l.liftMap w := by
  have hsub : H ⊆ closure H \ {0} := fun x hx => by
    refine ⟨subset_closure hx, fun h => ?_⟩
    have h' : x = 0 := h
    have hx' : 0 < x.im := hx
    rw [h'] at hx'
    exact lt_irrefl _ hx'
  have hd : DifferentiableOn ℂ l.liftMap H := fun w hw =>
    (hv.1.2.2.2.2 w (mem_image_of_mem pt hw)
      (by exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  rw [gridLim_eq (U := H) hWin.isOpen (hd.continuousOn.congr (hΦd.mono hsub)) hw]
  exact hΦd (hsub hw)

theorem driftRead_eq (hv : l.valid) (hΦd : EqOn (Φ d) l.liftMap (closure H \ {0}))
    (had : a d = l.argument Complex.I) (k : ℝ) (φ : HTest) :
    driftRead Φ a k φ d = ∫ x, lensDrift l k x * φ x := by
  have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
  have ht : ∀ w ∈ H, turnF Φ d w = l.argument w - l.turn 1 2 := fun w hw => by
    rw [turnF, if_pos hw, argRead_congr hΦd _ hw, argRead_zero hv hw]
  have htc : ContinuousOn (turnF Φ d) H :=
    ((continuousOn_argument hv).sub continuousOn_const).congr ht
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ H
  · have e : driftF Φ a k d w = lensDrift l k w := by
      unfold driftF lensDrift
      rw [gridLim_lift hv hΦd hw, gridLim_eq (U := H) hWin.isOpen htc hw, ht w hw,
        ht _ hI, had]
      ring
    simp only [e]
  · have h0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)
    simp only [h0, mul_zero]

theorem pushRead_eq (hv : l.valid) (hΦd : EqOn (Φ d) l.liftMap (closure H \ {0})) (z : ℂ)
    (hinj : InjOn (fun u => Complex.exp u + z) (points l.dom)) (φ : HTest) (y : ℂ) :
    pushRead Φ z φ d y = confPushTest (lens_conformal hv z hinj) φ y := by
  set Ψ := confPushTest (lens_conformal hv z hinj) φ with hΨ
  have hn : ∀ n, (∫ w, (readBump n).normed volume (Complex.exp (gridLim Φ d w) + z - y) * φ w)
      = convolution ((readBump n).normed volume) Ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume y := by
    intro n
    have h1 : (∫ w, (readBump n).normed volume (Complex.exp (gridLim Φ d w) + z - y) * φ w)
        = ∫ w, (readBump n).normed volume ((l.project w + z) - y) * φ w := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ H
      · change _ = (readBump n).normed volume (Complex.exp (l.liftMap w) + z - y) * φ w
        simp only [gridLim_lift hv hΦd hw]
      · have h0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)
        simp only [h0, mul_zero]
    have h2 : (∫ x, (readBump n).normed volume (x - y) * Ψ x)
        = ∫ w, (readBump n).normed volume ((l.project w + z) - y) * φ w :=
      integral_mul_confPushTest (lens_conformal hv z hinj) φ
        (fun x => (readBump n).normed volume (x - y))
    rw [h1, ← h2, convolution_lsmul_swap]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (readBump n).normed volume (x - y) * Ψ x =
      (readBump n).normed volume (y - x) * Ψ x
    rw [← (readBump n).normed_neg (x - y), neg_sub]
  have hr : Tendsto (fun n => (readBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr Ψ.continuous y
  exact (ht.congr fun n => (hn n).symm).limUnder_eq

end Read

end IGBlueprint.Lib.N34_4
