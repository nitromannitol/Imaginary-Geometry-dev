import IGBlueprint.Lib.N72_0FinSam
import IGBlueprint.Lib.N46_3FinPak
import IGBlueprint.Lib.N53_4FinVal

/-!
# Node 72.0: the chart of the past, as a chart of rays

`dat U s F m`: the datum (`Loc.Dat`) of a normalized chart `F` of `U`. `dat_good`: it is good. `dat_image`: when the field of the disk is the
reading of `-H` in this chart (as in 34.2), then the image of minus the field of the disk is `H` in `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Vis

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N72_0Fin.Cov (Twist cor)
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N34_5Fin (chart_diff chart_inj chart_val)

variable {p : Seed} {U : Window} {s : ℝ} {F : SphereMap} {m : ℂ → ℝ}

/-- The inverse chart. -/
def iv (F : SphereMap) : ℂ → ℂ := Function.invFunOn (localCoord F) D

/-- The term of the reading of 34.2, in the constants of the seed of the rays. -/
def tm (p : Seed) (F : SphereMap) (s : ℝ) (u : ℂ) : ℝ :=
  p.A * (logRatio D (localCoord F) (-s) u).im + p.b * (logRatio D (localCoord F) (-s) u).re + p.σ * (logDeriv D (localCoord F) (-s) u).im

/-- The datum of a chart. -/
def dat (U : Window) (s : ℝ) (F : SphereMap) (m : ℂ → ℝ) : Dat :=
  ⟨U, localCoord F, iv F, fun w => -(logDeriv D (localCoord F) (-s) (iv F w)).im, logRatio D (localCoord F) (-s), m⟩

/-- The two logarithms of a chart. -/
theorem logs (h : normalizedDisk U s F) :
    (DifferentiableOn ℂ (logRatio D (localCoord F) (-s)) D ∧ logRatio D (localCoord F) (-s) 0 = ((-s : ℝ) : ℂ) ∧
      ∀ z ∈ D, z * Complex.exp (logRatio D (localCoord F) (-s) z) = localCoord F z) ∧
    (DifferentiableOn ℂ (logDeriv D (localCoord F) (-s)) D ∧ logDeriv D (localCoord F) (-s) 0 = ((-s : ℝ) : ℂ) ∧
      ∀ z ∈ D, Complex.exp (logDeriv D (localCoord F) (-s) z) = deriv (localCoord F) z) := by
  have hB : IsOpen D := Metric.isOpen_ball
  have h00 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hd := chart_diff h
  have hF0 : localCoord F 0 = 0 := congrArg value h.2.1
  have h0 : deriv (localCoord F) 0 = Complex.exp ((-s : ℝ) : ℂ) := h.2.2.trans (Complex.ofReal_exp _)
  have hne : ∀ w ∈ D, deriv (localCoord F) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn hB hd (chart_inj h) hw
  have hq : DifferentiableOn ℂ (fun z => if z = 0 then deriv (localCoord F) 0 else localCoord F z / z) D := by
    have h1 : DifferentiableOn ℂ (dslope (localCoord F) 0) D := (Complex.differentiableOn_dslope (hB.mem_nhds h00)).2 hd
    refine h1.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, dslope_same]
    · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, hF0, sub_zero, sub_zero]
  have h1 := N21_1Pair.logAt_disk_spec (v := ((-s : ℝ) : ℂ)) hq (fun w hw => (by
    by_cases hz : w = 0
    · simp only [hz, ite_eq_left]; exact hne 0 h00
    · simp only [hz, ite_eq_right, not_false_eq_true]
      exact div_ne_zero (fun e => hz (chart_inj h hw h00 (e.trans hF0.symm))) hz)) (by simpa using h0)
  have h2 := N21_1Pair.logAt_disk_spec (hd.deriv hB) hne h0
  refine ⟨⟨h1.1, h1.2.1, fun z hz => ?_⟩, h2⟩
  have h3 := h1.2.2 z hz
  show z * Complex.exp (logAt D _ 0 _ z) = _
  rw [h3]
  by_cases hz0 : z = 0
  · rw [hz0, zero_mul, hF0]
  · rw [ite_eq_right hz0, mul_div_cancel₀ _ hz0]

theorem bij (h : normalizedDisk U s F) : BijOn (localCoord F) D (points U) := (N46_3Fin.chart_conf h).2

theorem ivs (h : normalizedDisk U s F) : InvOn (iv F) (localCoord F) D (points U) :=
  ⟨fun _ hz => (bij h).injOn ((bij h).surjOn.mapsTo_invFunOn ((bij h).mapsTo hz)) hz ((bij h).surjOn.rightInvOn_invFunOn ((bij h).mapsTo hz)),
    (bij h).surjOn.rightInvOn_invFunOn⟩

theorem iv_maps (h : normalizedDisk U s F) : MapsTo (iv F) (points U) D := (bij h).surjOn.mapsTo_invFunOn

theorem iv_diff (h : normalizedDisk U s F) : DifferentiableOn ℂ (iv F) (points U) :=
  (InteractingSLE.isConformalBijection_invFunOn Metric.isOpen_ball (N46_3Fin.chart_conf h)).1

theorem iv_deriv (h : normalizedDisk U s F) {w : ℂ} (hw : w ∈ points U) : deriv (iv F) w * deriv (localCoord F) (iv F w) = 1 := by
  have h1 : (localCoord F ∘ iv F) =ᶠ[𝓝 w] id := eventuallyEq_of_mem (U.isOpen.mem_nhds hw) fun z hz => (ivs h).2 hz
  have h2 := h1.deriv_eq
  rw [deriv_id, deriv_comp w ((chart_diff h).differentiableAt (Metric.isOpen_ball.mem_nhds (iv_maps h hw)))
    ((iv_diff h).differentiableAt (U.isOpen.mem_nhds hw))] at h2
  rw [mul_comm]; exact h2

theorem pD : points dWin = D := N40_2Rep.points_dWin

theorem dat_ch (h : normalizedDisk U s F) : Ch (points dWin) (points U) (localCoord F) (iv F) (fun w => -(logDeriv D (localCoord F) (-s) (iv F w)).im) := by
  obtain ⟨-, l1, l2, l3⟩ := logs h
  rw [pD]
  refine ⟨⟨id, differentiableOn_id, bijOn_id _⟩, ⟨_, chart_diff h, bij h⟩, Metric.mem_ball_self one_pos, congrArg value h.2.1, chart_diff h, bij h, ivs h,
    (Complex.continuous_im.comp_continuousOn (l1.continuousOn.comp (iv_diff h).continuousOn (iv_maps h))).neg, fun w hw => ?_⟩
  have h2 : deriv (iv F) w = Complex.exp (-logDeriv D (localCoord F) (-s) (iv F w)) := by
    rw [Complex.exp_neg, l3 _ (iv_maps h hw)]
    exact eq_inv_of_mul_eq_one_left (iv_deriv h hw)
  rw [h2, ← Complex.neg_im]
  exact N21_2Fin.argOf_exp_im_copy _

theorem dat_good (h : normalizedDisk U s F) (hm : properData dWin m) : (dat U s F m).Good dWin := by
  obtain ⟨⟨k1, k2, k3⟩, l1, l2, l3⟩ := logs h
  refine ⟨dat_ch h, ⟨by rw [pD]; exact k1, by rw [pD]; exact k3, ?_⟩, hm⟩
  show (logRatio D (localCoord F) (-s) 0).im = - -(logDeriv D (localCoord F) (-s) (iv F 0)).im
  have h0 : iv F 0 = 0 := by
    have := (ivs h).1 (show (0 : ℂ) ∈ D from Metric.mem_ball_self one_pos)
    rwa [show localCoord F 0 = 0 from congrArg value h.2.1] at this
  rw [h0, k2, l2, Complex.ofReal_im]; simp

/-- **The field of the plane from the field of the disk.** -/
theorem dat_image (h : normalizedDisk U s F) (H : PlaneField) :
    (dat U s F m).image p (-(pullAdd dWin (localCoord F) (tm p F s) (-H))) = restrictField U H := by
  obtain ⟨⟨k1, k2, k3⟩, l1, l2, l3⟩ := logs h
  have hc : ContinuousOn (tm p F s) D :=
    ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn k1.continuousOn)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn k1.continuousOn))).add
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn))
  have hc' : ContinuousOn (fun z => -tm p F s z) (points dWin) := by rw [pD]; exact hc.neg
  have d1 : DifferentiableOn ℂ (localCoord F) (points dWin) := by rw [pD]; exact chart_diff h
  have i1 : InjOn (localCoord F) (points dWin) := by rw [pD]; exact chart_inj h
  have g1 : MapsTo (iv F) (points U) (points dWin) := by rw [pD]; exact iv_maps h
  have g2 : InjOn (iv F) (points U) := fun z hz w hw e => by rw [← (ivs h).2 hz, ← (ivs h).2 hw, e]
  rw [N34_5FinDsk.pull_neg d1 i1 (fun _ _ => mem_univ _) (by rw [pD]; exact hc), neg_neg]
  have hcor : ContinuousOn (fun z => -1 * cor p (fun w => -(logDeriv D (localCoord F) (-s) (iv F w)).im) (logRatio D (localCoord F) (-s)) (iv F) z) (points U) := by
    have c1 := k1.continuousOn.comp (iv_diff h).continuousOn (iv_maps h)
    have c2 := l1.continuousOn.comp (iv_diff h).continuousOn (iv_maps h)
    exact continuousOn_const.mul (((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c2).neg).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1))).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1)))
  show pullAdd U (iv F) (fun z => -1 * cor p (fun w => -(logDeriv D (localCoord F) (-s) (iv F w)).im) (logRatio D (localCoord F) (-s)) (iv F) z) (pullAdd dWin (localCoord F) (fun z => -tm p F s z) H) = _
  rw [N4_6FieldCompose.pullAdd_comp d1 i1 (fun _ _ => mem_univ _) hc' (iv_diff h) g2 g1 hcor, ← N21_2.pullAdd_id_restrict le_top]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w hw => (ivs h).2 hw) fun w hw => ?_
  show -tm p F s (iv F w) + -1 * (p.σ * -(logDeriv D (localCoord F) (-s) (iv F w)).im - p.A * (logRatio D (localCoord F) (-s) (iv F w)).im -
    p.b * (logRatio D (localCoord F) (-s) (iv F w)).re) = 0
  unfold tm; ring

end IGBlueprint.Lib.N72_0Fin.Vis
