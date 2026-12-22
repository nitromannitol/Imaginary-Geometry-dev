import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N6_4FieldMob
import IGBlueprint.Lib.N27_4_TipPairs

/-!
# Node 27.4: the slope of a chart along a vertical ray from a real tip

If the chart, centred at the tip and scaled, stays within a bounded distance of the identity, the
argument of its divided difference between the tip and a high point is at most a quarter turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem vertical_slope {K : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {x a Y C : ℝ} (ha : 0 < a) (hY : 0 < Y) (hYC : 8 * C + 1 ≤ Y)
    (hH : H ⊆ K) (hx : (x : ℂ) ∈ K)
    (hf : ContinuousOn f K) (hd : DifferentiableOn ℂ f H) (hp : PairLift K f L)
    (hc : ContinuousOn (Function.uncurry L) {p | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)})
    (harg : ∀ z ∈ H, ∀ w ∈ H, ArgOf (L z w) (N4_2.dd f z w))
    (hb : ∀ z ∈ H, ‖(f ((x : ℂ) + z) - f x) / (a : ℂ) - z‖ ≤ C)
    (hα : let Z := (x : ℂ) + (Y : ℂ) * Complex.I
          |L Z Z| ≤ Real.pi) :
    |L x ((x : ℂ) + (Y : ℂ) * Complex.I)| ≤ Real.pi / 2 := by
  have ho : IsOpen H := QuantumZipper.isOpen_H
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hray : ∀ r : ℝ, 0 < r → (r : ℂ) * Complex.I ∈ H := fun r hr => by
    show 0 < ((r : ℂ) * Complex.I).im
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    exact hr
  have hsh : ∀ z ∈ H, (x : ℂ) + z ∈ H := fun z hz => by
    show 0 < ((x : ℂ) + z).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    exact hz
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb _ (hray 1 one_pos))
  let Q : ℂ → ℂ := fun z => (f ((x : ℂ) + z) - f x) / (a : ℂ)
  have hder : ∀ u ∈ H, HasDerivAt Q (deriv f ((x : ℂ) + u) / (a : ℂ)) u := fun u hu =>
    ((HasDerivAt.comp_const_add (x : ℂ) u
      (hd.differentiableAt (ho.mem_nhds (hsh u hu))).hasDerivAt).sub_const (f x)).div_const (a : ℂ)
  have hQd : DifferentiableOn ℂ Q H := fun u hu =>
    (hder u hu).differentiableAt.differentiableWithinAt
  have hQ0 : ‖Q 0‖ ≤ C := by
    have h : Q 0 = 0 := by
      show (f ((x : ℂ) + 0) - f x) / (a : ℂ) = 0
      rw [add_zero, sub_self, zero_div]
    rw [h, norm_zero]
    exact hC
  let U : ℂ := (x : ℂ) + (Y : ℂ) * Complex.I
  let w : ℝ → ℂ := fun r => (x : ℂ) + (r : ℂ) * Complex.I
  have hU : U ∈ H := hsh _ (hray Y hY)
  have hwH : ∀ r : ℝ, 0 < r → w r ∈ H := fun r hr => hsh _ (hray r hr)
  have hw0 : w 0 = (x : ℂ) := by
    show (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (x : ℂ)
    rw [Complex.ofReal_zero, zero_mul, add_zero]
  have hwK : ∀ r ∈ Icc (0 : ℝ) Y, w r ∈ K := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, hw0]; exact hx
    · exact hH (hwH r h)
  have hinj : ∀ r : ℝ, r ≠ Y → (Y : ℂ) * Complex.I ≠ (r : ℂ) * Complex.I := fun r h h' =>
    h (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h')).symm
  have hdd : ∀ r : ℝ, N4_2.dd Q ((Y : ℂ) * Complex.I) ((r : ℂ) * Complex.I) =
      N4_2.dd f U (w r) / (a : ℂ) := fun r => by
    by_cases he : r = Y
    · rw [he]
      show N4_2.dd Q ((Y : ℂ) * Complex.I) ((Y : ℂ) * Complex.I) = N4_2.dd f U U / (a : ℂ)
      rw [N27_4LandingAngle.dd_self, N27_4LandingAngle.dd_self]
      exact (hder _ (hray Y hY)).deriv
    · have h1 := hinj r he
      have h2 : U ≠ w r := fun h => h1 (add_left_cancel h)
      rw [N27_4LandingAngle.dd_of_ne h1, N27_4LandingAngle.dd_of_ne h2]
      show ((f U - f x) / (a : ℂ) - (f (w r) - f x) / (a : ℂ)) /
        ((Y : ℂ) * Complex.I - (r : ℂ) * Complex.I) =
        (f U - f (w r)) / (((x : ℂ) + (Y : ℂ) * Complex.I) - ((x : ℂ) + (r : ℂ) * Complex.I)) / (a : ℂ)
      rw [add_sub_add_left_eq_sub, ← sub_div, sub_sub_sub_cancel_right, div_right_comm]
  have hhalf : ∀ r ∈ Icc (0 : ℝ) Y, 0 < (N4_2.dd f U (w r) / (a : ℂ)).re ∧
      |(N4_2.dd f U (w r) / (a : ℂ)).arg| ≤ Real.pi / 2 := fun r hr => by
    rw [← hdd r]
    exact N27_4LandingAngle.abs_arg_le_half (N27_4LandingAngle.dd_near_one hQd hb hQ0 hYC hr)
  have hwc : Continuous w := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hmem : ∀ r ∈ Icc (0 : ℝ) Y,
      (U, w r) ∈ {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)} := fun r hr =>
    ⟨hH hU, hwK r hr, fun _ => hU⟩
  have c1 : ContinuousOn (fun r => L U (w r)) (Icc 0 Y) :=
    hc.comp (f := fun r : ℝ => (U, w r)) (continuousOn_const.prodMk hwc.continuousOn) hmem
  have c2 : ContinuousOn (fun r => (N4_2.dd f U (w r) / (a : ℂ)).arg) (Icc 0 Y) := by
    have h1 : ContinuousOn (fun r => N4_2.dd f U (w r) / (a : ℂ)) (Icc 0 Y) :=
      ((continuousOn_dd_tips hf hd).comp (f := fun r : ℝ => (U, w r))
        (continuousOn_const.prodMk hwc.continuousOn) hmem).div_const _
    intro r hr
    exact ContinuousAt.comp_continuousWithinAt (f := fun r => N4_2.dd f U (w r) / (a : ℂ))
      (g := Complex.arg)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hhalf r hr).1))) (h1 r hr)
  have a1 : ∀ r ∈ Icc (0 : ℝ) Y, ArgOf (L U (w r)) (N4_2.dd f U (w r) / (a : ℂ)) := fun r hr => by
    have h1 : ArgOf (L U (w r)) (N4_2.dd f U (w r)) := by
      rcases hr.1.eq_or_lt with h | h
      · have hne : U ≠ w r := fun h' =>
          hinj r (fun hrY => hY.ne (h.trans hrY)) (add_left_cancel h')
        rw [N27_4LandingAngle.dd_of_ne' hne]
        exact (hp.2 U (hH hU) (w r) (hwK r hr) hne).1
      · exact harg U hU (w r) (hwH r h)
    have h2 := N27_4LandingAngle.argOf_div h1 (N27_4LandingAngle.argOf_pos ha)
    rw [sub_zero] at h2
    exact h2
  have a2 : ∀ r ∈ Icc (0 : ℝ) Y, ArgOf (N4_2.dd f U (w r) / (a : ℂ)).arg
      (N4_2.dd f U (w r) / (a : ℂ)) := fun r hr => (a1 r hr).1 |> N6_4.argOf_arg
  have hYm : Y ∈ Icc (0 : ℝ) Y := right_mem_Icc.2 hY.le
  have hend : L U (w Y) = (N4_2.dd f U (w Y) / (a : ℂ)).arg := by
    refine N27_4LandingAngle.argOf_eq_of_abs (a1 Y hYm) (a2 Y hYm) ?_
    have h1 : |L U (w Y)| ≤ Real.pi := hα
    have h2 := (hhalf Y hYm).2
    rw [abs_le] at h1 h2
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) Y := left_mem_Icc.2 hY.le
  have h0 : L U (w 0) = (N4_2.dd f U (w 0) / (a : ℂ)).arg :=
    N5_3LiftBase.arg_lifts_eqOn isPreconnected_Icc (f := fun r => N4_2.dd f U (w r) / (a : ℂ))
      c1 c2 a1 a2 hYm hend h0m
  have hxU : (x : ℂ) ≠ U := fun h => by
    have h1 : 0 < U.im := hU
    rw [← h, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  have hfin : L x U = (N4_2.dd f U (w 0) / (a : ℂ)).arg := by
    rw [(hp.2 x hx U (hH hU) hxU).2, ← h0, hw0]
  show |L x U| ≤ Real.pi / 2
  rw [hfin]
  exact (hhalf 0 h0m).2

end IGBlueprint.Lib.N27_4
