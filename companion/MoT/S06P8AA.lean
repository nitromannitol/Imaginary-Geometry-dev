import MoT.S06O3
import MoT.S06O2X
import MoT.SrfGroup

/-!
# 6.P8a, part A: the radial part of a field in the strip chart

* `mode_rad`: the mode `0` of `radField γ X Y` on the strip is `X`, if the lateral field `Y` has mode `0` equal to zero;
* `slide_rad`: the field seen from the section `x = T` is the field with the path and the lateral field seen from there;
* `measurable_rad`: the field on the strip is a Borel function of the path and the lateral field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8A

open Anc6

/-- The mass of the cutoff tends to one. -/
theorem cut_mass : Tendsto (fun l => ∫ y in Ioo 0 π, S06O2.chi l y * S06O2.wave 0 y) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 π)) (F := fun l y => S06O2.chi l y * S06O2.wave 0 y)
    (f := fun y => S06O2.wave 0 y) (fun _ => (1 : ℝ)) (fun l => (S06O2.cont_cut 0 l).aestronglyMeasurable) (integrable_const _)
    (fun l => ae_of_all _ fun y => by simpa using S06O2.abs_cut_le 0 l y) ?_
  · have e : ∫ y in Ioo 0 π, S06O2.wave 0 y = 1 := by
      simp [S06O2.wave, Real.pi_pos.le, Real.pi_ne_zero]
    rwa [e] at h
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    refine tendsto_const_nhds.congr' ?_
    have hp : 0 < min y (π - y) := lt_min hy.1 (by linarith [hy.2])
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1 : ℝ) / 2 < 1)
    filter_upwards [eventually_ge_atTop N] with l hl
    have h1 : ((1 : ℝ) / 2) ^ l < min y (π - y) := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl).trans_lt hN
    rw [S06O2.chi_one l (h1.le.trans (min_le_left _ _)) (by linarith [min_le_right y (π - y)]), one_mul]

/-- A continuous function of `x` is its own mode `0`. -/
theorem isMode_radial {X : ℝ → ℝ} (hX : Continuous X) : IsMode 0 (regular quantumStrip fun z => X z.re) X := by
  refine ⟨hX, fun ψ hψ hc => ?_⟩
  have hor : S06O2.Hor ψ := ⟨hψ, hc⟩
  obtain ⟨R, hR, hz⟩ := hor.exists_bound
  let X' : ℝ → ℝ := fun x => X (max (-R) (min R x))
  have hX' : Continuous X' := hX.comp (continuous_const.max (continuous_const.min continuous_id))
  have heq : ∀ x, X x * ψ x = X' x * ψ x := fun x => by
    by_cases h : R < |x|
    · rw [hz x h, mul_zero, mul_zero]
    · have h2 := abs_le.1 (not_lt.1 h)
      simp only [X', min_eq_right h2.2, max_eq_right h2.1]
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, |X' x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hX.continuousOn
    exact ⟨M, fun x => hM _ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hok : S06O2.MeanOK (fun z => X' z.re) M :=
    ⟨(hX'.comp Complex.continuous_re).continuousOn, hM0, fun t y hy => (hM t).trans <| by
      have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
      have h2 : (1 : ℝ) ≤ S06O2.dep y ^ (-(1 / 4) : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (S06O2.dep_pos hy) (S06O2.dep_le_one y) (by norm_num)
      calc M = M * 1 * 1 := by ring
        _ ≤ M * (1 + |t|) ^ 3 * S06O2.dep y ^ (-(1 / 4) : ℝ) := by gcongr⟩
  have key : ∀ l, (regular quantumStrip fun z => X z.re) (asTest quantumStrip (modeTest 0 l ψ)) =
      (∫ x, X x * ψ x) * ∫ y in Ioo 0 π, S06O2.chi l y * S06O2.wave 0 y := fun l => by
    rw [← S06O3.test_eq]
    have hv := S06O2.ver_chi l 0
    have e1 : (regular quantumStrip fun z => X z.re) (S06O2.bandTest 0 l ψ) = (regular quantumStrip fun z => X' z.re) (S06O2.bandTest 0 l ψ) := by
      rw [S06O2.regular_eval (m := fun z => X z.re) (hX.comp Complex.continuous_re).continuousOn,
        S06O2.regular_eval (m := fun z => X' z.re) (hX'.comp Complex.continuous_re).continuousOn]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show X z.re * S06O2.prodTest ψ _ z = X' z.re * S06O2.prodTest ψ _ z
      rw [S06O2.prodTest_apply hor hv, ← mul_assoc, ← mul_assoc, heq]; ring
    rw [e1]
    show (regular quantumStrip fun z => X' z.re) (S06O2.prodTest ψ fun y => S06O2.chi l y * S06O2.wave 0 y) = _
    rw [hok.regular_prodTest hor hv, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show ψ t * S06O2.vert _ _ t = X t * ψ t * _
    rw [heq]
    unfold S06O2.vert
    simp only [S06O2.pt2]
    rw [integral_mul_const]; ring
  simp only [key]
  simpa using cut_mass.const_mul (∫ x, X x * ψ x)

/-- The lateral field is good: it has modes, and the mode `0` vanishes. -/
def GoodLat (Y : HField) : Prop :=
  S06O2.ModeGood (S03F1.comp quantumStrip Complex.exp Y) ∧ S06O2.mode 0 (S03F1.comp quantumStrip Complex.exp Y) = 0

/-- The mode `0` of a field with the radial path `X` is `X`. -/
theorem mode_rad (γ : ℝ) {X : ℝ → ℝ} (hX : S06O2.GoodPath X) {Y : HField} (hY : GoodLat Y) :
    S06O2.ModeGood (toStrip γ (radField γ X Y)) ∧ S06O2.mode 0 (toStrip γ (radField γ X Y)) = X := by
  have e : toStrip γ (radField γ X Y) = S03F1.comp quantumStrip Complex.exp Y + regular quantumStrip fun z => X z.re :=
    S06O2.chg_radField hX.1 γ Y
  rw [e]
  refine ⟨hY.1.add hX.modeGood, funext fun x => ?_⟩
  rw [S06O2.mode_add (hY.1.tame 0) (hX.modeGood.tame 0) x, hY.2, ← S06O3.mode_eq hX.modeGood 0,
    S06O3.isMode_mode (isMode_radial hX.1)]
  exact zero_add _

/-- **The change of section.** -/
theorem slide_rad (γ T : ℝ) {X : ℝ → ℝ} (hX : Continuous X) (Y : HField) :
    slide T (toStrip γ (radField γ X Y)) = toStrip γ (radField γ (fun x => X (T + x)) (S03F1.comp hWin (mulChart (Real.exp T)) Y)) := by
  have hX' : Continuous fun x => X (T + x) := hX.comp (continuous_const.add continuous_id)
  have c1 : Conf (fun z : ℂ => z + T) quantumStrip quantumStrip :=
    ⟨by fun_prop, fun a _ b _ hab => add_right_cancel hab, S06O2.points_shift T⟩
  have c2 : Conf (mulChart (Real.exp T)) hWin hWin := conf_mul_half (Real.exp_pos T)
  have c3 := S06O2.conf_exp
  have e1 : toStrip γ (radField γ X Y) = S03F1.comp quantumStrip Complex.exp Y + regular quantumStrip fun z => X z.re :=
    S06O2.chg_radField hX γ Y
  have e2 := S06O2.chg_radField hX' γ (S03F1.comp hWin (mulChart (Real.exp T)) Y)
  have h1 : slide T (S03F1.comp quantumStrip Complex.exp Y) =
      S03F1.comp quantumStrip Complex.exp (S03F1.comp hWin (mulChart (Real.exp T)) Y) := by
    unfold slide S03F1.comp
    rw [Lib.N4_6FieldCompose.pullAdd_comp c3.diff c3.inj c3.maps continuousOn_const c1.diff c1.inj c1.maps continuousOn_const,
      Lib.N4_6FieldCompose.pullAdd_comp c2.diff c2.inj c2.maps continuousOn_const c3.diff c3.inj c3.maps continuousOn_const]
    congr 1
    funext z
    simp only [Function.comp_apply, mulChart]
    rw [Complex.exp_add, Complex.ofReal_exp, mul_comm]
  refine Eq.trans ?_ e2.symm
  rw [e1, ← h1]
  refine DFunLike.ext _ _ fun φ => ?_
  rw [S06O3.slide_apply]
  show S03F1.comp quantumStrip Complex.exp Y (S06O3.shiftTest φ T) + regular quantumStrip (fun z => X z.re) (S06O3.shiftTest φ T) =
    slide T (S03F1.comp quantumStrip Complex.exp Y) φ + regular quantumStrip (fun z => X (T + z.re)) φ
  rw [S06O3.slide_apply, S06O2.regular_eval (m := fun z => X z.re) (hX.comp Complex.continuous_re).continuousOn,
    S06O2.regular_eval (m := fun z => X (T + z.re)) (hX'.comp Complex.continuous_re).continuousOn]
  congr 1
  rw [← integral_add_right_eq_self (μ := volume) (fun z : ℂ => X z.re * S06O3.shiftTest φ T z) (T : ℂ)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [S06O3.shiftTest_apply, add_sub_cancel_right, Complex.add_re, Complex.ofReal_re]
  rw [add_comm]

/-- The field on the strip with the radial path `p.1` and the lateral field `p.2`. -/
def glue (γ : ℝ) (p : C(ℝ, ℝ) × HField) : Fld quantumStrip := toStrip γ (radField γ p.1 p.2)

theorem measurable_toStrip (γ : ℝ) : Measurable (toStrip γ) := measurable_chg γ S06O2.conf_exp

theorem measurable_glue (γ : ℝ) : Measurable (glue γ) := by
  refine (measurable_toStrip γ).comp (Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_)
  simp only [S06O2.radField_eval (ContinuousMap.continuous _)]
  refine ((S03F1.measurable_eval φ).comp measurable_snd).add ?_
  have hl : Measurable fun q : (C(ℝ, ℝ) × HField) × ℂ => Real.log ‖q.2‖ := Real.measurable_log.comp measurable_snd.norm
  have h0 : Measurable fun q : C(ℝ, ℝ) × ℝ => q.1 q.2 := (continuous_eval : Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 q.2).measurable
  have h1 : Measurable fun q : (C(ℝ, ℝ) × HField) × ℂ => (q.1.1 (Real.log ‖q.2‖) - Q γ * Real.log ‖q.2‖) * φ q.2 :=
    ((h0.comp (measurable_fst.fst.prodMk hl)).sub (hl.const_mul _)).mul (φ.continuous.measurable.comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

end MoT.S06P8A
