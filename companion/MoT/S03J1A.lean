import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N79_1DiscMarkov
import IGBlueprint.Lib.WeakReflect
import LQGMetric.Papers.CONF.S3D112M2
import MoT.S03F1G

/-!
# 3.J1, part A: the potential of `-Δf/2π`

`potT K (-Δf/2π) = f - c` on `U`, for the pinned kernels (`c = ∫ f dσ`) and for the lateral kernels (`c = 0` if `f` has mean zero on
the circles, or semicircles, about `0`): Green's formula in the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03J1

open MoT.S03F1 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

variable {U : Window}

theorem test_zs (f : Test U) : (f : ℂ → ℝ) ∈ QuantumZipper.zeroSpace (U : Set ℂ) :=
  ⟨f.contDiff, f.hasCompactSupport, f.tsupport_subset⟩

/-- `f` as an element of `C_c^∞(U)`. -/
def zs (f : Test U) : zsSub (U : Set ℂ) := ⟨f, test_zs f⟩

/-- `f` as a test on the plane. -/
def ext (f : Test U) : TestC := zsTest (test_zs f)

theorem dirTest_eq (f : Test U) : dirTest f = cmTestOn (zs f) := Lib.N26_1Fin.asTest_negLap (zs f)

theorem dirTest_ap (f : Test U) (z : ℂ) : dirTest f z = cmTest (ext f) z := by rw [dirTest_eq]; rfl

theorem dirTest_neg (f : Test U) (z : ℂ) : dirTest f z = negLap f z := by
  rw [dirTest_eq]; exact congrFun (Lib.N26_1Fin.coe_cmTestOn (zs f)) z

theorem int_dir (f : Test U) : ∫ z, dirTest f z = 0 := by
  simp only [dirTest_ap]; exact integral_cmTest _

/-- **Green's formula.** -/
theorem green (f : Test U) (z : ℂ) : ∫ w, kerC z w * dirTest f w = f z := by
  simp only [dirTest_ap]; exact integral_negLog_mul_cmTest (ext f) z

theorem int_kerC (φ : Test U) (z : ℂ) : Integrable fun w => kerC z w * φ w := by
  have h := (QuantumZipper.K3.integrable_log_norm_sub_mul_K3 φ.continuous φ.hasCompactSupport z).neg
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.neg_apply, kerC, norm_sub_rev z w]; ring

theorem int_kerH (φ : Test U) (z : ℂ) : Integrable fun w => kerH z w * φ w := by
  refine ((int_kerC φ z).add (int_kerC φ (star z))).congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply, kerH_eq, kerC_star]; ring

theorem not_half {z : ℂ} (hz : z.im ≤ 0) : z ∉ points hWin := fun h => absurd (show 0 < z.im from h) (not_lt.2 hz)

theorem greenH (f : HTest) {z : ℂ} (hz : 0 ≤ z.im) : ∫ w, kerH z w * dirTest f w = f z := by
  have e : ∀ w, kerH z w * dirTest f w = kerC z w * dirTest f w + kerC (star z) w * dirTest f w := fun w => by
    rw [kerH_eq, kerC_star]; ring
  simp only [e]
  rw [integral_add (int_kerC _ _) (int_kerC _ _), green, green,
    test_off f (z := star z) (not_half (by simpa using hz)), add_zero]

/-! ## Pinned kernels -/

theorem ker_pin {K : ℂ → ℂ → ℝ} (hK : Ker U K) {σ : Measure ℂ} (hG : Good U K σ) : Ker U (pinKer K σ) := by
  refine ⟨fun z w => by unfold pinKer; rw [hK.symm]; ring, fun φ ψ => ?_⟩
  have h1 := hK.int φ ψ
  have h2 := (integrable_mul_cont φ hG.cont).mul_prod (integrable_test ψ)
  have h3 := (integrable_test φ).mul_prod (integrable_mul_cont ψ hG.cont)
  have h4 := ((integrable_test φ).mul_prod (integrable_test ψ)).const_mul (∫ u, pot K σ u ∂σ)
  refine (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, pinKer]; ring

theorem half_closure {z : ℂ} (hz : z ∈ closure (points hWin)) : 0 ≤ z.im := by
  have h : closure (points hWin) ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun w (hw : 0 < w.im) => hw.le) (isClosed_le continuous_const Complex.continuous_im)
  exact h hz

/-- The potential of `-Δf/2π` in the free kernels, up to the boundary. -/
theorem pot_free {K : ℂ → ℂ → ℝ} (hU : Flat U K) (f : Test U) {z : ℂ} (hz : z ∈ closure (points U)) :
    Integrable (fun w => K z w * dirTest f w) ∧ potT K (dirTest f) z = f z := by
  cases hU
  · exact ⟨int_kerC _ _, green f z⟩
  · exact ⟨int_kerH _ _, greenH f (half_closure hz)⟩

theorem pot_pin {K : ℂ → ℂ → ℝ} (hU : Flat U K) {σ : Measure ℂ} (hσ : IsPin U σ) (f : Test U) {z : ℂ} (hz : z ∈ points U) :
    potT (pinKer K σ) (dirTest f) z = f z - ∫ w, f w ∂σ := by
  have hG := good_of_pin hU hσ
  obtain ⟨h1, h2⟩ := pot_free hU f (subset_closure hz)
  have h3 : ∫ w, dirTest f w * pot K σ w = ∫ w, f w ∂σ := by
    rw [swap_pot hU.model.ker.symm hG]
    exact integral_congr_ae (hσ.mem.mono fun w hw => (pot_free hU f hw).2)
  have i3 := integrable_mul_cont (dirTest f) hG.cont
  have i4 := integrable_test (dirTest f)
  have e : ∀ w, pinKer K σ z w * dirTest f w = K z w * dirTest f w - dirTest f w * pot K σ w +
      ((∫ u, pot K σ u ∂σ) - pot K σ z) * dirTest f w := fun w => by unfold pinKer; ring
  unfold potT at h2 ⊢
  simp only [e]
  rw [integral_add (f := fun w => K z w * dirTest f w - dirTest f w * pot K σ w) (h1.sub i3) (i4.const_mul _),
    integral_sub h1 i3, integral_const_mul, int_dir, h2, h3, mul_zero, add_zero]

/-! ## Lateral kernels -/

/-- `∫ log max(|z|,|w|) (-Δf/2π)(w) dw` is minus the average of `f` over the circle of radius `|z|`. -/
theorem green_max (f : Test U) {z : ℂ} (hz : z ≠ 0) (h0 : ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 ‖z‖ θ) = 0) :
    Integrable (fun w => Real.log (max ‖z‖ ‖w‖) * dirTest f w) ∧ ∫ w, Real.log (max ‖z‖ ‖w‖) * dirTest f w = 0 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e0 : ∀ w, Real.log (max ‖z‖ ‖w‖) = QuantumZipper.K3.truncLog 0 ‖z‖ w := fun w => by
    unfold QuantumZipper.K3.truncLog; rw [sub_zero]
  have hc := (QuantumZipper.K3.lipschitzWith_truncLog 0 hr).continuous
  simp only [e0]
  refine ⟨(hc.mul (dirTest f).continuous).integrable_of_hasCompactSupport (dirTest f).hasCompactSupport.mul_left, ?_⟩
  have h1 := QuantumZipper.K3.integral_truncLog_mul_laplacian (φ := f) (f.contDiff.of_le (by simp)) f.hasCompactSupport 0 hr
  have h2 : ∫ x, f x ∂(QuantumZipper.circleUnif 0 ‖z‖) = 0 := by
    rw [QuantumZipper.CoordReg.integral_circleUnif_eq_circleAverage f.continuous.measurable, Real.circleAverage_def, h0, smul_zero]
  rw [h2, mul_zero] at h1
  have e1 : ∀ w, QuantumZipper.K3.truncLog 0 ‖z‖ w * dirTest f w =
      -(2 * π)⁻¹ * (QuantumZipper.K3.truncLog 0 ‖z‖ w * Laplacian.laplacian (f : ℂ → ℝ) w) := fun w => by
    rw [dirTest_ap, cmTest_apply]
    show _ * (_ * Laplacian.laplacian (f : ℂ → ℝ) w) = _
    ring
  simp only [e1]
  rw [integral_const_mul, h1, mul_zero]

theorem pot_latC (f : PlaneTest) (h0 : ∀ r > 0, ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) = 0) {z : ℂ} (hz : z ≠ 0) :
    potT latC (dirTest f) z = f z := by
  obtain ⟨h1, h2⟩ := green_max f hz (h0 _ (norm_pos_iff.2 hz))
  have e : ∀ w, latC z w * dirTest f w = kerC z w * dirTest f w + Real.log (max ‖z‖ ‖w‖) * dirTest f w := fun w => by
    unfold latC kerC; ring
  unfold potT
  simp only [e]
  rw [integral_add (int_kerC _ _) h1, green, h2, add_zero]

/-- A function with support in the half-plane which has mean zero on the semicircles has mean zero on the circles. -/
theorem full_circle (f : HTest) {r : ℝ} (hr : 0 < r) (h0 : ∫ θ in (0 : ℝ)..π, f (circleMap 0 r θ) = 0) :
    ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) = 0 := by
  have hc : Continuous fun θ => f (circleMap 0 r θ) := f.continuous.comp (continuous_circleMap 0 r)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2 * π)), h0, zero_add]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ hθ => ?_).trans (by simp)
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
  refine test_off f (not_half ?_)
  have e : (circleMap 0 r θ).im = r * Real.sin θ := by simp [circleMap, Complex.exp_ofReal_mul_I_im]
  rw [e]
  have h1 : 0 ≤ Real.sin (θ - π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [Real.sin_sub_pi] at h1
  nlinarith

theorem pot_latH (f : HTest) (h0 : ∀ r > 0, ∫ θ in (0 : ℝ)..π, f (circleMap 0 r θ) = 0) {z : ℂ} (hz : z ∈ points hWin) :
    potT latH (dirTest f) z = f z := by
  have hz' : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz'; exact lt_irrefl _ hz'
  obtain ⟨h1, h2⟩ := green_max f hz0 (full_circle f (norm_pos_iff.2 hz0) (h0 _ (norm_pos_iff.2 hz0)))
  have e : ∀ w, latH z w * dirTest f w = kerH z w * dirTest f w + 2 * (Real.log (max ‖z‖ ‖w‖) * dirTest f w) := fun w => by
    unfold latH kerH; ring
  unfold potT
  simp only [e]
  rw [integral_add (int_kerH _ _) (h1.const_mul 2), integral_const_mul, greenH f hz'.le, h2, mul_zero, add_zero]

theorem ker_max (V : Window) (φ ψ : Test V) :
    Integrable (fun p : ℂ × ℂ => Real.log (max ‖p.1‖ ‖p.2‖) * φ p.1 * ψ p.2) (volume.prod volume) := by
  have i1 : Integrable fun z => ‖kerC 0 z * φ z‖ := (int_kerC φ 0).norm
  have i2 : ∀ χ : Test V, Integrable fun z => ‖‖z‖ * χ z‖ := fun χ =>
    ((continuous_norm.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left).norm
  have iφ := (integrable_test φ).norm
  have iψ := (integrable_test ψ).norm
  have hb := ((i1.mul_prod iψ).add ((i2 φ).mul_prod iψ)).add (iφ.mul_prod (i2 ψ))
  refine hb.mono' ?_ ?_
  · exact (((Real.measurable_log.comp (measurable_fst.norm.max measurable_snd.norm)).mul
      (φ.continuous.measurable.comp measurable_fst)).mul (ψ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  · have h0 : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), p.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ)))
    filter_upwards [h0] with p hp
    have hr : 0 < ‖p.1‖ := norm_pos_iff.2 hp
    have key : |Real.log (max ‖p.1‖ ‖p.2‖)| ≤ |Real.log ‖p.1‖| + ‖p.1‖ + ‖p.2‖ := by
      have hm : 0 < max ‖p.1‖ ‖p.2‖ := lt_max_of_lt_left hr
      refine abs_le.2 ⟨?_, ?_⟩
      · have h1 := Real.log_le_log hr (le_max_left ‖p.1‖ ‖p.2‖)
        linarith [neg_abs_le (Real.log ‖p.1‖), norm_nonneg p.1, norm_nonneg p.2]
      · have h1 := Real.log_le_sub_one_of_pos hm
        have h2 : max ‖p.1‖ ‖p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := max_le (by linarith [norm_nonneg p.2]) (by linarith [norm_nonneg p.1])
        linarith [abs_nonneg (Real.log ‖p.1‖)]
    have e : |kerC 0 p.1| = |Real.log ‖p.1‖| := by unfold kerC; rw [zero_sub, norm_neg, abs_neg]
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_norm, e]
    calc _ ≤ (|Real.log ‖p.1‖| + ‖p.1‖ + ‖p.2‖) * |φ p.1| * |ψ p.2| := by gcongr
      _ = _ := by ring

theorem ker_latC (V : Window) : Ker V latC := by
  refine ⟨fun z w => by unfold latC; rw [norm_sub_rev, max_comm], fun φ ψ => ?_⟩
  refine (((ker_kerC V).int φ ψ).add (ker_max V φ ψ)).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, latC, kerC]; ring

theorem ker_latH (V : Window) : Ker V latH := by
  have e : ∀ z w, latH z w = kerH z w + 2 * Real.log (max ‖z‖ ‖w‖) := fun z w => by unfold latH kerH; ring
  refine ⟨fun z w => by rw [e, e, kerH_symm, max_comm], fun φ ψ => ?_⟩
  refine (((ker_kerH V).int φ ψ).add ((ker_max V φ ψ).const_mul 2)).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, e]; ring

end MoT.S03J1
