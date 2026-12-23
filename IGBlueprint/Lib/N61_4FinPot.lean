import IGBlueprint.Lib.N61_4FinDefs
import IGBlueprint.Lib.N56_7FinNull

/-!
# Node 61.4: a harmonic function which is infinite on a null set of the line

`exists_pot`: for a real null set `N` there is a nonnegative harmonic function of the upper half-plane which tends to infinity at the
points of `N`. It is the Poisson integral of a sum of indicators of open neighbourhoods of `N`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open InteractingSLE InteractingSLE.YuanCharacterisation
open QuantumZipper (H)
open scoped ENNReal Real

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N18_1Fin IGBlueprint.Lib.N56_7Fin

/-- The Cauchy integral of an integrable function of the line. -/
def cau (f : ℝ → ℝ) (z : ℂ) : ℂ := ∫ t, (f t : ℂ) * ((t : ℂ) - z)⁻¹

theorem sub_im_le {z : ℂ} (t : ℝ) : |z.im| ≤ ‖(t : ℂ) - z‖ := by
  have := Complex.abs_im_le_norm ((t : ℂ) - z)
  simpa using this

theorem cau_int {f : ℝ → ℝ} (hf : Integrable f) {z : ℂ} (hz : z ∈ H) : Integrable fun t : ℝ => (f t : ℂ) * ((t : ℂ) - z)⁻¹ := by
  have hz' : 0 < z.im := hz
  refine (hf.ofReal (𝕜 := ℂ)).mul_bdd (c := z.im⁻¹) ?_ (ae_of_all _ fun t => ?_)
  · exact ((Complex.measurable_ofReal.sub_const z).inv).aestronglyMeasurable
  · rw [norm_inv]
    exact inv_anti₀ hz' ((le_abs_self _).trans (sub_im_le t))

theorem cau_diff {f : ℝ → ℝ} (hf : Integrable f) : DifferentiableOn ℂ (cau f) H := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hs : ball z (z.im / 2) ∈ 𝓝 z := ball_mem_nhds _ (by linarith)
  have him : ∀ w ∈ ball z (z.im / 2), z.im / 2 < w.im := fun w hw => by
    have h1 := Complex.abs_im_le_norm (w - z)
    rw [mem_ball, dist_eq_norm] at hw
    have h2 := (abs_lt.1 (h1.trans_lt hw)).1
    simp at h2; linarith
  have hne : ∀ w ∈ ball z (z.im / 2), ∀ t : ℝ, (t : ℂ) - w ≠ 0 := fun w hw t h => by
    have h1 := congrArg Complex.im h
    simp at h1
    linarith [him w hw]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w (t : ℝ) => (f t : ℂ) * ((t : ℂ) - w)⁻¹)
    (F' := fun w (t : ℝ) => (f t : ℂ) * (((t : ℂ) - w) ^ 2)⁻¹) (bound := fun t => |f t| * ((z.im / 2) ^ 2)⁻¹) hs ?_
    (cau_int hf hz) ?_ (ae_of_all _ fun t w hw => ?_) (hf.abs.mul_const _) (ae_of_all _ fun t w hw => ?_)).2.differentiableAt.differentiableWithinAt
  · filter_upwards [hs] with w hw
    exact (cau_int hf (show 0 < w.im by linarith [him w hw])).aestronglyMeasurable
  · exact (hf.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
      (((Complex.measurable_ofReal.sub_const z).pow_const 2).inv).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, norm_pow]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (abs_nonneg _)
    gcongr
    exact (him w hw).le.trans ((le_abs_self _).trans (sub_im_le t))
  · have h1 : HasDerivAt (fun w : ℂ => (t : ℂ) - w) (-1) w := by simpa using (hasDerivAt_id w).const_sub (t : ℂ)
    have h2 := (h1.fun_inv (hne w hw t)).const_mul (f t : ℂ)
    simpa using h2

theorem inv_im {z : ℂ} (hz : z ∈ H) (t : ℝ) : (((t : ℂ) - z)⁻¹).im = π * poissonKernelH z t := by
  have hz' : 0 < z.im := hz
  unfold poissonKernelH
  rw [Complex.inv_im, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_neg ((t : ℂ) - z), neg_sub]
  simp
  field_simp

/-- **The potential of a real null set.** -/
theorem exists_pot {N : Set ℝ} (hN : volume N = 0) : ∃ V : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd V H ∧
    (∀ z ∈ H, 0 ≤ V z) ∧ ∀ x ∈ N, Tendsto V (𝓝[H] (x : ℂ)) atTop := by
  have h1 : ∀ n : ℕ, ∃ O : Set ℝ, N ⊆ O ∧ IsOpen O ∧ volume O < ENNReal.ofReal ((1 / 2) ^ n) := fun n =>
    N.exists_isOpen_lt_of_lt _ (by rw [hN]; exact ENNReal.ofReal_pos.2 (by positivity))
  choose O hNO hO hOv using h1
  set F : ℝ → ℝ≥0∞ := fun t => ∑' n, (O n).indicator 1 t with hF
  have hFm : Measurable F := Measurable.tsum fun n => measurable_one.indicator (hO n).measurableSet
  have hFi : ∫⁻ t, F t ≠ ⊤ := by
    rw [lintegral_tsum fun n => (measurable_one.indicator (hO n).measurableSet).aemeasurable]
    have h2 : ∀ n, ∫⁻ t, (O n).indicator 1 t = volume (O n) := fun n => lintegral_indicator_one (hO n).measurableSet
    simp only [h2]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => (hOv n).le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hFt : ∀ᵐ t, F t < ⊤ := ae_lt_top hFm hFi
  set f : ℝ → ℝ := fun t => (F t).toReal with hf
  have hfi : Integrable f := integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hFi
  have hf0 : ∀ t, 0 ≤ f t := fun t => ENNReal.toReal_nonneg
  have hPi : ∀ z ∈ H, Integrable fun t => π * (f t * poissonKernelH z t) := fun z hz => by
    refine (cau_int hfi hz).im.congr (ae_of_all _ fun t => ?_)
    show ((f t : ℂ) * ((t : ℂ) - z)⁻¹).im = _
    rw [Complex.im_ofReal_mul, inv_im hz]; ring
  have hval : ∀ z ∈ H, (cau f z).im = ∫ t, π * (f t * poissonKernelH z t) := fun z hz => by
    unfold cau
    rw [← RCLike.im_eq_complex_im, ← integral_im (cau_int hfi hz)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show ((f t : ℂ) * ((t : ℂ) - z)⁻¹).im = _
    rw [Complex.im_ofReal_mul, inv_im hz]; ring
  refine ⟨fun z => (cau f z).im, fun z hz => ?_, fun z hz => ?_, fun x hx => ?_⟩
  · exact ((cau_diff hfi).analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)).harmonicAt_im
  · show 0 ≤ (cau f z).im
    rw [hval z hz]
    exact integral_nonneg fun t => mul_nonneg Real.pi_pos.le (mul_nonneg (hf0 t) (poissonKernelH_pos hz t).le)
  · -- each neighbourhood contributes at least one half
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * M / π)
    have h3 : ∀ᶠ z in 𝓝[H] (x : ℂ), ∀ n ∈ Finset.range m, 1 - 1 / 2 ≤ hmSet (O n) z :=
      (Finset.eventually_all _).2 fun n _ => hmSet_near (hO n) (hNO n hx) (by norm_num)
    filter_upwards [h3, self_mem_nhdsWithin] with z h4 hz
    rw [hval z hz]
    have h5 : ∀ n, hmSet (O n) z = ∫ t, (O n).indicator (poissonKernelH z) t := fun n => by
      unfold hmSet harmonicMeasureH
      rw [withDensity_apply _ (hO n).measurableSet, integral_indicator (hO n).measurableSet,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => (poissonKernelH_pos hz t).le)
          (integrable_poissonKernelH hz).aestronglyMeasurable.restrict]
    have h6 : ∫ t, ∑ n ∈ Finset.range m, π * (O n).indicator (poissonKernelH z) t ≤ ∫ t, π * (f t * poissonKernelH z t) := by
      refine integral_mono_ae (integrable_finsetSum _ fun n _ =>
        ((integrable_poissonKernelH hz).indicator (hO n).measurableSet).const_mul _) (hPi z hz) ?_
      filter_upwards [hFt] with t ht
      show ∑ n ∈ Finset.range m, π * (O n).indicator (poissonKernelH z) t ≤ π * (f t * poissonKernelH z t)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have h7 : ∑ n ∈ Finset.range m, (O n).indicator (1 : ℝ → ℝ≥0∞) t ≤ F t := ENNReal.sum_le_tsum _
      have h8 := ENNReal.toReal_mono ht.ne h7
      rw [ENNReal.toReal_sum fun n _ => by by_cases h : t ∈ O n <;> simp [h]] at h8
      calc ∑ n ∈ Finset.range m, (O n).indicator (poissonKernelH z) t
          = (∑ n ∈ Finset.range m, ((O n).indicator (1 : ℝ → ℝ≥0∞) t).toReal) * poissonKernelH z t := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases h : t ∈ O n <;> simp [h]
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 (poissonKernelH_pos hz t).le
    refine le_trans ?_ h6
    rw [integral_finsetSum _ fun n _ => ((integrable_poissonKernelH hz).indicator (hO n).measurableSet).const_mul _]
    simp only [integral_const_mul, ← h5]
    rw [← Finset.mul_sum]
    have h9 : (m : ℝ) * (1 / 2) ≤ ∑ n ∈ Finset.range m, hmSet (O n) z := by
      have := Finset.card_nsmul_le_sum (Finset.range m) (fun n => hmSet (O n) z) (1 / 2) fun n hn => by linarith [h4 n hn]
      simpa using this
    rw [div_le_iff₀ Real.pi_pos] at hm
    nlinarith [Real.pi_pos]

end IGBlueprint.Lib.N61_4Fin
