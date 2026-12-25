import IGBlueprint.Lib.PrintedR4ABranch
import IGBlueprint.Lib.PrintedR4ADrift
import QuantumZipper.Proofs.GFF.K3.Polar
import QuantumZipper.Proofs.GFF.K3.C5Kernel
import InteractingSLE.Spec.Supplement.Aux61Tools

/-!
# The Green potential of the test function of a branch, before and after the flow

For `K` smooth, compactly supported, odd in the imaginary part, let `ψ = -ΔK/(2π)`. Then `K` is
the Green potential of `ψ` in the upper half plane. The potential of `ψ` pulled along the Loewner
map is continuous off the hull and tends to zero at the boundary.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex InnerProductSpace
open QuantumZipper InteractingSLE InteractingSLE.GB7a
open scoped ComplexConjugate Real Laplacian ContDiff

namespace IGBlueprint.PrintedIV

variable {K : ℂ → ℝ}

/-- The test function of `K`. -/
def testOf (K : ℂ → ℝ) (w : ℂ) : ℝ := -(Δ K w) / (2 * π)

theorem continuous_testOf (hK : ContDiff ℝ ∞ K) : Continuous (testOf K) :=
  (QuantumZipper.K3.continuous_laplacian_K3 (contDiff_infty.1 hK 2)).neg.div_const _

theorem hasCompactSupport_testOf (hc : HasCompactSupport K) : HasCompactSupport (testOf K) := by
  refine (QuantumZipper.K3.hasCompactSupport_laplacian_K3 hc).mono' fun z hz => ?_
  refine subset_closure fun h => hz ?_
  simp only [testOf, h, neg_zero, zero_div]

/-- The Laplacian of an odd function is odd. -/
theorem laplacian_conj_of_odd (hK : ContDiff ℝ ∞ K) (hodd : ∀ w, K (conj w) = -K w) (z : ℂ) :
    Δ K (conj z) = -Δ K z := by
  have h2 : ContDiff ℝ 2 K := contDiff_infty.1 hK 2
  have key : ∀ m : Fin 2 → ℂ,
      iteratedFDeriv ℝ 2 K (conj z) (fun i => conj (m i)) = -iteratedFDeriv ℝ 2 K z m := by
    intro m
    have h := (conjCLE : ℂ →L[ℝ] ℂ).iteratedFDeriv_comp_right h2 z (i := 2) le_rfl
    have e : K ∘ (conjCLE : ℂ →L[ℝ] ℂ) = -K := funext fun w => by
      simpa using hodd w
    rw [e, iteratedFDeriv_neg_apply] at h
    have h' := congrArg (fun L => L m) h
    simpa using h'.symm
  simp only [laplacian_eq_iteratedFDeriv_complexPlane]
  have e1 : (![1, 1] : Fin 2 → ℂ) = fun i => conj (![1, 1] i : ℂ) := by
    funext i; fin_cases i <;> simp
  have e2 : (fun i => conj (![I, I] i : ℂ)) = fun i => (-1 : ℝ) • (![I, I] : Fin 2 → ℂ) i := by
    funext i; fin_cases i <;> simp
  have h2' := key ![I, I]
  rw [e2, ContinuousMultilinearMap.map_smul_univ] at h2'
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, even_two, Even.neg_pow,
    one_pow, one_smul] at h2'
  have h1' := key ![1, 1]
  rw [← e1] at h1'
  rw [h1', h2']
  ring

/-- **`K` is the Green potential of its test function.** -/
theorem setIntegral_greenH_testOf (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hodd : ∀ w, K (conj w) = -K w) (w : ℂ) :
    ∫ y in H, greenH w y * testOf K y = K w := by
  have h2 : ContDiff ℝ 2 K := contDiff_infty.1 hK 2
  have hΔc := QuantumZipper.K3.continuous_laplacian_K3 h2
  have hΔs := QuantumZipper.K3.hasCompactSupport_laplacian_K3 hc
  have hi := fun v : ℂ => QuantumZipper.K3.integrable_log_norm_sub_mul_K3 hΔc hΔs v
  set k : ℂ → ℝ := fun z => (Real.log ‖z - conj w‖ - Real.log ‖z - w‖) * Δ K z with hk
  have hki : Integrable k := by
    refine ((hi (conj w)).sub (hi w)).congr (ae_of_all _ fun z => ?_)
    simp only [hk, Pi.sub_apply, sub_mul]
  have htot : ∫ z, k z = -(4 * π * K w) := by
    have e : ∫ z, k z = (∫ z, Real.log ‖z - conj w‖ * Δ K z) - ∫ z, Real.log ‖z - w‖ * Δ K z := by
      rw [← integral_sub (hi _) (hi _)]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only [hk, sub_mul])
    rw [e, QuantumZipper.K3.integral_log_norm_sub_mul_laplacian h2 hc,
      QuantumZipper.K3.integral_log_norm_sub_mul_laplacian h2 hc, hodd]
    ring
  have hsym : ∀ z, k (conj z) = k z := fun z => by
    have n1 : ‖conj z - conj w‖ = ‖z - w‖ := by rw [← map_sub, norm_conj]
    have n2 : ‖conj z - w‖ = ‖z - conj w‖ := by
      rw [show conj z - w = conj (z - conj w) by rw [map_sub, conj_conj], norm_conj]
    simp only [hk, n1, n2, laplacian_conj_of_odd hK hodd]
    ring
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have hhalf : ∫ z in H, k z = -(2 * π * K w) := by
    have hcomp : ∫ z in Hᶜ, k z = ∫ z in H, k z := by
      have hae : (Hᶜ : Set ℂ) =ᵐ[volume] (fun z => conj z) ⁻¹' H := by
        have h0 : volume {z : ℂ | z.im = 0} = 0 := by
          have : {z : ℂ | z.im = 0} = (LinearMap.ker imLm : Set ℂ) := by ext z; simp
          rw [this]
          refine Measure.addHaar_submodule volume _ fun h => ?_
          have : (I : ℂ) ∈ LinearMap.ker imLm := by rw [h]; trivial
          simp at this
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
        have hz' : z.im ≠ 0 := hz
        refine propext ?_
        show (¬ 0 < z.im) ↔ 0 < (conj z).im
        rw [conj_im, neg_pos, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h hz', le_of_lt⟩
      rw [setIntegral_congr_set hae]
      have hmp : MeasurePreserving (fun z : ℂ => conj z) volume volume := conjLIE.measurePreserving
      have := hmp.setIntegral_preimage_emb
        (conjCLE.toHomeomorph.measurableEmbedding) k H
      rw [← this]
      simp only [hsym]
    have := integral_add_compl hHm hki
    rw [hcomp, htot] at this
    linarith
  have e : ∀ y, greenH w y * testOf K y = -(2 * π)⁻¹ * k y := fun y => by
    have n1 : ‖w - conj y‖ = ‖y - conj w‖ := by
      rw [← norm_conj, map_sub, conj_conj, norm_sub_rev]
    simp only [greenH, testOf, hk, n1, norm_sub_rev w y]
    ring
  simp only [e]
  rw [integral_const_mul, hhalf]
  have := Real.pi_ne_zero
  field_simp

/-! ### The potential after the flow -/

variable {W : ℝ → ℝ} {t : ℝ}

/-- The Loewner map, set to `0` on the hull. -/
def flowExt (W : ℝ → ℝ) (t : ℝ) : ℂ → ℂ := (H \ fwdHull W t).indicator (fwdMap W t)

/-- The Green potential of `ψ` after the flow. -/
def flowPot (W : ℝ → ℝ) (t : ℝ) (ψ : ℂ → ℝ) (w : ℂ) : ℝ :=
  ∫ y in H, greenH (flowExt W t w) (flowExt W t y) * ψ y

theorem flowExt_of_mem {w : ℂ} (hw : w ∈ H \ fwdHull W t) : flowExt W t w = fwdMap W t w :=
  indicator_of_mem hw _

theorem measurable_flowExt (hW : Continuous W) (ht : 0 ≤ t) : Measurable (flowExt W t) := by
  classical
  have h := ContinuousOn.measurable_piecewise (s := H \ fwdHull W t) (f := fwdMap W t)
    (g := fun _ => (0 : ℂ)) (FwdHolo.differentiableOn_fwdMap hW ht).continuousOn
    continuousOn_const (FwdHolo.isOpen_compl_fwdHull hW ht).measurableSet
  convert h using 1
  funext w
  by_cases hw : w ∈ H \ fwdHull W t
  · rw [piecewise_eq_of_mem _ _ _ hw, flowExt, indicator_of_mem hw]
  · rw [piecewise_eq_of_notMem _ _ _ hw, flowExt, indicator_of_notMem hw]

theorem continuousAt_flowExt (hW : Continuous W) (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ H \ fwdHull W t) :
    ContinuousAt (flowExt W t) w := by
  refine ((FwdHolo.hasDerivAt_fwdMap hW ht hw).continuousAt).congr ?_
  filter_upwards [(FwdHolo.isOpen_compl_fwdHull hW ht).mem_nhds hw] with v hv
  exact (flowExt_of_mem hv).symm

theorem measurable_greenH_flow (hW : Continuous W) (ht : 0 ≤ t) :
    Measurable fun q : ℂ × ℂ => greenH (flowExt W t q.1) (flowExt W t q.2) := by
  have h1 : Measurable fun q : ℂ × ℂ => flowExt W t q.1 :=
    (measurable_flowExt hW ht).comp measurable_fst
  have h2 : Measurable fun q : ℂ × ℂ => flowExt W t q.2 :=
    (measurable_flowExt hW ht).comp measurable_snd
  exact (Real.measurable_log.comp ((h1.sub (continuous_conj.measurable.comp h2)).norm)).sub
    (Real.measurable_log.comp (h1.sub h2).norm)

/-- Data of a test function for the flow: bounded, compactly supported, zero on the hull. -/
structure FlowTest (W : ℝ → ℝ) (t : ℝ) (ψ : ℂ → ℝ) (M R : ℝ) : Prop where
  cont : Continuous ψ
  bound : ∀ w, |ψ w| ≤ M
  supp : ∀ w, ψ w ≠ 0 → ‖w‖ ≤ R
  hull : ∀ w ∈ H, w ∉ H \ fwdHull W t → ψ w = 0
  R0 : 0 ≤ R

variable {ψ : ℂ → ℝ} {M R : ℝ}

theorem FlowTest.M0 (h : FlowTest W t ψ M R) : 0 ≤ M := (abs_nonneg _).trans (h.bound 0)

/-- The integrand of the potential is dominated by a translate of an integrable function. -/
theorem FlowTest.norm_le (h : FlowTest W t ψ M R) (hW : Continuous W) (ht : 0 ≤ t) {w y : ℂ}
    (hw : w ∈ H \ fwdHull W t) (hy : y ∈ H) (hyw : y ≠ w) :
    |greenH (flowExt W t w) (flowExt W t y) * ψ y| ≤ M * (Real.log (1 + 2 * R) + logBump (y - w)) := by
  have hlog : 0 ≤ Real.log (1 + 2 * R) := Real.log_nonneg (by linarith [h.R0])
  have hnn : 0 ≤ M * (Real.log (1 + 2 * R) + logBump (y - w)) :=
    mul_nonneg h.M0 (add_nonneg hlog (logBump_nonneg _))
  rcases eq_or_ne (ψ y) 0 with h0 | h0
  · rwa [h0, mul_zero, abs_zero]
  have hyU : y ∈ H \ fwdHull W t := by
    by_contra hc; exact h0 (h.hull y hy hc)
  rw [flowExt_of_mem hw, flowExt_of_mem hyU, abs_mul, mul_comm M]
  have hG := greenH_fwdMap_le hW ht hw hyU hyw.symm
  rw [abs_of_nonneg hG.1]
  refine mul_le_mul (hG.2.trans ?_) (h.bound y) (abs_nonneg _)
    (add_nonneg hlog (logBump_nonneg _))
  exact greenH_le_log_add hw.1 hy (h.supp y h0) hyw.symm

/-- The integrand, translated to the singularity. -/
def potShift (W : ℝ → ℝ) (t : ℝ) (ψ : ℂ → ℝ) (w u : ℂ) : ℝ :=
  H.indicator (fun y => greenH (flowExt W t w) (flowExt W t y) * ψ y) (w + u)

theorem flowPot_eq_integral_shift (w : ℂ) : flowPot W t ψ w = ∫ u, potShift W t ψ w u := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  rw [flowPot, ← integral_indicator hHm]
  exact (integral_add_left_eq_self
    (H.indicator fun y => greenH (flowExt W t w) (flowExt W t y) * ψ y) w).symm

theorem measurable_potShift (h : FlowTest W t ψ M R) (hW : Continuous W) (ht : 0 ≤ t) (w : ℂ) :
    Measurable (potShift W t ψ w) := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have h1 : Measurable fun y => greenH (flowExt W t w) (flowExt W t y) * ψ y :=
    ((measurable_greenH_flow hW ht).comp (measurable_prodMk_left (x := w))).mul h.cont.measurable
  exact (h1.indicator hHm).comp (measurable_const_add w)

/-- The dominating function of the translated integrand. -/
def potDom (M R B : ℝ) (u : ℂ) : ℝ :=
  (closedBall (0 : ℂ) (R + B)).indicator (fun u => M * (Real.log (1 + 2 * R) + logBump u)) u

theorem integrable_potDom (M R B : ℝ) : Integrable (potDom M R B) := by
  refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
  refine Integrable.const_mul ?_ M
  exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).add integrable_logBump.integrableOn

theorem norm_potShift_le (h : FlowTest W t ψ M R) (hW : Continuous W) (ht : 0 ≤ t) {w u : ℂ}
    (hw : w ∈ H \ fwdHull W t) (hu : u ≠ 0) {B : ℝ} (hB : ‖w‖ ≤ B) :
    ‖potShift W t ψ w u‖ ≤ potDom M R B u := by
  have hlog : 0 ≤ Real.log (1 + 2 * R) := Real.log_nonneg (by linarith [h.R0])
  have hnn : 0 ≤ M * (Real.log (1 + 2 * R) + logBump u) :=
    mul_nonneg h.M0 (add_nonneg hlog (logBump_nonneg _))
  have h0 : 0 ≤ potDom M R B u := indicator_nonneg (fun v _ =>
    mul_nonneg h.M0 (add_nonneg hlog (logBump_nonneg _))) _
  classical
  rw [potShift, indicator_apply]
  split_ifs with hy
  swap
  · rwa [norm_zero]
  rcases eq_or_ne (ψ (w + u)) 0 with hz | hz
  · rwa [hz, mul_zero, norm_zero]
  have hmem : u ∈ closedBall (0 : ℂ) (R + B) := by
    rw [mem_closedBall_zero_iff]
    have := norm_sub_le (w + u) w
    rw [add_sub_cancel_left] at this
    linarith [h.supp _ hz]
  rw [potDom, indicator_of_mem hmem, Real.norm_eq_abs]
  have := h.norm_le hW ht hw hy (y := w + u) (by simpa using hu)
  rwa [add_sub_cancel_left] at this

/-- Limits of the potential from limits of the kernel. -/
theorem tendsto_flowPot (h : FlowTest W t ψ M R) (hW : Continuous W) (ht : 0 ≤ t) {q : ℂ}
    {l : Filter ℂ} [l.IsCountablyGenerated] (hl : l ≤ 𝓝 q) (hlU : ∀ᶠ w in l, w ∈ H \ fwdHull W t)
    (g : ℂ → ℝ)
    (hg : ∀ u : ℂ, u ≠ 0 → q + u ∈ H \ fwdHull W t →
      Tendsto (fun w => greenH (flowExt W t w) (flowExt W t (w + u))) l (𝓝 (g (q + u)))) :
    Tendsto (flowPot W t ψ) l (𝓝 (∫ y in H, g y * ψ y)) := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have e : ∫ y in H, g y * ψ y = ∫ u, H.indicator (fun y => g y * ψ y) (q + u) := by
    rw [← integral_indicator hHm]
    exact (integral_add_left_eq_self (H.indicator fun y => g y * ψ y) q).symm
  rw [e, show flowPot W t ψ = fun w => ∫ u, potShift W t ψ w u from
    funext flowPot_eq_integral_shift]
  refine tendsto_integral_filter_of_dominated_convergence (potDom M R (‖q‖ + 1))
    (Eventually.of_forall fun w => (measurable_potShift h hW ht w).aestronglyMeasurable) ?_
    (integrable_potDom _ _ _) ?_
  · have hb : ∀ᶠ w in l, ‖w‖ ≤ ‖q‖ + 1 := by
      refine hl ?_
      filter_upwards [ball_mem_nhds q one_pos] with w hw
      rw [mem_ball, dist_eq_norm] at hw
      linarith [norm_le_norm_add_norm_sub' w q]
    filter_upwards [hlU, hb] with w hw hwb
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu
    exact norm_potShift_le h hW ht hw hu hwb
  · have h0 : ∀ᵐ u : ℂ, (q + u).im ≠ 0 := by
      have h1 : volume {z : ℂ | z.im = -q.im} = 0 := by
        have : {z : ℂ | z.im = -q.im} = (fun z => z + q.im * I) ⁻¹' (LinearMap.ker imLm : Set ℂ) := by
          ext z; simp [eq_neg_iff_add_eq_zero]
        rw [this, measure_preimage_add_right]
        refine Measure.addHaar_submodule volume _ fun h => ?_
        have : (I : ℂ) ∈ LinearMap.ker imLm := by rw [h]; trivial
        simp at this
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with u hu h2
      exact hu (by simp only [add_im] at h2; exact eq_neg_iff_add_eq_zero.2 (by linarith))
    filter_upwards [Measure.ae_ne volume (0 : ℂ), h0] with u hu hqu
    have hwu : Tendsto (fun w => w + u) l (𝓝 (q + u)) :=
      (tendsto_id.mono_left hl).add_const u
    rcases hqu.lt_or_gt with hn | hp
    · have h1 : ∀ᶠ w in l, w + u ∉ H := by
        have := hwu.eventually ((isOpen_lt continuous_im continuous_const).mem_nhds hn)
        filter_upwards [this] with w hw
        exact not_lt.2 (le_of_lt hw)
      have hn' : q + u ∉ H := not_lt.2 hn.le
      rw [indicator_of_notMem hn']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with w hw
      rw [potShift, indicator_of_notMem hw]
    have hpH : q + u ∈ H := hp
    have h1 : ∀ᶠ w in l, w + u ∈ H :=
      hwu.eventually ((isOpen_lt continuous_const continuous_im).mem_nhds hpH)
    have hψ : Tendsto (fun w => ψ (w + u)) l (𝓝 (ψ (q + u))) := (h.cont.tendsto _).comp hwu
    rw [indicator_of_mem hpH]
    have heq : (fun w => potShift W t ψ w u) =ᶠ[l]
        fun w => greenH (flowExt W t w) (flowExt W t (w + u)) * ψ (w + u) := by
      filter_upwards [h1] with w hw
      rw [potShift, indicator_of_mem hw]
    refine Tendsto.congr' heq.symm ?_
    by_cases hU : q + u ∈ H \ fwdHull W t
    · exact (hg u hu hU).mul hψ
    have hz : ψ (q + u) = 0 := h.hull _ hpH hU
    rw [hz, mul_zero]
    refine squeeze_zero_norm' (a := fun w => (Real.log (1 + 2 * R) + logBump u) * |ψ (w + u)|) ?_ ?_
    · filter_upwards [h1, hlU] with w hw hwU
      have hlog : 0 ≤ Real.log (1 + 2 * R) := Real.log_nonneg (by linarith [h.R0])
      have hC : 0 ≤ Real.log (1 + 2 * R) + logBump u := add_nonneg hlog (logBump_nonneg _)
      rcases eq_or_ne (ψ (w + u)) 0 with h0 | h0
      · simp [h0]
      have hyU : w + u ∈ H \ fwdHull W t := by
        by_contra hc; exact h0 (h.hull _ hw hc)
      have hne : w ≠ w + u := by simpa using hu
      have hG := greenH_fwdMap_le hW ht hwU hyU hne
      rw [flowExt_of_mem hwU, flowExt_of_mem hyU, norm_mul, Real.norm_of_nonneg hG.1,
        Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (hG.2.trans ?_) (abs_nonneg _)
      have := greenH_le_log_add hwU.1 hw (h.supp _ h0) hne
      rwa [add_sub_cancel_left] at this
    · have := (hψ.abs).const_mul (Real.log (1 + 2 * R) + logBump u)
      rwa [hz, abs_zero, mul_zero] at this

/-- The potential is continuous off the hull. -/
theorem continuousOn_flowPot (h : FlowTest W t ψ M R) (hW : Continuous W) (ht : 0 ≤ t) :
    ContinuousOn (flowPot W t ψ) (H \ fwdHull W t) := by
  intro w₀ hw₀
  refine ContinuousAt.continuousWithinAt ?_
  have hU := (FwdHolo.isOpen_compl_fwdHull hW ht).mem_nhds hw₀
  have := tendsto_flowPot h hW ht (q := w₀) (l := 𝓝 w₀) le_rfl hU
    (fun y => greenH (flowExt W t w₀) (flowExt W t y)) fun u hu hq => ?_
  · exact this
  have h1 : Tendsto (flowExt W t) (𝓝 w₀) (𝓝 (flowExt W t w₀)) := continuousAt_flowExt hW ht hw₀
  have h2 : Tendsto (fun w => flowExt W t (w + u)) (𝓝 w₀) (𝓝 (flowExt W t (w₀ + u))) :=
    (continuousAt_flowExt hW ht hq).tendsto.comp ((continuous_add_const u).tendsto w₀)
  have hne : flowExt W t w₀ ≠ flowExt W t (w₀ + u) := by
    rw [flowExt_of_mem hw₀, flowExt_of_mem hq]
    intro e
    exact hu (left_eq_add.1 (FwdHolo.injOn_fwdMap hW ht hw₀ hq e))
  have hne' : flowExt W t w₀ - conj (flowExt W t (w₀ + u)) ≠ 0 := by
    intro e
    have h3 := congrArg Complex.im e
    have ha : 0 < (flowExt W t w₀).im := by
      rw [flowExt_of_mem hw₀]; exact FwdHolo.mapsTo_fwdMap hW ht hw₀
    have hb : 0 < (flowExt W t (w₀ + u)).im := by
      rw [flowExt_of_mem hq]; exact FwdHolo.mapsTo_fwdMap hW ht hq
    rw [sub_im, conj_im, zero_im] at h3
    linarith
  refine Tendsto.sub ?_ ?_
  · exact (h1.sub ((continuous_conj.tendsto _).comp h2)).norm.log (norm_ne_zero_iff.2 hne')
  · exact (h1.sub h2).norm.log (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))

/-- The potential tends to zero where the image tends to the real line. -/
theorem tendsto_flowPot_boundary (h : FlowTest W t ψ M R) (hW : Continuous W) (ht : 0 ≤ t) {q : ℂ}
    (him : Tendsto (fun w => (fwdMap W t w).im) (𝓝[H \ fwdHull W t] q) (𝓝 0)) :
    Tendsto (flowPot W t ψ) (𝓝[H \ fwdHull W t] q) (𝓝 0) := by
  have := tendsto_flowPot h hW ht (q := q) (l := 𝓝[H \ fwdHull W t] q) nhdsWithin_le_nhds
    self_mem_nhdsWithin (fun _ => 0) fun u hu hq => ?_
  · simpa using this
  have hb : 0 < (fwdMap W t (q + u)).im := FwdHolo.mapsTo_fwdMap hW ht hq
  have h2 : Tendsto (fun w => flowExt W t (w + u)) (𝓝[H \ fwdHull W t] q)
      (𝓝 (fwdMap W t (q + u))) := by
    rw [← flowExt_of_mem hq]
    exact (continuousAt_flowExt hW ht hq).tendsto.comp
      (((continuous_add_const u).tendsto q).mono_left nhdsWithin_le_nhds)
  set b := fwdMap W t (q + u) with hbdef
  have hbim : Tendsto (fun w => (flowExt W t (w + u)).im) (𝓝[H \ fwdHull W t] q) (𝓝 b.im) :=
    (continuous_im.tendsto b).comp h2
  have h3 : ∀ᶠ w in 𝓝[H \ fwdHull W t] q, w ∈ H \ fwdHull W t ∧ w + u ∈ H \ fwdHull W t ∧
      (fwdMap W t w).im < b.im / 4 ∧ b.im / 2 < (flowExt W t (w + u)).im := by
    have hwU : ∀ᶠ w in 𝓝[H \ fwdHull W t] q, w + u ∈ H \ fwdHull W t :=
      (((continuous_add_const u).tendsto q).mono_left nhdsWithin_le_nhds).eventually
        ((FwdHolo.isOpen_compl_fwdHull hW ht).mem_nhds hq)
    filter_upwards [self_mem_nhdsWithin, hwU,
      him.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < b.im / 4)),
      hbim.eventually (eventually_gt_nhds (by linarith : b.im / 2 < b.im))] with w a c d e
    exact ⟨a, c, d, e⟩
  refine squeeze_zero_norm' (a := fun w => 32 * (fwdMap W t w).im *
    (flowExt W t (w + u)).im / b.im ^ 2) ?_ ?_
  · filter_upwards [h3] with w ⟨hw, hwu, h4, h5⟩
    rw [flowExt_of_mem hwu] at h5
    rw [flowExt_of_mem hw, flowExt_of_mem hwu]
    have ha : 0 < (fwdMap W t w).im := FwdHolo.mapsTo_fwdMap hW ht hw
    have hc : 0 < (fwdMap W t (w + u)).im := FwdHolo.mapsTo_fwdMap hW ht hwu
    have hsep : b.im / 4 ≤ ‖fwdMap W t w - fwdMap W t (w + u)‖ := by
      have := abs_im_le_norm (fwdMap W t w - fwdMap W t (w + u))
      rw [sub_im] at this
      have := neg_le_abs ((fwdMap W t w).im - (fwdMap W t (w + u)).im)
      linarith
    have hne : fwdMap W t w ≠ fwdMap W t (w + u) := by
      intro e
      rw [e, sub_self, norm_zero] at hsep
      linarith
    have hG := greenH_nonneg (show fwdMap W t w ∈ Hbar from ha.le)
      (show fwdMap W t (w + u) ∈ Hbar from hc.le) hne
    rw [Real.norm_of_nonneg hG]
    refine (QuantumZipper.K3.greenH_le_im_mul_im ha hc hne).trans ?_
    have hsq : (b.im / 4) ^ 2 ≤ ‖fwdMap W t w - fwdMap W t (w + u)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsep 2
    calc 2 * (fwdMap W t w).im * (fwdMap W t (w + u)).im / ‖fwdMap W t w - fwdMap W t (w + u)‖ ^ 2
        ≤ 2 * (fwdMap W t w).im * (fwdMap W t (w + u)).im / (b.im / 4) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 32 * (fwdMap W t w).im * (fwdMap W t (w + u)).im / b.im ^ 2 := by ring
  · have := ((him.const_mul 32).mul hbim).div_const (b.im ^ 2)
    rwa [mul_zero, zero_mul, zero_div] at this

end IGBlueprint.PrintedIV
