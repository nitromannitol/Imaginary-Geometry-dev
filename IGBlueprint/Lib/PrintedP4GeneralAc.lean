import IGBlueprint.Lib.PrintedP4General
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N22_1WeightShift
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.GaussCM

/-!
# Near the part of the boundary where the data agree, the two fields are equivalent

IG I (arXiv 1201.1496), l.1248-1252.  Through the Poisson formula on the disc, the difference of the two means
is, near the good part of the real line, a smooth function which vanishes on the line.  Cut off, it is a shift
of finite energy, and Cameron-Martin applies in both directions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real RealInnerProductSpace
open InnerProductSpace QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint

namespace IGBlueprint.PrintedIV.General

/-! ### The Cayley map -/

def cay (z : ℂ) : ℂ := (z - I) / (z + I)

def yac (w : ℂ) : ℂ := I * (1 + w) / (1 - w)

lemma add_I_ne {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

lemma yac_cay {z : ℂ} (hz : z + I ≠ 0) : yac (cay z) = z := by
  have h2 : (1 : ℂ) - cay z = 2 * I / (z + I) := by rw [cay]; field_simp; ring
  have h3 : (1 : ℂ) + cay z = 2 * z / (z + I) := by rw [cay]; field_simp; ring
  rw [yac, h2, h3]
  field_simp

lemma yac_im {w : ℂ} (hw : w ≠ 1) : (yac w).im = (1 - normSq w) / normSq (1 - w) := by
  have h : normSq (1 - w) ≠ 0 := by
    rw [Ne, normSq_eq_zero, sub_eq_zero]; exact fun h => hw h.symm
  have e : (yac w).im = (1 + w.re) * (1 - w.re) / normSq (1 - w) - w.im * w.im / normSq (1 - w) := by
    rw [yac, div_im]
    simp
  rw [e, normSq_apply w]
  ring

lemma norm_cay_lt {z : ℂ} (hz : 0 < z.im) : ‖cay z‖ < 1 := by
  have h0 := norm_pos_iff.2 (add_I_ne hz.le)
  rw [cay, norm_div, div_lt_one h0]
  have : ‖z - I‖ ^ 2 < ‖z + I‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

lemma norm_cay_real (x : ℝ) : ‖cay x‖ = 1 := by
  have h0 := norm_pos_iff.2 (add_I_ne (z := (x : ℂ)) (by simp))
  have : ‖(x : ℂ) - I‖ = ‖(x : ℂ) + I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp
  rw [cay, norm_div, this, div_self h0.ne']

lemma analyticAt_yac {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ yac w := by
  have h : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
    (analyticAt_const.sub analyticAt_id) h

lemma analyticAt_cay {z : ℂ} (hz : z + I ≠ 0) : AnalyticAt ℂ cay z :=
  (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hz

lemma ne_one_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : w ≠ 1 := fun h => by simp [h] at hw

lemma yac_mem_H {w : ℂ} (hw : ‖w‖ < 1) : yac w ∈ H := by
  have h1 := ne_one_of_norm_lt hw
  show 0 < (yac w).im
  rw [yac_im h1]
  refine div_pos ?_ (normSq_pos.2 (sub_ne_zero.2 (Ne.symm h1)))
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

lemma yac_real {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) : ((yac w).re : ℂ) = yac w := by
  refine Complex.ext rfl ?_
  rw [ofReal_im, yac_im h1, normSq_eq_norm_sq, hw]
  simp

lemma harmonicAt_comp' {f : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S) (hf : HarmonicOnNhd f S)
    {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (hgz : g z ∈ S) : HarmonicAt (f ∘ g) z := by
  obtain ⟨R, hR, hRS⟩ := Metric.isOpen_iff.1 hS (g z) hgz
  obtain ⟨F, hF, hFe⟩ := (hf.mono hRS).exists_analyticOnNhd_ball_re_eq
  have hFg : AnalyticAt ℂ (F ∘ g) z := (hF (g z) (mem_ball_self hR)).comp hg
  have hev : (fun w => (F (g w)).re) =ᶠ[𝓝 z] f ∘ g := by
    have : ∀ᶠ w in 𝓝 z, g w ∈ ball (g z) R :=
      hg.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hR))
    filter_upwards [this] with w hw using hFe hw
  exact (harmonicAt_congr_nhds hev).1 hFg.harmonicAt_re

/-! ### The Poisson representation of a bounded harmonic function on the half-plane -/

lemma poisson_rep {d : ℂ → ℝ} (hd : HarmonicOnNhd d H) {C : ℝ} (hC : ∀ z ∈ H, |d z| ≤ C)
    {E : Set ℝ} (hE : E.Countable) {e : ℝ → ℝ}
    (he : ∀ x ∉ E, Tendsto d (𝓝[H] (x : ℂ)) (𝓝 (e x))) :
    CircleIntegrable (fun ζ => e (yac ζ).re) 0 1 ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        d (yac w) = Real.circleAverage (fun ζ => poissonKernel 0 w ζ * e (yac ζ).re) 0 1 := by
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set r : ℕ → ℝ := fun n => 1 - 1 / (n + 2) with hr
  have hr0 : ∀ n, 0 < r n := fun n => by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; have := n.cast_nonneg (α := ℝ); linarith
    simp only [hr]; linarith
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hr]; linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    simpa [hr] using this.const_sub 1
  have hrn : ∀ n, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(r n : ℂ) * w‖ < 1 := fun n w hw => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hr0 n).le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (hr0 n).le hw) (hr1 n)
  set D : ℕ → ℂ → ℝ := fun n w => d (yac ((r n : ℂ) * w)) with hD
  have hDh : ∀ n, HarmonicOnNhd (D n) (closedBall 0 1) := by
    intro n w hw
    rw [mem_closedBall_zero_iff] at hw
    have h1 := hrn n w hw
    exact harmonicAt_comp' hHo hd
      ((analyticAt_yac (ne_one_of_norm_lt h1)).comp (analyticAt_const.mul analyticAt_id)) (yac_mem_H h1)
  have hζ : ∀ θ, ‖circleMap 0 1 θ‖ = 1 := fun θ => by rw [norm_circleMap_zero, abs_one]
  have hDc : ∀ n, Continuous fun θ => D n (circleMap 0 1 θ) := fun n => by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    exact ((hDh n (circleMap 0 1 θ) (by rw [mem_closedBall_zero_iff, hζ])).1.continuousAt).comp
      (continuous_circleMap 0 1).continuousAt
  have hDb : ∀ n θ, |D n (circleMap 0 1 θ)| ≤ C := fun n θ => hC _ (yac_mem_H (hrn n _ (hζ θ).le))
  have hgood : ∀ᵐ θ : ℝ, Tendsto (fun n => D n (circleMap 0 1 θ)) atTop
      (𝓝 (e (yac (circleMap 0 1 θ)).re)) := by
    have hbad : ({ζ : ℂ | ‖ζ‖ = 1 ∧ (ζ = 1 ∨ (yac ζ).re ∈ E)}).Countable := by
      refine ((countable_singleton (1 : ℂ)).union (hE.image fun x : ℝ => cay x)).mono ?_
      rintro ζ ⟨h1, h | h⟩
      · exact Or.inl h
      · by_cases h2 : ζ = 1
        · exact Or.inl h2
        refine Or.inr ⟨_, h, ?_⟩
        show cay ((yac ζ).re : ℂ) = ζ
        rw [yac_real h1 h2]
        have h3 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
        have h4 : yac ζ + I = 2 * I / (1 - ζ) := by rw [yac]; field_simp; ring
        have h5 : yac ζ - I = 2 * I * ζ / (1 - ζ) := by rw [yac]; field_simp; ring
        rw [cay, h4, h5]
        field_simp
    have := (hbad.preimage_circleMap 0 one_ne_zero).ae_notMem (volume : Measure ℝ)
    filter_upwards [this] with θ hθ
    have hθ' : ¬(circleMap 0 1 θ = 1 ∨ (yac (circleMap 0 1 θ)).re ∈ E) := fun h => hθ ⟨hζ θ, h⟩
    rw [not_or] at hθ'
    have hc : Tendsto (fun n => yac ((r n : ℂ) * circleMap 0 1 θ)) atTop
        (𝓝 (yac (circleMap 0 1 θ))) := by
      refine (analyticAt_yac hθ'.1).continuousAt.tendsto.comp ?_
      simpa using ((continuous_ofReal.tendsto 1).comp hrt).mul_const (circleMap 0 1 θ)
    rw [← yac_real (hζ θ) hθ'.1] at hc
    exact (he _ hθ'.2).comp (tendsto_nhdsWithin_iff.2
      ⟨hc, Eventually.of_forall fun n => yac_mem_H (hrn n _ (hζ θ).le)⟩)
  have hGm : AEStronglyMeasurable (fun θ => e (yac (circleMap 0 1 θ)).re) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hDc n).aestronglyMeasurable) hgood
  have hGb : ∀ᵐ θ : ℝ, |e (yac (circleMap 0 1 θ)).re| ≤ C := by
    filter_upwards [hgood] with θ hθ
    exact le_of_tendsto' hθ.abs fun n => hDb n θ
  have hGi : IntervalIntegrable (fun θ => e (yac (circleMap 0 1 θ)).re) volume 0 (2 * π) := by
    refine (intervalIntegrable_const (c := C)).mono_fun' hGm.restrict ?_
    filter_upwards [ae_restrict_of_ae hGb] with θ hθ
    exact hθ
  refine ⟨hGi, fun w hw => ?_⟩
  rw [mem_ball_zero_iff] at hw
  have hK : Continuous fun θ => poissonKernel 0 w (circleMap 0 1 θ) := by
    simp only [poissonKernel_def, sub_zero]
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_
    refine pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => ?_))
    rw [← h, hζ] at hw
    exact lt_irrefl _ hw
  have h1 : Tendsto (fun n => Real.circleAverage (fun ζ => poissonKernel 0 w ζ * D n ζ) 0 1) atTop
      (𝓝 (Real.circleAverage (fun ζ => poissonKernel 0 w ζ * e (yac ζ).re) 0 1)) := by
    simp only [Real.circleAverage_def]
    refine Tendsto.const_smul ?_ _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ => |poissonKernel 0 w (circleMap 0 1 θ)| * C) (Eventually.of_forall fun n =>
        (hK.mul (hDc n)).aestronglyMeasurable) (Eventually.of_forall fun n =>
        Eventually.of_forall fun θ _ => ?_) ((hK.abs.mul continuous_const).intervalIntegrable _ _) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hDb n θ) (abs_nonneg _)
    · filter_upwards [hgood] with θ hθ _
      exact hθ.const_mul _
  have h2 : ∀ n, Real.circleAverage (fun ζ => poissonKernel 0 w ζ * D n ζ) 0 1 = D n w := fun n =>
    (hDh n).circleAverage_poissonKernel_smul (mem_ball_zero_iff.2 hw)
  have h3 : Tendsto (fun n => D n w) atTop (𝓝 (d (yac w))) := by
    have hwH : yac w ∈ H := yac_mem_H hw
    refine ((hd _ hwH).1.continuousAt.tendsto).comp
      ((analyticAt_yac (ne_one_of_norm_lt hw)).continuousAt.tendsto.comp ?_)
    simpa using ((continuous_ofReal.tendsto 1).comp hrt).mul_const w
  exact tendsto_nhds_unique h3 (h1.congr h2)

/-! ### The holomorphic function, across the arcs where the boundary values vanish -/

lemma herglotz_avg {G : ℂ → ℝ} (hG : CircleIntegrable G 0 1) {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - w₀‖ < δ → G ζ = 0) :
    DifferentiableOn ℂ (fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ * (G ζ : ℂ)) 0 1)
      (ball w₀ (δ / 2)) ∧
    ∀ w ∈ ball w₀ (δ / 2),
      (Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ * (G ζ : ℂ)) 0 1).re =
        Real.circleAverage (fun ζ => poissonKernel 0 w ζ * G ζ) 0 1 := by
  have hζ : ∀ θ, ‖circleMap 0 1 θ‖ = 1 := fun θ => by rw [norm_circleMap_zero, abs_one]
  have hfar : ∀ x ∈ ball w₀ (δ / 2), ∀ θ, G (circleMap 0 1 θ) ≠ 0 → δ / 2 ≤ ‖circleMap 0 1 θ - x‖ := by
    intro x hx θ hθ
    have h1 : δ ≤ ‖circleMap 0 1 θ - w₀‖ := not_lt.1 fun h => hθ (h0 _ (hζ θ) h)
    rw [mem_ball, dist_eq_norm] at hx
    have := norm_sub_le_norm_sub_add_norm_sub (circleMap 0 1 θ) x w₀
    linarith
  have hGm : AEStronglyMeasurable (fun θ => (G (circleMap 0 1 θ) : ℂ))
      (volume.restrict (uIoc 0 (2 * π))) :=
    continuous_ofReal.comp_aestronglyMeasurable (intervalIntegrable_iff.1 hG).aestronglyMeasurable
  have hGn : IntervalIntegrable (fun θ => ‖(G (circleMap 0 1 θ) : ℂ)‖) volume 0 (2 * π) := by
    simpa only [norm_real] using IntervalIntegrable.norm hG
  have hm : ∀ x : ℂ, AEStronglyMeasurable
      (fun θ => herglotzRieszKernel 0 x (circleMap 0 1 θ) * (G (circleMap 0 1 θ) : ℂ))
      (volume.restrict (uIoc 0 (2 * π))) := fun x => by
    refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_) hGm
    simp only [herglotzRieszKernel_def, sub_zero]
    fun_prop
  have hint : ∀ x ∈ ball w₀ (δ / 2), IntervalIntegrable
      (fun θ => herglotzRieszKernel 0 x (circleMap 0 1 θ) * (G (circleMap 0 1 θ) : ℂ)) volume 0 (2 * π) := by
    intro x hx
    refine (hGn.const_mul ((1 + ‖x‖) / (δ / 2))).mono_fun' (hm x) (Eventually.of_forall fun θ => ?_)
    simp only [norm_mul]
    by_cases hθ : G (circleMap 0 1 θ) = 0
    · simp [hθ]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [herglotzRieszKernel_def, sub_zero, sub_zero, norm_div]
    refine div_le_div₀ (by positivity) ((norm_add_le _ _).trans ?_) (by positivity) (hfar x hx θ hθ)
    rw [hζ]
  refine ⟨fun w₁ hw₁ => ?_, fun w hw => ?_⟩
  · refine DifferentiableAt.differentiableWithinAt (HasDerivAt.differentiableAt
      (f' := Real.circleAverage (fun ζ => 2 * ζ / (ζ - w₁) ^ 2 * (G ζ : ℂ)) 0 1) ?_)
    simp only [Real.circleAverage_def]
    refine HasDerivAt.const_smul _ ?_
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x θ => herglotzRieszKernel 0 x (circleMap 0 1 θ) * (G (circleMap 0 1 θ) : ℂ))
      (F' := fun x θ => 2 * circleMap 0 1 θ / (circleMap 0 1 θ - x) ^ 2 * (G (circleMap 0 1 θ) : ℂ))
      (bound := fun θ => 2 / (δ / 2) ^ 2 * ‖(G (circleMap 0 1 θ) : ℂ)‖)
      (isOpen_ball.mem_nhds hw₁) (Eventually.of_forall hm) (hint w₁ hw₁)
      (AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop)) hGm)
      (Eventually.of_forall fun θ _ x hx => ?_) (hGn.const_mul _)
      (Eventually.of_forall fun θ _ x hx => ?_)).2
    · rw [norm_mul]
      by_cases hθ : G (circleMap 0 1 θ) = 0
      · simp [hθ]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_div, norm_mul, norm_pow, hζ, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := hfar x hx θ hθ
      gcongr
    · by_cases hθ : G (circleMap 0 1 θ) = 0
      · simp only [hθ, ofReal_zero, mul_zero]
        exact hasDerivAt_const _ _
      have h1 : circleMap 0 1 θ - x ≠ 0 :=
        norm_pos_iff.1 ((half_pos hδ).trans_le (hfar x hx θ hθ))
      have h3 := ((hasDerivAt_id' x).const_add (circleMap 0 1 θ)).div
        ((hasDerivAt_id' x).const_sub (circleMap 0 1 θ)) h1
      have h2 : HasDerivAt (fun x => herglotzRieszKernel 0 x (circleMap 0 1 θ))
          (2 * circleMap 0 1 θ / (circleMap 0 1 θ - x) ^ 2) x := by
        simpa [herglotzRieszKernel_def, sub_zero, sub_sub, ← two_mul, Pi.div_def] using h3
      exact h2.mul_const _
  · have hci : CircleIntegrable (fun ζ => herglotzRieszKernel 0 w ζ * (G ζ : ℂ)) 0 1 := hint w hw
    refine (reCLM.circleAverage_comp_comm hci).symm.trans ?_
    congr 1
    funext ζ
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    simp

/-! ### The difference of the means is the trace of a smooth function which vanishes on the good part -/

lemma exists_shift {d : ℂ → ℝ} (hd : HarmonicOnNhd d H) {C : ℝ} (hC : ∀ z ∈ H, |d z| ≤ C)
    {E : Set ℝ} (hE : E.Countable) {e : ℝ → ℝ} (he : ∀ x ∉ E, Tendsto d (𝓝[H] (x : ℂ)) (𝓝 (e x)))
    {N : Set ℝ} (hN : IsOpen N) (h0 : ∀ x ∈ N, e x = 0) {V : Set ℂ} (hVb : Bornology.IsBounded V)
    (hVN : ∀ x : ℝ, (x : ℂ) ∈ closure V → x ∈ N) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      (∀ x : ℝ, f x = 0) ∧ EqOn f d (V ∩ H) := by
  obtain ⟨hGi, hrep⟩ := poisson_rep hd hC hE he
  set G : ℂ → ℝ := fun ζ => e (yac ζ).re with hG
  set F : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ * (G ζ : ℂ)) 0 1
    with hF
  set Dt : ℂ → ℝ := fun z => (F (cay z)).re with hDt
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hsm : ∀ w₀ : ℂ, ∀ δ > 0, (∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - w₀‖ < δ → G ζ = 0) →
      ∀ z : ℂ, z + I ≠ 0 → cay z = w₀ → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Dt y := by
    intro w₀ δ hδ hz0 z hz hzw
    have hFa := (herglotz_avg hGi hδ hz0).1.analyticOnNhd isOpen_ball
    have h1 : ∀ᶠ y in 𝓝 z, y + I ≠ 0 :=
      (continuous_add_const I).continuousAt.eventually_ne hz
    have h2 : ∀ᶠ y in 𝓝 z, cay y ∈ ball w₀ (δ / 2) := by
      refine (analyticAt_cay hz).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
      rw [hzw]; exact mem_ball_self (half_pos hδ)
    filter_upwards [h1, h2] with y hy1 hy2
    have h3 : AnalyticAt ℂ (F ∘ cay) y := (hFa _ hy2).comp (analyticAt_cay hy1)
    exact reCLM.contDiff.contDiffAt.comp y ((h3.contDiffAt).restrict_scalars ℝ)
  have hzero_in : ∀ w : ℂ, ‖w‖ < 1 → ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - w‖ < 1 - ‖w‖ → G ζ = 0 := by
    intro w _ ζ hζ h
    have := norm_sub_norm_le ζ w
    linarith
  have hzero_bd : ∀ x ∈ N, ∃ δ > 0, ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - cay x‖ < δ → G ζ = 0 := by
    intro x hx
    have hx0 : (x : ℂ) + I ≠ 0 := add_I_ne (by simp)
    have h1 : cay x ≠ 1 := fun h => by
      rw [cay, div_eq_one_iff_eq hx0] at h
      have := congrArg Complex.im h
      norm_num at this
    have h2 : ContinuousAt (fun ζ => (yac ζ).re) (cay x) :=
      continuous_re.continuousAt.comp (analyticAt_yac h1).continuousAt
    have h3 : (fun ζ => (yac ζ).re) ⁻¹' N ∈ 𝓝 (cay x) :=
      h2.preimage_mem_nhds (hN.mem_nhds (by simpa [yac_cay hx0] using hx))
    obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhds_iff.1 h3
    exact ⟨δ, hδ, fun ζ _ h => h0 _ (h4 (by rwa [mem_ball, dist_eq_norm]))⟩
  have hDtH : ∀ z ∈ H, Dt z = d z := by
    intro z hz
    have hz' : 0 < z.im := hz
    have h1 := norm_cay_lt hz'
    have h2 := (herglotz_avg hGi (sub_pos.2 h1) (hzero_in _ h1)).2 (cay z)
      (mem_ball_self (half_pos (sub_pos.2 h1)))
    rw [hDt]
    refine h2.trans ?_
    rw [← hrep _ (mem_ball_zero_iff.2 h1), yac_cay (add_I_ne hz'.le)]
  have hDtR : ∀ x ∈ N, Dt x = 0 := by
    intro x hx
    obtain ⟨δ, hδ, h⟩ := hzero_bd x hx
    have h2 := (herglotz_avg hGi hδ h).2 (cay x) (mem_ball_self (half_pos hδ))
    rw [hDt]
    refine h2.trans ?_
    rw [Real.circleAverage_congr_sphere (f₂ := fun _ => (0 : ℝ)), Real.circleAverage_const]
    intro ζ hζ
    have hζ' : ‖ζ‖ = 1 := by simpa using hζ
    simp [poissonKernel_def, hζ', norm_cay_real]
  set A : Set ℂ := {z | ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Dt y} ∩
    {z | z.im ≠ 0 ∨ z.re ∈ N} with hA
  have hAo : IsOpen A := by
    refine IsOpen.inter (isOpen_setOfPred_eventually_nhds) ?_
    exact (isOpen_ne_fun Complex.continuous_im continuous_const).union (hN.preimage Complex.continuous_re)
  have hKc : IsCompact (closure (V ∩ H)) := (hVb.subset inter_subset_left).isCompact_closure
  have hKA : closure (V ∩ H) ⊆ A := by
    intro z hz
    have him : 0 ≤ z.im :=
      closure_minimal (fun y (hy : y ∈ V ∩ H) => (show 0 < y.im from hy.2).le)
        (isClosed_le continuous_const Complex.continuous_im) hz
    rcases him.lt_or_eq with h | h
    · have h1 := norm_cay_lt h
      exact ⟨hsm (cay z) _ (sub_pos.2 h1) (hzero_in _ h1) z (add_I_ne him) rfl, Or.inl h.ne'⟩
    · have hz' : (z.re : ℂ) = z := Complex.ext rfl (by rw [ofReal_im]; exact h)
      have hx : z.re ∈ N := hVN _ (by rw [hz']; exact closure_mono inter_subset_left hz)
      obtain ⟨δ, hδ, h2⟩ := hzero_bd _ hx
      rw [hz'] at h2
      exact ⟨hsm (cay z) δ hδ h2 z (add_I_ne him) rfl, Or.inr hx⟩
  obtain ⟨L, hLc, hKL, hLA⟩ := exists_compact_between hKc hAo hKA
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (modelWithCornersSelf ℝ ℂ)
    (n := (⊤ : ℕ∞)) (isOpen_interior (s := L)).isClosed_compl (isClosed_closure (s := V ∩ H))
    (disjoint_compl_left_iff_subset.2 hKL)
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := χ.contMDiff.contDiff
  have hχL : ∀ z ∉ L, χ z = 0 := fun z hz => hχ0 fun h => hz (interior_subset h)
  refine ⟨fun z => χ z * Dt z, ?_, ?_, fun x => ?_, fun z hz => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ L
    · exact hχs.contDiffAt.mul (hLA hz).1.self_of_nhds
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds hz] with y hy
    rw [hχL y hy, zero_mul]
  · exact HasCompactSupport.intro hLc fun z hz => by rw [hχL z hz, zero_mul]
  · by_cases hx : (x : ℂ) ∈ L
    · have : x ∈ N := by
        rcases (hLA hx).2 with h | h
        · exact absurd (ofReal_im x) h
        · simpa using h
      simp only [hDtR x this, mul_zero]
    simp only [hχL _ hx, zero_mul]
  · have h1 : χ z = 1 := hχ1 (subset_closure hz)
    simp only [h1, one_mul, hDtH z hz.2]

end IGBlueprint.PrintedIV.General
