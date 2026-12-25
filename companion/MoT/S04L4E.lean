import MoT.S04L4C
import MoT.S04L4D

/-!
# L4, part E: the radial function of a path on `ℂ`; the change of chart; the field as a function of the two parts

`Tme f`: the function `f(log|z|)` is locally integrable on the whole plane, `0` included. This holds almost surely for both charts, and it is what
the change of chart needs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L4

open Anc

variable {U : Window} {G : ℂ → ℂ → ℝ} {v d : ℝ}

/-- `f(log|z|)` is locally integrable on `ℂ`. -/
def Tme (f : C(ℝ, ℝ)) : Prop := LocallyIntegrable fun z : ℂ => f (Real.log ‖z‖)

theorem loc_log : LocallyIntegrable fun z : ℂ => Real.log ‖z‖ := QuantumZipper.K3.locallyIntegrable_log_norm

theorem int_test {g : ℂ → ℝ} (hg : LocallyIntegrable g) (φ : Test U) : Integrable fun z => g z * φ z := by
  have h := hg.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  exact h.congr (ae_of_all _ fun z => by simp only [smul_eq_mul]; ring)

/-- The radial field on a test. -/
theorem radField_apply (γ : ℝ) {f : C(ℝ, ℝ)} (hf : Tme f) (Y : Fld U) (φ : Test U) :
    radField γ f Y φ = Y φ + ((∫ z, f (Real.log ‖z‖) * φ z) - Q γ * ∫ z, Real.log ‖z‖ * φ z) := by
  have h1 : LocallyIntegrable fun z : ℂ => f (Real.log ‖z‖) - Q γ * Real.log ‖z‖ := hf.sub (loc_log.smul (Q γ))
  show Y φ + regular U _ φ = _
  rw [Lib.N25_2.regular_apply (h1.locallyIntegrableOn _), ← integral_const_mul, ← integral_sub (int_test hf φ) ((int_test loc_log φ).const_mul _)]
  congr 1; congr 1; funext z; ring

theorem shift_apply (h : Fld U) (c : ℝ) (φ : Test U) : shift h c φ = h φ + c * ∫ z, φ z := by
  show h φ + regular U _ φ = _
  rw [Lib.N25_2.regular_apply ((locallyIntegrable_const c).locallyIntegrableOn _), integral_const_mul]

theorem int_mass (φ : Test U) : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

/-- **The change of chart** `z ↦ e^T z`. -/
theorem chart_eq (γ : ℝ) {T : ℝ} (hc : Conf (mulChart (Real.exp T)) U U) {f : C(ℝ, ℝ)} (hf : Tme f) (a : ℝ) (hf' : Tme (shR (T, a, f))) (Y : Fld U) :
    chg γ U (mulChart (Real.exp T)) (shift (radField γ f Y) (-a)) = radField γ (shR (T, a, f)) (dil U T Y) := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  obtain ⟨ψ, hψ, he⟩ := S03F3.push_eval hc φ
  have hcor : ∀ z, corr γ (mulChart (Real.exp T)) z = Q γ * T := fun z => by
    have : deriv (mulChart (Real.exp T)) z = Real.exp T := by
      show deriv (fun z : ℂ => ((Real.exp T : ℝ) : ℂ) * z) z = _
      simp
    unfold corr
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos T), Real.log_exp]
  have hlog : ∀ z : ℂ, z ≠ 0 → Real.log ‖mulChart (Real.exp T) z‖ = T + Real.log ‖z‖ := fun z hz => by
    show Real.log ‖((Real.exp T : ℝ) : ℂ) * z‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos T),
      Real.log_mul (Real.exp_pos T).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]
  unfold chg
  rw [hψ.apply hc.diff hc.inj hc.maps (hc.corr_cont γ), shift_apply, radField_apply γ hf, radField_apply γ hf']
  rw [show dil U T Y φ = Y ψ from he Y, hψ.integral hc.diff hc.inj hc.maps fun z => f (Real.log ‖z‖),
    hψ.integral hc.diff hc.inj hc.maps fun z => Real.log ‖z‖]
  have hm : ∫ z, ψ z = ∫ z, φ z := by simpa using hψ.integral hc.diff hc.inj hc.maps fun _ => 1
  have hI := int_mass φ
  have e1 : ∫ z, f (Real.log ‖mulChart (Real.exp T) z‖) * φ z = (∫ z, shR (T, a, f) (Real.log ‖z‖) * φ z) + a * ∫ z, φ z := by
    rw [← integral_const_mul, ← integral_add (int_test hf' φ) (hI.const_mul a)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    rw [hlog z hz]
    show f (T + Real.log ‖z‖) * φ z = (f (T + Real.log ‖z‖) - a) * φ z + a * φ z
    ring
  have e2 : ∫ z, Real.log ‖mulChart (Real.exp T) z‖ * φ z = (∫ z, Real.log ‖z‖ * φ z) + T * ∫ z, φ z := by
    rw [← integral_const_mul, ← integral_add (int_test loc_log φ) (hI.const_mul T)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    rw [hlog z hz]; ring
  have e3 : ∫ z, corr γ (mulChart (Real.exp T)) z * φ z = Q γ * T * ∫ z, φ z := by
    simp only [hcor]; rw [integral_const_mul]
  rw [hm, e1, e2, e3]; ring

/-- Local integrability is kept by the recentering. -/
theorem Tme.shR {f : C(ℝ, ℝ)} (hf : Tme f) (T a : ℝ) : Tme (shR (T, a, f)) := by
  have he : ((Real.exp T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne'
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ _ he
  have h2 : (fun z : ℂ => Real.exp T • z) = e := by funext z; exact Complex.real_smul
  have h3 := Measure.map_addHaar_smul (volume : Measure ℂ) (Real.exp_pos T).ne'
  have h3 : (volume : Measure ℂ).map e = ENNReal.ofReal |(Real.exp T ^ Module.finrank ℝ ℂ)⁻¹| • volume := by rw [← h2]; exact h3
  have h1 : LocallyIntegrable (fun z : ℂ => f (Real.log ‖e z‖)) := by
    refine (locallyIntegrable_map_homeomorph e (f := fun z : ℂ => f (Real.log ‖z‖)) (μ := volume)).1 ?_
    rw [h3]
    intro z
    obtain ⟨V, hV, hi⟩ := hf z
    refine ⟨V, hV, ?_⟩
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact Integrable.smul_measure hi ENNReal.ofReal_ne_top
  refine (h1.sub (locallyIntegrable_const a)).congr ?_
  filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
  show f (Real.log ‖((Real.exp T : ℝ) : ℂ) * z‖) - a = f (T + Real.log ‖z‖) - a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos T),
    Real.log_mul (Real.exp_pos T).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]

/-! ## Almost every path is locally integrable -/

theorem tme_iff {f : C(ℝ, ℝ)} : Tme f ↔ ∀ R : ℕ, IntegrableOn (fun z : ℂ => f (Real.log ‖z‖)) (Metric.ball 0 R) :=
  ⟨fun h R => (h.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) R)).mono_set Metric.ball_subset_closedBall, S03F3.loc_of_ball⟩

theorem measurableSet_tme : MeasurableSet {f : C(ℝ, ℝ) | Tme f} := by
  have e : {f : C(ℝ, ℝ) | Tme f} = ⋂ R : ℕ, {f : C(ℝ, ℝ) | IntegrableOn (fun z : ℂ => f (Real.log ‖z‖)) (Metric.ball 0 R)} := by
    ext f; rw [mem_iInter]; exact tme_iff
  rw [e]
  refine MeasurableSet.iInter fun R => ?_
  have h : Measurable fun p : C(ℝ, ℝ) × ℂ => p.1 (Real.log ‖p.2‖) :=
    S03F3.measurable_evalP.comp (measurable_fst.prodMk (S03F3.measurable_logn.comp measurable_snd))
  exact measurableSet_integrable (f := fun (f : C(ℝ, ℝ)) (z : ℂ) => f (Real.log ‖z‖)) h.stronglyMeasurable

/-- The logarithm near `0`, as a time. -/
def lt0 (z : ℂ) : ℝ≥0 := (-Real.log ‖z‖).toNNReal

theorem measurable_lt0 : Measurable lt0 := S03F3.measurable_logn.neg.real_toNNReal

/-- A path is locally integrable if its left half is. -/
theorem tme_two (p : HalfPath) {r : HalfPath} (h : LocallyIntegrable fun z => r (lt0 z)) : Tme (two (p, r)) := by
  have hc : Continuous fun z : ℂ => p (Real.log ‖z‖).toNNReal := by
    have : (fun z : ℂ => p (Real.log ‖z‖).toNNReal) = fun z => p (Real.posLog ‖z‖).toNNReal := by
      funext z
      congr 1
      refine NNReal.coe_injective ?_
      rw [Real.coe_toNNReal', Real.coe_toNNReal _ Real.posLog_nonneg, Real.posLog, max_comm]
    rw [this]
    exact p.continuous.comp (continuous_real_toNNReal.comp (Real.continuous_posLog.comp continuous_norm))
  exact hc.locallyIntegrable.sub h

/-- For Brownian motion. -/
theorem ae_loc_wiener : ∀ᵐ b ∂twoSided, LocallyIntegrable fun z => b.2.1 0 (lt0 z) := by
  obtain ⟨r, -, hr⟩ := S03F3.exists_rad zero_le_one ⊤
  have h1 : ∀ᵐ b ∂twoSided, Tme (S03F3.radPath 1 b) := by
    have := ae_of_ae_map (S03F3.measurable_radPath 1).aemeasurable hr
    exact this.mono fun b hb => tme_iff.2 hb.1
  filter_upwards [h1] with b hb
  have h2 := (LocallyIntegrable.indicator hb (isCompact_closedBall (0 : ℂ) 1).measurableSet).add
    (locallyIntegrable_const (b.2.1 0 0))
  refine h2.congr (ae_of_all _ fun z => ?_)
  show (Metric.closedBall (0 : ℂ) 1).indicator (fun z : ℂ => S03F3.radPath 1 b (Real.log ‖z‖)) z + b.2.1 0 0 = b.2.1 0 (lt0 z)
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
  · rw [indicator_of_mem hz]
    have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (by simpa using hz)
    show √1 * ((b.1 (Real.log ‖z‖).toNNReal - b.1 0) + (b.2.1 0 (lt0 z) - b.2.1 0 0)) + b.2.1 0 0 = _
    rw [Real.toNNReal_of_nonpos hl, Real.sqrt_one]; ring
  · rw [indicator_of_notMem hz]
    have hl : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (by simpa using (not_le.1 fun h => hz (by simpa using h)).le)
    rw [show lt0 z = 0 from Real.toNNReal_of_nonpos (neg_nonpos.2 hl), zero_add]

theorem ae_loc : ∀ᵐ w ∂wiener, LocallyIntegrable fun z => (w : HalfPath) (lt0 z) := by
  have e : ∀ w : HalfPath, (LocallyIntegrable fun z => w (lt0 z)) ↔ ∀ R : ℕ, IntegrableOn (fun z => w (lt0 z)) (Metric.ball 0 R) := fun w =>
    ⟨fun h R => (h.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) R)).mono_set Metric.ball_subset_closedBall, S03F3.loc_of_ball⟩
  have hS : MeasurableSet {w : HalfPath | LocallyIntegrable fun z => w (lt0 z)} := by
    have e' : {w : HalfPath | LocallyIntegrable fun z => w (lt0 z)} =
        ⋂ R : ℕ, {w : HalfPath | IntegrableOn (fun z => w (lt0 z)) (Metric.ball 0 R)} := by
      ext w; rw [mem_iInter]; exact e w
    rw [e']
    refine MeasurableSet.iInter fun R => ?_
    have h : Measurable fun p : HalfPath × ℂ => p.1 (lt0 p.2) :=
      measurable_eval_path.comp (measurable_fst.prodMk (measurable_lt0.comp measurable_snd))
    exact measurableSet_integrable (f := fun (w : HalfPath) (z : ℂ) => w (lt0 z)) h.stronglyMeasurable
  have hM : MeasurePreserving (fun b : TwoSided => b.2.1 0) twoSided wiener :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) 0).comp S04B1.measurePreserving_fst₃
  rw [← hM.map_eq]
  exact (ae_map_iff hM.measurable.aemeasurable hS).2 ae_loc_wiener

theorem ae_loc3 : ∀ᵐ b ∂twoSided, (LocallyIntegrable fun z => b.1 (lt0 z)) ∧ ∀ i, LocallyIntegrable fun z => b.2.1 i (lt0 z) := by
  refine (S04B1.measurePreserving_fst₁.quasiMeasurePreserving.ae ae_loc).and (ae_all_iff.2 fun i => ?_)
  exact ((measurePreserving_eval (fun _ : Fin 3 => wiener) i).comp S04B1.measurePreserving_fst₃).quasiMeasurePreserving.ae ae_loc

theorem loc_time : LocallyIntegrable fun z => ((lt0 z : ℝ≥0) : ℝ) := by
  refine loc_log.mono (measurable_coe_nnreal_real.comp measurable_lt0).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  show ((-Real.log ‖z‖).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal']
  exact max_le (neg_le_abs _) (abs_nonneg _)

/-- For the drifted motion. -/
theorem loc_lin {w : HalfPath} (h : LocallyIntegrable fun z => w (lt0 z)) (v d : ℝ) : LocallyIntegrable fun z => S04L1.lin v d 0 w (lt0 z) := by
  have := ((locallyIntegrable_const (0 : ℝ)).add (h.smul (√v))).add (loc_time.smul d)
  exact this

theorem loc_norm {g : ℂ → ℝ} (h : LocallyIntegrable g) : LocallyIntegrable fun z => ‖g z‖ :=
  h.mono h.aestronglyMeasurable.norm (ae_of_all _ fun _ => (norm_norm _).le)

theorem sqrt_three (A B C : ℝ) : √(A ^ 2 + |B| ^ 2 + |C| ^ 2) ≤ |A| + |B| + |C| := by
  have hA := abs_nonneg A
  have hB := abs_nonneg B
  have hC := abs_nonneg C
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  rw [← sq_abs A]
  nlinarith [mul_nonneg hA hB, mul_nonneg hA hC, mul_nonneg hB hC]

/-- For the conditioned motion. -/
theorem loc_cond (hv : 0 ≤ v) (d : ℝ) {b : Fin 3 → HalfPath} (h : ∀ i, LocallyIntegrable fun z => b i (lt0 z)) :
    LocallyIntegrable fun z => S04B1.rPath v d b (lt0 z) := by
  have h0 := loc_lin (h 0) v d
  have hg := ((loc_norm h0).add (loc_norm ((h 1).smul (√v)))).add (loc_norm ((h 2).smul (√v)))
  refine hg.mono (((S04B1.rPath v d b).continuous.measurable.comp measurable_lt0).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  show ‖√((√v * b 0 (lt0 z) + d * (lt0 z : ℝ)) ^ 2 + v * b 1 (lt0 z) ^ 2 + v * b 2 (lt0 z) ^ 2)‖ ≤
    ‖|0 + √v * b 0 (lt0 z) + d * (lt0 z : ℝ)| + |√v * b 1 (lt0 z)| + |√v * b 2 (lt0 z)|‖
  rw [zero_add]
  set A := √v * b 0 (lt0 z) + d * (lt0 z : ℝ)
  have e1 : v * b 1 (lt0 z) ^ 2 = |√v * b 1 (lt0 z)| ^ 2 := by rw [sq_abs, mul_pow, Real.sq_sqrt hv]
  have e2 : v * b 2 (lt0 z) ^ 2 = |√v * b 2 (lt0 z)| ^ 2 := by rw [sq_abs, mul_pow, Real.sq_sqrt hv]
  have e3 : √(A ^ 2 + v * b 1 (lt0 z) ^ 2 + v * b 2 (lt0 z) ^ 2) ≤ |A| + |√v * b 1 (lt0 z)| + |√v * b 2 (lt0 z)| := by
    rw [e1, e2]; exact sqrt_three _ _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact e3.trans (Real.norm_eq_abs _ ▸ le_abs_self _)

theorem ae_tme_hp (hv : 0 ≤ v) (d : ℝ) : ∀ᵐ b ∂twoSided, Tme (two (hp v d b)) :=
  ae_loc3.mono fun _ h => tme_two _ (loc_cond hv d h.2)

theorem ae_tme_hz (v d : ℝ) : ∀ᵐ b ∂twoSided, Tme (two (hz v d b)) := by
  refine ae_loc3.mono fun b h => tme_two _ (loc_lin (w := -b.1) ?_ v d)
  exact h.1.neg

end MoT.S04L4
