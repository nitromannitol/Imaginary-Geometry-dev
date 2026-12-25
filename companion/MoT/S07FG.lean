import MoT.S07FE

/-! # S07F, file G: the phase is independent of the whole gap; collisions have length zero; the cotangent is
integrable on bounded intervals -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0
open scoped NNReal Real ENNReal

namespace MoT.S07F

variable {k w : ℝ}

/-- **(b) The phase at a fixed time is uniform and independent of the whole gap path.** In the library's
construction the phase is an independent uniform seed turned by a function of the noise, and the gap is a function
of the noise. -/
theorem phase_indep (hk : 0 < k) (hw : 0 < w) (s : ℝ) :
    HasLawOn (wpLaw k (w - 2) 0) (fun a => (a.phase (w - 2) s, a.X))
      (uniformPhase.prod ((wpLaw k (w - 2) 0).map PlaneRay.X)) := by
  have hρ : -2 < w - 2 := by linarith
  have := circleAngleLaw_probability
  obtain ⟨R, hR, hc, he, -, hg⟩ := exists_entranceRay_version (μ := 0) hk hρ wien_bm wien_zero
  have hlaw : wpLaw k (w - 2) 0 = ((wien.prod wien).prod circleAngleLaw).map R :=
    planeLaw_unique hk hρ (planeLaw hk hw) (entranceRay_planeLaw hk hρ wien_bm wien_zero hR hc he hg)
  rw [hlaw]
  let B := wien.prod wien
  let Q := B.prod circleAngleLaw
  let X (b : QuantumZipper.RS.CPath × QuantumZipper.RS.CPath) := entranceGap k (w - 2) 0 bilateralNoise b
  let c (b : QuantumZipper.RS.CPath × QuantumZipper.RS.CPath) : AddCircle fullTurn :=
    (phaseIncrement k (w - 2) 0 (fun t => bilateralNoise t b) s : ℝ)
  let T (p : EntranceSample) : EntranceSample := (p.1, p.2 + c p.1)
  let V (p : EntranceSample) := (circlePhase p.2, X p.1)
  have hX : Measurable X := measurable_entranceGap hρ measurable_bilateralNoise continuous_bilateralNoise
  have hcm : Measurable c := AddCircle.measurable_mk'.comp (measurable_phaseIncrement k (w - 2) 0 s)
  have hm : Measurable T := measurable_fst.prodMk (measurable_snd.add (hcm.comp measurable_fst))
  have hV : Measurable V := (measurable_circlePhase.comp measurable_snd).prodMk (hX.comp measurable_fst)
  have hphase : Measurable (fun a : PlaneRay => (a.phase (w - 2) s, a.X)) :=
    (measurable_fst.comp (measurable_plane_phase_gap (w - 2) s)).prodMk measurable_planeX
  refine ⟨hphase.aemeasurable, ?_⟩
  rw [Measure.map_map hphase hR, Measure.map_map measurable_planeX hR]
  have hEq : (fun a : PlaneRay => (a.phase (w - 2) s, a.X)) ∘ R =ᵐ[Q] V ∘ T := by
    filter_upwards [he] with p hp
    change ((R p).phase (w - 2) s, (R p).X) = V (T p)
    rw [hp, rawEntranceRay_phase]
    rfl
  have hEq' : PlaneRay.X ∘ R =ᵐ[Q] X ∘ Prod.fst := by
    filter_upwards [he] with p hp
    change (R p).X = X p.1
    rw [hp]
    rfl
  have hgap : Q.map (PlaneRay.X ∘ R) = B.map X := by
    rw [Measure.map_congr hEq', ← Measure.map_map hX measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  change Q.map _ = uniformPhase.prod (Q.map (PlaneRay.X ∘ R))
  rw [hgap, Measure.map_congr hEq, ← Measure.map_map hV hm, map_addCircle_random_shift hcm]
  change (B.prod circleAngleLaw).map (Prod.swap ∘ Prod.map X circlePhase) = _
  rw [← Measure.map_map measurable_swap (hX.prodMap measurable_circlePhase),
    ← Measure.map_prod_map _ _ hX measurable_circlePhase, circleAngleLaw_map_phase]
  have := uniformPhase_prob
  have : IsProbabilityMeasure (B.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  exact Measure.prod_swap

open scoped Classical in
theorem measurableSet_contX : MeasurableSet {a : PlaneRay | Continuous a.X} := by
  have h : Measurable (fun a : PlaneRay => decide (Continuous a.X)) :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp measurable_planeTuple
  have h1 := h (measurableSet_singleton true)
  have e : {a : PlaneRay | Continuous a.X} = (fun a : PlaneRay => decide (Continuous a.X)) ⁻¹' {true} := by ext a; simp
  rw [e]; exact h1

open scoped Classical in
/-- The gap, set to `0` where it is not continuous. -/
def gapC (a : PlaneRay) (t : ℝ) : ℝ := if Continuous a.X then a.X t else 0

theorem gapC_eq {a : PlaneRay} (h : Continuous a.X) (t : ℝ) : gapC a t = a.X t := by
  classical
  simp [gapC, h]

theorem measurable_gapC : Measurable (Function.uncurry gapC) := by
  classical
  have h : Measurable (Function.uncurry fun (t : ℝ) (a : PlaneRay) => gapC a t) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun a => ?_) (fun t => ?_)
    · by_cases h : Continuous a.X
      · simp only [gapC, h, ite_true]
      · simp only [gapC, h, ite_false, continuous_const]
    · exact Measurable.ite measurableSet_contX ((measurable_pi_apply t).comp measurable_planeX) measurable_const
  exact h.comp measurable_swap

/-- The set of collision times has length zero. -/
theorem ae_null (hk : 0 < k) (hw : 0 < w) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0, volume {t | a.X t = 0 ∨ a.X t = 2 * π} = 0 := by
  have := (planeLaw hk hw).1
  have hm : MeasurableSet {z : PlaneRay × ℝ | gapC z.1 z.2 ∈ Ioo 0 (2 * π)} := measurable_gapC measurableSet_Ioo
  have hc := ae_gap_mem hk hw
  have h1 : ∀ᵐ t : ℝ, ∀ᵐ a ∂wpLaw k (w - 2) 0, gapC a t ∈ Ioo 0 (2 * π) := ae_of_all _ fun t => by
    filter_upwards [hc, ae_Ioo hk hw t] with a ha h
    rwa [gapC_eq ha.1]
  have h2 := (Measure.ae_ae_comm (p := fun (a : PlaneRay) (t : ℝ) => gapC a t ∈ Ioo 0 (2 * π)) hm).2 h1
  filter_upwards [hc, h2] with a ha h
  refine measure_mono_null (t := {t | gapC a t ∉ Ioo 0 (2 * π)}) (fun t ht hn => ?_) (ae_iff.1 h)
  rw [gapC_eq ha.1] at hn
  rcases ht with ht | ht
  · exact lt_irrefl _ (ht ▸ hn.1)
  · exact lt_irrefl _ (ht ▸ hn.2)

theorem measurable_cot_half : Measurable fun x : ℝ => Real.cot (x / 2) := by
  simp_rw [Real.cot_eq_cos_div_sin]
  exact (Real.measurable_cos.comp (measurable_id.div_const 2)).div (Real.measurable_sin.comp (measurable_id.div_const 2))

/-- The cotangent is integrable for the stationary law: density times cotangent is a multiple of the derivative
of the density, which has one sign on each half of the interval. -/
theorem integrable_cot (hk : 0 < k) (hw : 0 < w) : Integrable (fun x => Real.cot (x / 2)) (gapLaw k (w - 2) 0) := by
  have hρ : -2 < w - 2 := by linarith
  have hπ := Real.pi_pos
  let D := gapDensity k (w - 2) 0
  have hD : Continuous D := continuous_gapDensity (μ := 0) hk hρ
  let D' (x : ℝ) := D x * ((w - 2 + 2) / k * Real.cot (x / 2) - 2 * 0)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 (2 * π)) : HasDerivAt D (D' x) x := hasDerivAt_gapDensity hk hx
  have hDp (x : ℝ) (hx : x ∈ Ioo 0 (2 * π)) : 0 < D x := gapDensity_pos _ _ _ hx
  have hc : 0 < (w - 2 + 2) / k := by rw [show w - 2 + 2 = w by ring]; positivity
  have i1 : IntegrableOn D' (Ioc 0 π) := intervalIntegral.integrableOn_deriv_of_nonneg hD.continuousOn
    (fun x hx => hd x ⟨hx.1, by linarith [hx.2]⟩) (fun x hx => by
      have : 0 ≤ Real.cot (x / 2) := by
        rw [Real.cot_eq_cos_div_sin]
        exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2]))
      have h0 := (hDp x ⟨hx.1, by linarith [hx.2]⟩).le
      simp only [D']
      have := mul_nonneg hc.le this
      exact mul_nonneg h0 (by linarith))
  have i2 : IntegrableOn (fun x => -D' x) (Ioc π (2 * π)) := intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun x => -D x) hD.neg.continuousOn (fun x hx => (hd x ⟨by linarith [hx.1], hx.2⟩).neg) (fun x hx => by
      have : 0 ≤ -Real.cot (x / 2) := by
        rw [Real.cot_eq_cos_div_sin, ← neg_div]
        exact div_nonneg (neg_nonneg.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hx.1]) (by linarith [hx.2])))
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2]))
      have h0 := (hDp x ⟨by linarith [hx.1], hx.2⟩).le
      have h3 := mul_nonneg h0 (mul_nonneg hc.le this)
      simp only [D']
      linarith)
  have i3 : IntegrableOn D' (Ioo 0 (2 * π)) := by
    have i2' : IntegrableOn D' (Ioc π (2 * π)) := by simpa using i2.neg
    have := i1.union i2'
    rw [Ioc_union_Ioc_eq_Ioc hπ.le (by linarith)] at this
    exact this.mono_set Ioo_subset_Ioc_self
  have i4 : IntegrableOn (fun x => D x * Real.cot (x / 2)) (Ioo 0 (2 * π)) := by
    refine (i3.const_mul ((w - 2 + 2) / k)⁻¹).congr (ae_of_all _ fun x => ?_)
    have : (w - 2 + 2) / k ≠ 0 := hc.ne'
    simp only [D', mul_zero, sub_zero]
    rw [mul_left_comm (D x), ← mul_assoc, inv_mul_cancel₀ this, one_mul]
  let ν := weight (volume.restrict (Ioo 0 (2 * π))) D
  have hN : gapLaw k (w - 2) 0 = (ν univ)⁻¹ • ν := rfl
  have hmass := (gapLaw_probability (μ := 0) hk hρ).1.measure_univ
  rw [hN, Measure.smul_apply, smul_eq_mul] at hmass
  have hν₀ : ν univ ≠ 0 := fun h => by simp [h] at hmass
  rw [hN]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 hν₀)
  change Integrable _ ((volume.restrict (Ioo 0 (2 * π))).withDensity fun x => ENNReal.ofReal (D x))
  rw [integrable_withDensity_iff_integrable_smul' hD.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine i4.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [ENNReal.toReal_ofReal (hDp x hx).le, smul_eq_mul]

/-- **(d) The cotangent of half the gap is integrable on bounded intervals.** -/
theorem ae_cot (hk : 0 < k) (hw : 0 < w) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ s t : ℝ, IntervalIntegrable (fun u => Real.cot (a.X u / 2)) volume s t := by
  have := (planeLaw hk hw).1
  have hc := ae_gap_mem hk hw
  let f (z : PlaneRay × ℝ) : ℝ≥0∞ := ‖Real.cot (gapC z.1 z.2 / 2)‖ₑ
  have hf : Measurable f := (measurable_cot_half.comp measurable_gapC).enorm
  have h1 (u : ℝ) : ∫⁻ a, f (a, u) ∂wpLaw k (w - 2) 0 = ∫⁻ x, ‖Real.cot (x / 2)‖ₑ ∂gapLaw k (w - 2) 0 := by
    rw [← map_eval hk hw u, lintegral_map measurable_cot_half.enorm (measurable_X_at u)]
    refine lintegral_congr_ae ?_
    filter_upwards [hc] with a ha
    simp only [f, gapC_eq ha.1]
  have h2 (n : ℕ) : ∀ᵐ a ∂wpLaw k (w - 2) 0, ∫⁻ u in Icc (-(n : ℝ)) n, f (a, u) < ⊤ := by
    refine ae_lt_top hf.lintegral_prod_right' ?_
    rw [lintegral_lintegral_swap hf.aemeasurable]
    simp_rw [h1]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (integrable_cot hk hw).2.ne (by simp)
  filter_upwards [hc, ae_all_iff.2 h2] with a ha h s t
  obtain ⟨n, hn⟩ := exists_nat_ge (max |s| |t|)
  have hi : IntegrableOn (fun u => Real.cot (a.X u / 2)) (Icc (-(n : ℝ)) n) := by
    refine ⟨(measurable_cot_half.comp ha.1.measurable).aestronglyMeasurable, ?_⟩
    have := h n
    simp only [f, gapC_eq ha.1] at this
    exact this
  have hs := abs_le.1 ((le_max_left _ _).trans hn)
  have ht := abs_le.1 ((le_max_right _ _).trans hn)
  exact (hi.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

end MoT.S07F
