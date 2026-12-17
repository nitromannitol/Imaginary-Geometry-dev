import IGBlueprint.Lib.N20_1InteriorLaw
import IGBlueprint.Lib.RMkResume

set_option autoImplicit false
noncomputable section

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1Z OneLaw OneRad OneUnique RMk RadTransfer

/-- Away from collision levels the force angle solves the ordinary boundary flow
at a translated clock. -/
theorem force_deriv_on_segment {r : Radial} (hG : Continuous r.oneGap)
    (hforce : ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.V 0 0 + cotInt r.oneGap t)
    {s T : ℝ≥0} (hs : 0 < s)
    (hb : ∀ t ≤ T, r.oneGap (s + t) ∈ Ioo 0 (2 * π)) :
    ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt (fun t : ℝ => r.V 0 (s + t.toNNReal))
      (Real.cot ((r.V 0 (s + t.toNNReal) - r.W (s + t.toNNReal)) / 2)) (Icc 0 (T : ℝ)) t := by
  intro t ht
  let f (u : ℝ) := Real.cot (r.oneGap u.toNNReal / 2)
  have hs₀ : 0 < (s : ℝ) := NNReal.coe_pos.2 hs
  have hn (u : ℝ) (hu : 0 ≤ u) : ((s : ℝ) + u).toNNReal = s + u.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ (by positivity)]
  have hti : t.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 ht.2
  have hai : IntervalIntegrable f volume 0 ((s : ℝ) + t) := by
    simpa only [NNReal.coe_add, Real.coe_toNNReal _ ht.1] using
      GapContraction.intervalIntegrable_cot hG (hforce (s + t.toNNReal)).1
  have hc : ContinuousAt f ((s : ℝ) + t) := by
    exact (GapFatou.continuousAt_cot_half (by rw [hn t ht.1]; exact hb _ hti)).comp
      (hG.comp continuous_real_toNNReal).continuousAt
  have hm : StronglyMeasurableAtFilter f (𝓝 ((s : ℝ) + t)) :=
    (show Measurable f from by
      let u (a : ℝ) := r.oneGap a.toNNReal / 2
      have hu : Continuous u := (hG.comp continuous_real_toNNReal).div_const 2
      simpa only [f, u, Pi.div_def, Function.comp_def, Real.cot_eq_cos_div_sin] using
        ((Real.continuous_cos.comp hu).measurable.div (Real.continuous_sin.comp hu).measurable)
    ).stronglyMeasurable.stronglyMeasurableAtFilter
  have hD := ((intervalIntegral.integral_hasDerivAt_right hai hm hc).const_add (r.V 0 0)).comp t
    ((hasDerivAt_id t).const_add (s : ℝ))
  have hD' : HasDerivWithinAt (fun u : ℝ => r.V 0 0 + ∫ v in (0 : ℝ)..(s : ℝ) + u, f v)
      (f ((s : ℝ) + t)) (Icc 0 (T : ℝ)) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using hD.hasDerivWithinAt
  have hEq (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) :
      r.V 0 0 + (∫ v in (0 : ℝ)..(s : ℝ) + u, f v) = r.V 0 (s + u.toNNReal) := by
    simpa only [cotInt, f, NNReal.coe_add, Real.coe_toNNReal _ hu.1] using
      (hforce (s + u.toNNReal)).2.symm
  have h := hD'.congr (fun u hu => (hEq u hu).symm) (hEq t ht).symm
  simpa only [f, hn t ht.1, Radial.oneGap] using h

/-- The shifted chain at a record stop is valid almost surely. -/
theorem ae_valid_rest_at_recordStop {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (OneRadial q ρ μ w x) Radial.past τ) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, (r.rest (τ r)).valid := by
  obtain ⟨P, hP, hB, hP0⟩ := exists_wiener
  have hBm := measurable_canonBM0
  have hBc := continuous_canonBM0
  have hrad : OneRadial q ρ μ w x = P.map (radProc q ρ μ w x canonBM0) :=
    radial_eq_map hρ hx hB hBm hBc canonBM0_zero
  obtain ⟨hτa, hτk⟩ := hτ
  have hτ₀ := hτa.measurable_mk
  have heq := hτa.ae_eq_mk
  have hk₀ (t : ℝ≥0) : Known (P.map (radProc q ρ μ w x canonBM0))
      (observed fun r : Radial => r.past t) {r | hτa.mk τ r ≤ t} := by
    obtain ⟨S, hS, hSe⟩ := hτk t
    refine ⟨S, hS, ?_⟩
    rw [← hrad]
    filter_upwards [hSe, heq] with r h1 h2
    simpa only [← h2] using h1
  have hT := isStoppingTime_comp hB hBm hBc hρ hx hτ₀ hk₀
  have hA := ae_valid_rest (μ := μ) (w := w) hq hρ hx hB hBm hBc hT
  have hB' : ∀ᵐ r ∂OneRadial q ρ μ w x, (r.rest (hτa.mk τ r)).valid :=
    ae_radial_of_ae hq hρ hx hB hP0 (p := fun r => (r.rest (hτa.mk τ r)).valid) hA
  filter_upwards [hB', heq] with r hr he
  rwa [← he] at hr

/-- A record stop yields a generated shifted chain at every finite time. -/
theorem ae_generated_rest_at_recordStop {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (OneRadial q ρ μ w x) Radial.past τ) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ t, diskGenerated (RadSew.shiftW r.W (τ r)) t := by
  filter_upwards [ae_valid_rest_at_recordStop hq hρ hx hτ,
    N20_1G.good hq (μ := μ) (w := w) hρ hx] with r hr hg t
  have hl : (r.rest (τ r)).life = ⊤ := by simp [Radial.rest, hg.1]
  exact hr.2 t (by rw [hl]; exact ENNReal.coe_lt_top)

theorem ae_generated_rest_at_const {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) (s : ℝ≥0) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ t, diskGenerated (RadSew.shiftW r.W s) t := by
  apply ae_generated_rest_at_recordStop hq hρ hx (τ := fun _ => s)
  refine ⟨aemeasurable_const, fun t => ⟨{r : Radial | s ≤ t}, MeasurableSet.const _, ?_⟩⟩
  exact ae_of_all _ fun _ => Iff.rfl

end IGBlueprint.Lib.N20_1
