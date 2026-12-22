import IGBlueprint.S34InwardData

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

theorem inv_le_cot_half {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π/2) : y⁻¹ ≤ Real.cot (y/2) := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin (y/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs' : Real.sin (y/2) ≤ y/2 := Real.sin_le (by linarith)
  have hc : 1/2 ≤ Real.cos (y/2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [Real.cot_eq_cos_div_sin, le_div_iff₀ hs]
  calc y⁻¹ * Real.sin (y/2) ≤ y⁻¹ * (y/2) :=
        mul_le_mul_of_nonneg_left hs' (inv_nonneg.2 h0.le)
    _ = 1/2 := by field_simp
    _ ≤ Real.cos (y/2) := hc

theorem cot_pi_sub' (t : ℝ) : Real.cot (π - t) = -Real.cot t := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    neg_div]

theorem inv_add_inv_le_cot {x : ℝ} (h0 : 0 < x) (h1 : x < 2*π) :
    x⁻¹ + (2*π-x)⁻¹ ≤ 4/π + |Real.cot (x/2)| := by
  have hπ := Real.pi_pos
  have h4 : π⁻¹ ≤ 4/π := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hπ.le
  rcases le_or_gt x (π/2) with hx | hx
  · have ha : x⁻¹ ≤ |Real.cot (x/2)| := (inv_le_cot_half h0 hx).trans (le_abs_self _)
    have hb : (2*π-x)⁻¹ ≤ π⁻¹ := inv_anti₀ hπ (by linarith)
    linarith
  rcases le_or_gt (3*π/2) x with hx' | hx'
  · have ha : (2*π-x)⁻¹ ≤ Real.cot ((2*π-x)/2) :=
      inv_le_cot_half (by linarith) (by linarith)
    rw [show (2*π-x)/2 = π - x/2 by ring, cot_pi_sub'] at ha
    have ha' : (2*π-x)⁻¹ ≤ |Real.cot (x/2)| := ha.trans (neg_le_abs _)
    have hb : x⁻¹ ≤ π⁻¹ := inv_anti₀ hπ (by linarith)
    linarith
  · have ha : x⁻¹ ≤ (π/2)⁻¹ := inv_anti₀ (by linarith) hx.le
    have hb : (2*π-x)⁻¹ ≤ (π/2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have hc : (π/2)⁻¹ + (π/2)⁻¹ = 4/π := by field_simp; ring
    have hd := abs_nonneg (Real.cot (x/2))
    linarith

/-- 34.2/22. -/
theorem InteriorBV (r : Radial) (T : ℝ≥0)
    (hg : separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal))
    (hv : LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0)) :
    let X := fun u : ℝ => r.W u.toNNReal - r.V 0 u.toNNReal
    IntegrableOn (fun u => if X u ∈ Ioo 0 fullTurn then
      (X u)⁻¹ + (fullTurn-X u)⁻¹ else 0) (Icc 0 (T:ℝ)) ∧
    IntervalIntegrable (fun u => Real.cot ((fullTurn-X u)/2)) volume 0 T := by
  intro X
  set V : ℝ → ℝ := fun t => r.V 0 t.toNNReal with hVdef
  have hπ := Real.pi_pos
  have hT : (0:ℝ) ≤ T := T.2
  have hbv : BoundedVariationOn V (uIcc 0 (T:ℝ)) := by
    have h := hv 0 (T:ℝ) (self_mem_Ici) (mem_Ici.2 hT)
    rwa [inter_eq_right.2 (fun u hu => mem_Ici.2 hu.1), ← uIcc_of_le hT] at h
  have hd : IntegrableOn (deriv V) (Ioc 0 (T:ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hbv.intervalIntegrable_deriv
  have hXc : ContinuousOn X (Ioc 0 (T:ℝ)) :=
    (hg.1.sub hg.2.1).mono (fun u hu => mem_Ici.2 hu.1.le)
  have hX : AEMeasurable X (volume.restrict (Ioc 0 (T:ℝ))) := hXc.aemeasurable measurableSet_Ioc
  have hder : ∀ u ∈ Ioc 0 (T:ℝ), X u ∈ Ioo 0 fullTurn → deriv V u = -Real.cot (X u/2) := by
    intro u hu hXu
    have h := (hg.2.2 u (mem_Ici.2 hu.1.le)).2 hXu
    exact (h.hasDerivAt (Ici_mem_nhds hu.1)).deriv
  have hrange : ∀ u ∈ Ioc 0 (T:ℝ), X u ∈ Icc 0 fullTurn :=
    fun u hu => (hg.2.2 u (mem_Ici.2 hu.1.le)).1
  refine ⟨?_, ?_⟩
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    have hm : Measurable (fun x : ℝ => if x ∈ Ioo 0 fullTurn then
        x⁻¹ + (fullTurn-x)⁻¹ else 0) :=
      Measurable.ite measurableSet_Ioo
        (measurable_inv.add (measurable_const.sub measurable_id).inv) measurable_const
    have hdom : IntegrableOn (fun u => 4/π + ‖deriv V u‖) (Ioc 0 (T:ℝ)) :=
      (integrableOn_const (measure_Ioc_lt_top.ne)).add hd.norm
    refine Integrable.mono' hdom (hm.comp_aemeasurable hX).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    split_ifs with h
    · have h1 : 0 < X u := h.1
      have h2 : X u < 2*π := h.2
      have hnn : 0 ≤ (X u)⁻¹ + (fullTurn - X u)⁻¹ :=
        add_nonneg (inv_nonneg.2 h1.le) (inv_nonneg.2 (sub_nonneg.2 h.2.le))
      rw [Real.norm_of_nonneg hnn, hder u hu h, norm_neg, Real.norm_eq_abs]
      exact inv_add_inv_le_cot h1 h2
    · rw [norm_zero]
      exact add_nonneg (div_nonneg (by norm_num) hπ.le) (norm_nonneg _)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hm : Measurable (fun x : ℝ => Real.cot ((fullTurn-x)/2)) := by
      have h : Measurable (fun y : ℝ => Real.cos y / Real.sin y) :=
        Real.measurable_cos.div Real.measurable_sin
      have h' := h.comp (by fun_prop : Measurable (fun x : ℝ => (fullTurn - x)/2))
      simpa only [Function.comp_def, ← Real.cot_eq_cos_div_sin] using h'
    refine Integrable.mono' hd.norm (hm.comp_aemeasurable hX).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have he : Real.cot ((fullTurn - X u)/2) = -Real.cot (X u/2) := by
      rw [show (fullTurn - X u)/2 = π - X u/2 by unfold fullTurn; ring, cot_pi_sub']
    rw [he, norm_neg]
    by_cases h : X u ∈ Ioo 0 fullTurn
    · rw [hder u hu h, norm_neg]
    · have h' := hrange u hu
      have hc : Real.cot (X u/2) = 0 := by
        rcases eq_or_lt_of_le h'.1 with h0 | h0
        · rw [← h0, Real.cot_eq_cos_div_sin]; simp
        · have h2 : X u = 2*π :=
            le_antisymm h'.2 (le_of_not_gt fun hlt => h ⟨h0, hlt⟩)
          rw [h2, Real.cot_eq_cos_div_sin, show 2*π/2 = π by ring]; simp
      rw [hc, norm_zero]
      exact norm_nonneg _

end IGBlueprint.Lib.N34_2
