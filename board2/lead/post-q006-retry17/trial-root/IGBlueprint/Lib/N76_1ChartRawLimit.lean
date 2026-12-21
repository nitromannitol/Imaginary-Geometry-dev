import IGBlueprint.Lib.N76_1ChartBuffer

/-! The common analytic reading certificate gives the exact conformal
circle comparison uniformly over every compact source patch. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1ChartRawLimit

open N76_1CommonReadings N76_1ChartBuffer N76_1ChartIndex N76_1AffineRaw N76_1ZeroWidth

/-- On the common event, all analytic image-circle values on an arbitrary
compact source patch approach the physical Euclidean circle readings
at the radius scaled by the actual complex derivative. -/
theorem uniform_raw_chart_error {U V : Window} {g : Fld U} (hUc : (points U)ᶜ.Nonempty)
    (hg : Common U g) {K : Set ℂ} (hK : IsCompact K) (hKV : K⊆points V)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hFU : MapsTo F (points V) (points U)) :
    ∀ ε>0,∃ δ : ℝ,0<δ ∧ ∀ z∈K,∀ (r : ℝ) (hr : r∈Ioo 0 δ),
      ∃ hc : closedBall z r⊆points V,
        dist (rawRead g (chartCurve hF hr.1.le hc))
          (quantumCircle g (F z) (r*‖deriv F z‖))<ε := by
  intro ε hε
  by_cases hne : K.Nonempty
  · obtain ⟨p,δ,hδ,hδ1,hclasses⟩ := uniform_chart_classes hK hne hKV hF hi hFU
    obtain ⟨M,hM,hcompare⟩ := raw_chart_comparison (V:=V) hUc hg p
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤15/16) (by norm_num : (15/16:ℝ)<1)
    have hq : Tendsto (fun n : ℕ=>M*(15/16:ℝ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hp
    have he : Tendsto (fun n : ℕ=>2*(M*(15/16:ℝ)^n/(1-15/16))+M*(15/16:ℝ)^n) atTop (𝓝 0) := by
      simpa only [zero_div,mul_zero,zero_add] using ((hq.div_const (1-(15/16:ℝ))).const_mul 2).add hq
    obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (Iio_mem_nhds hε))
    let δ' := min δ ((1/2:ℝ)^N)
    refine ⟨δ',lt_min hδ (by positivity),fun z hz r hr=>?_⟩
    have hr' : r∈Ioo 0 δ := ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hr.1 (hr'.2.le.trans hδ1)
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    have hnN : N≤n := by
      by_contra hlt
      have hle : n+1≤N := by omega
      have hpw : (1/2:ℝ)^N≤(1/2:ℝ)^(n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      exact (not_lt_of_ge hpw) (hn.trans (hr.2.trans_le (min_le_right _ _)))
    obtain ⟨hc,hcG,haG,hcircle,hquad⟩ := hclasses z hz r hr' n hn hn'
    have h := hcompare n hF hr.1.le hc hcG haG hcircle hquad
    have heq : ‖deriv F z*(r:ℂ)‖=r*‖deriv F z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1,mul_comm]
    rw [heq] at h
    exact ⟨hc,h.trans_lt (hN n hnN)⟩
  · exact ⟨1,one_pos,fun z hz=>False.elim (hne ⟨z,hz⟩)⟩

end IGBlueprint.Lib.N76_1ChartRawLimit

#print axioms IGBlueprint.Lib.N76_1ChartRawLimit.uniform_raw_chart_error
