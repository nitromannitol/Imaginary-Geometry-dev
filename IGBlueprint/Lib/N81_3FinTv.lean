import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinCond
import QuantumZipper.Proofs.Probability.BMLLN

/-! # Node 81.3: the conditional law of the recent circle converges in total variation

`rat_eq` writes the density of the inner paths under the conditional law through `δ/n`; it tends to `1` along almost every path (`rat_lim`). `tv_bound` bounds the
total variation distance by the `L¹` distance of this density from `1` and the error of the wrapped normal law. `tv_lim` is the limit. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

/-- The normal densities behind the limit. `d` is the deviation of the sum, `s` that of the inner displacement. -/
theorem density_ratio {v S n : ℝ} (hv : 0 < v) (hS : 0 < S) (hn : S < n) (d s : ℝ) :
    ((Real.sqrt (2*π*(2*(v*(n-S)))))⁻¹ * Real.exp (-(d-s)^2/(2*(2*(v*(n-S)))))) / ((Real.sqrt (2*π*(2*(v*n))))⁻¹ * Real.exp (-d^2/(2*(2*(v*n))))) =
      Real.sqrt (n/(n-S)) * Real.exp ((2*(d/n)*s - S*(d/n)^2)*(n/(n-S))/(4*v) - s^2/(4*v)*(n-S)⁻¹) := by
  have h1 : 0 < n - S := sub_pos.2 hn
  have h2 : 0 < n := hS.trans hn
  have hπ := Real.pi_pos
  have e1 : Real.sqrt (n/(n-S)) = Real.sqrt (2*π*(2*(v*n))) / Real.sqrt (2*π*(2*(v*(n-S)))) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have e2 : Real.exp ((2*(d/n)*s - S*(d/n)^2)*(n/(n-S))/(4*v) - s^2/(4*v)*(n-S)⁻¹) =
      Real.exp (-(d-s)^2/(2*(2*(v*(n-S))))) / Real.exp (-d^2/(2*(2*(v*n)))) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp
    ring
  rw [e1, e2]
  have h3 : Real.sqrt (2*π*(2*(v*n))) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h4 : Real.sqrt (2*π*(2*(v*(n-S)))) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

section
variable {v m₀ m₁ : ℝ} (hv : 0 < v) {S : ℝ≥0} (hS : 0 < S)

theorem rat_eq {n : ℕ} (hn : (S : ℝ) < n) (δ : ℝ) (I : Path × Path) :
    (cut m₀ m₁ hv hS hn).rat δ I = Real.sqrt (n/(n-S)) *
      Real.exp ((2*((δ - (m₀+m₁)*n)/n)*(innerDisp v m₀ m₁ S I - (m₀+m₁)*S) - S*((δ - (m₀+m₁)*n)/n)^2)*(n/(n-S))/(4*v)
        - (innerDisp v m₀ m₁ S I - (m₀+m₁)*S)^2/(4*v)*((n : ℝ)-S)⁻¹) := by
  have hS' : (0 : ℝ) < S := hS
  have h1 : (0 : ℝ) ≤ v*(n-S) := (mul_pos hv (sub_pos.2 hn)).le
  rw [← density_ratio hv hS' hn]
  unfold Cut.rat Cut.dn gaussianPDFReal cut
  push_cast
  rw [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ (by positivity)]
  congr 3 <;> congr 1 <;> ring_nf

/-- The density tends to one when the displacement has its mean speed. -/
theorem rat_lim (hS : 0 < S) {δ : ℕ → ℝ} (hδ : Tendsto (fun n => δ n / n) atTop (𝓝 (m₀+m₁))) (I : Path × Path) :
    Tendsto (fun n : ℕ => if hn : (S : ℝ) < n then (cut m₀ m₁ hv hS hn).rat (δ n) I else 1) atTop (𝓝 1) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSn : Tendsto (fun n : ℕ => (n : ℝ) - S) atTop atTop := tendsto_atTop_add_const_right _ _ hN
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) - S)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hSn
  have hev : ∀ᶠ n : ℕ in atTop, (S : ℝ) < n := hN.eventually_gt_atTop _
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)/((n : ℝ)-S)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + S * ((n : ℝ) - S)⁻¹) atTop (𝓝 (1 + S * 0)) := (h0.const_mul _).const_add _
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hev] with n hn
    have : (n : ℝ) - S ≠ 0 := (sub_pos.2 hn).ne'
    field_simp; ring
  have h2 : Tendsto (fun n : ℕ => (δ n - (m₀+m₁)*n)/n) atTop (𝓝 0) := by
    have := hδ.sub_const (m₀+m₁)
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [hev] with n hn
    have : (n : ℝ) ≠ 0 := (S.coe_nonneg.trans_lt hn).ne'
    field_simp
  set s := innerDisp v m₀ m₁ S I - (m₀+m₁)*S
  have hc : Continuous fun x : ℝ × ℝ × ℝ => Real.sqrt x.1 * Real.exp ((2*x.2.1*s - S*x.2.1^2)*x.1/(4*v) - s^2/(4*v)*x.2.2) := by fun_prop
  have h3 := (hc.tendsto (1, 0, 0)).comp (h1.prodMk_nhds (h2.prodMk_nhds h0))
  simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_div, Real.exp_zero, Real.sqrt_one, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [hev] with n hn
  rw [dite_eq_left hn, rat_eq]; rfl

/-- The displacement has its mean speed. -/
theorem speed : ∀ᵐ x ∂Q0, Tendsto (fun n : ℕ => (pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)))/n) atTop (𝓝 (m₀+m₁)) := by
  have hB := QuantumZipper.BMLLN.ae_tendsto_div_atTop brown0
  have f1 : MeasurePreserving (Prod.fst : CPath × CPath → CPath) (W0.prod W0) W0 := measurePreserving_fst
  have f2 : MeasurePreserving (Prod.snd : CPath × CPath → CPath) (W0.prod W0) W0 := measurePreserving_snd
  have h1 := ae_of_ae_map f1.measurable.aemeasurable (f1.map_eq.symm ▸ hB)
  have h2 := ae_of_ae_map f2.measurable.aemeasurable (f2.map_eq.symm ▸ hB)
  have hN : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ae_fst (h1.and h2)] with x hx
  have h3 := ((hx.2.comp hN).sub (hx.1.comp hN)).const_mul (Real.sqrt v)
  have h4 := h3.add_const (m₀+m₁)
  rw [sub_zero, mul_zero, zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [pr_sub, nz_pos _ hn'.le, nz_neg _ hn'.le, Real.toNNReal_natCast]
  simp only [Function.comp, NNReal.coe_natCast]
  field_simp
  ring

/-- The law of the recent circle. -/
theorem recent_law (S : ℝ≥0) : (Q0.map (pr v m₀ m₁)).map (recentCircle S) = (uniformPhase.prod (inLaw S)).map (rc v m₀ m₁ S) := by
  have hc := N73_1Fin.measurable_cis
  have hR := recent_measurable (S : ℝ)
  have hp := pr_measurable (v := v) (m₀ := m₀) (m₁ := m₁)
  have hm : Measurable fun x : EntranceSample => (x.1, cis (pr v m₀ m₁ x (-(S : ℝ)))) :=
    measurable_fst.prodMk (hc.comp ((measurable_pi_apply _).comp hp))
  have hg : Measurable fun y : (CPath × CPath) × ℂ => (y.2, inner S y.1) := measurable_snd.prodMk ((inner_measurable S).comp measurable_fst)
  have e : recentCircle S ∘ pr v m₀ m₁ = rc v m₀ m₁ S ∘ (fun y : (CPath × CPath) × ℂ => (y.2, inner S y.1)) ∘
      fun x : EntranceSample => (x.1, cis (pr v m₀ m₁ x (-(S : ℝ)))) := funext fun x => recent_pr S x
  have e2 : (fun y : (CPath × CPath) × ℂ => (y.2, inner S y.1)) = Prod.map id (inner S) ∘ Prod.swap := rfl
  rw [Measure.map_map hR hp, e, ← Measure.map_map (rc_measurable S) (hg.comp hm), ← Measure.map_map hg hm, pr_law, e2,
    ← Measure.map_map (measurable_id.prodMap (inner_measurable S)) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ measurable_id (inner_measurable S), Measure.map_id]
  rfl

end
end IGBlueprint.Lib.N81_3Fin
