import IGBlueprint.Lib.N79_1FsvTxt
import IGBlueprint.Lib.N79_1FobUnq
import IGBlueprint.Lib.N79_1ForLoc
import IGBlueprint.Lib.N29_7FinCov
import IGBlueprint.Lib.N76_10FinStep

/-!
# Node 79.1, second line: from the boundary charts of the plane to the prime ends of the disc

`same_of_bank`: if the chart of the stub after the inverse map of the path is one-to-one on the circle near the prime end `θ`, with values on the ray, then `BankOdd` gives the
boundary value at `θ`. The boundary chart is `chart ∘ inv t ∘ ech θ`; the odd harmonic extension is 0 at 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv

variable {p : PairParameters} {v : ℝ} {k : Smp p}

/-- The chart of the stub is continuous up to the circle, off the centre. -/
theorem chart_cont (hg : (one p k).generated) : ContinuousOn (chart p v k) (closure D \ {0}) := by
  intro u hu
  have hmem : cis (rot p v k) * u ∈ closure D := by
    rw [N76_10Fin.mem_cl, norm_mul, N76_10Fin.norm_cis_one, one_mul]; exact N76_10Fin.mem_cl.1 hu.1
  obtain ⟨w, hw⟩ := N29_7Fin.inv_ne_pole hg 1 hmem (mul_ne_zero (Complex.exp_ne_zero _) hu.2)
  have h1 : ContinuousWithinAt ((one p k).inv 1) (closure disc) (pt (cis (rot p v k) * u)) :=
    (N29_7Fin.gen_disk hg 1).1.2 _ (ArcNonconstancy.image_closedBall_subset (mem_image_of_mem pt (mem_closedBall_zero_iff.2 (N76_10Fin.mem_cl.1 hmem))))
  have h2 : Tendsto (fun x : ℂ => pt (cis (rot p v k) * x)) (𝓝[closure D \ {0}] u) (𝓝[closure disc] pt (cis (rot p v k) * u)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)).tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine ArcNonconstancy.image_closedBall_subset (mem_image_of_mem pt ?_)
    rw [mem_closedBall_zero_iff, norm_mul, N76_10Fin.norm_cis_one, one_mul]; exact N76_10Fin.mem_cl.1 hx.1
  have h3 := h1.tendsto.comp h2
  rw [hw] at h3
  have h4 := (N1_1.continuousAt_value w).tendsto.comp h3
  have h5 : value (pt w) = chart p v k u := by
    show _ = value ((one p k).inv 1 (pt (cis (rot p v k) * u)))
    rw [hw]
  rw [h5] at h4
  exact h4

theorem inv_cl {W : Angle} {t : ℝ≥0} (hc : Continuous W) (hg : diskGenerated W t) : MapsTo (radialInv W t) (closure D) (closure D) :=
  MapsTo.closure_of_continuousOn (fun _ h => RadSew.radialInv_mem_D hc h) hg.1

theorem ech_cl {θ : ℝ} {w : ℂ} (hw : 0 ≤ w.im) : ech θ w ∈ closure D \ {0} := by
  refine ⟨?_, mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)⟩
  rw [N76_10Fin.mem_cl, ech_norm, Real.exp_le_one_iff]; linarith

theorem cl_half {R : ℝ} {w : ℂ} (hw : w ∈ closure (halfDisk R)) : 0 ≤ w.im ∧ ‖w‖ ≤ R := by
  have h1 : halfDisk R ⊆ {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 R := fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), ball_subset_closedBall hz.2⟩
  have h2 := closure_minimal h1 ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall) hw
  exact ⟨h2.1, mem_closedBall_zero_iff.1 h2.2⟩

/-- **From `BankOdd` to `Same`.** -/
theorem same_of_bank (hG : (one p k).generated) {r : Radial} {t : ℝ≥0} (hc : Continuous r.W) (hg : diskGenerated r.W t) {V : Set ℂ}
    (hV : MapsTo (chart p v k) (r.dom t \ {0}) V) {N : PlaneField} {e : PlaneRay} {s : Seed} {a c : ℝ} (hB : BankOdd V N e s a c)
    (hd : ∀ z ∈ e.trace a, z ∉ V) {θ R : ℝ} (hR : 0 < R) (h1 : ∀ y ∈ Ioo (-R) R, chart p v k (r.inv t (cis (θ + y))) ∈ e.trace a)
    (h2 : InjOn (fun y : ℝ => chart p v k (r.inv t (cis (θ + y)))) (Ioo (-R) R)) :
    Same r t θ (fun z => hvalue N (chart p v k z)) fun z => e.mean s a (chart p v k z) - c := by
  set ρ := min R 1 / 2 with hρ
  have hm : 0 < min R 1 := lt_min hR one_pos
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ < R := by have := min_le_left R 1; linarith
  have hρ1 : ρ < 1 := by have := min_le_right R 1; linarith
  set f : ℂ → ℂ := fun w => chart p v k (r.inv t (ech θ w)) with hf
  have hb : BijOn (r.inv t) D (r.dom t) := hg.2.2.1
  have hin : ∀ w : ℂ, 0 ≤ w.im → r.inv t (ech θ w) ∈ closure D \ {0} := fun w hw =>
    ⟨inv_cl hc hg (ech_cl hw).1, N76_10Fin.inv_ne_zero' hc hg (ech_cl hw).1 (ech_cl hw).2⟩
  have hdom : ∀ w ∈ H, r.inv t (ech θ w) ∈ r.dom t \ {0} := fun w hw => ⟨hb.mapsTo (ech_mem hw), (hin w (le_of_lt (show 0 < w.im from hw))).2⟩
  have hsub : ∀ z ∈ r.dom t \ {0}, z ∈ D \ {0} := fun z hz => ⟨RadSew.radialDomain_subset_D hz.1, hz.2⟩
  have hR1 := N29_7Fin.gen_disk hG 1
  have hreal : ∀ w : ℂ, w.im = 0 → w = (w.re : ℂ) := fun w hw => Complex.ext (by simp) (by simpa using hw)
  have hfr : ∀ w : ℂ, w.im = 0 → f w = chart p v k (r.inv t (cis (θ + w.re))) := fun w hw => by
    show chart p v k (r.inv t (ech θ w)) = _
    conv_lhs => rw [hreal w hw, ech_real]
  have hre : ∀ w ∈ closure (halfDisk ρ), w.re ∈ Ioo (-R) R := fun w hw =>
    abs_lt.1 (((Complex.abs_re_le_norm w).trans (cl_half hw).2).trans_lt hρR)
  have fV : ∀ w ∈ H, f w ∈ V := fun w hw => hV (hdom w hw)
  have fT : ∀ w ∈ closure (halfDisk ρ), w.im = 0 → f w ∉ V := fun w hw h0 => hd _ (by rw [hfr w h0]; exact h1 _ (hre w hw))
  have f1 : ContinuousOn f (closure (halfDisk ρ)) := by
    refine (chart_cont hG).comp (ContinuousOn.comp hg.1 (ech_cont θ).continuousOn fun w hw => (ech_cl (cl_half hw).1).1) fun w hw => hin w (cl_half hw).1
  have f2 : InjOn f (closure (halfDisk ρ)) := by
    intro x hx y hy hxy
    rcases (cl_half hx).1.lt_or_eq with hx0 | hx0 <;> rcases (cl_half hy).1.lt_or_eq with hy0 | hy0
    · have e1 := N79_1For.chart_inj hR1 (hsub _ (hdom x hx0)) (hsub _ (hdom y hy0)) hxy
      have e2 := hb.injOn (ech_mem hx0) (ech_mem hy0) e1
      refine ech_injOn θ ⟨hx0, ?_⟩ ⟨hy0, ?_⟩ e2
      · exact mem_ball_zero_iff.2 ((cl_half hx).2.trans_lt hρ1)
      · exact mem_ball_zero_iff.2 ((cl_half hy).2.trans_lt hρ1)
    · exact absurd (hxy ▸ fV x hx0) (fT y hy hy0.symm)
    · exact absurd (hxy ▸ fV y hy0) (fT x hx hx0.symm)
    · rw [hfr x hx0.symm, hfr y hy0.symm] at hxy
      have := h2 (hre x hx) (hre y hy) hxy
      rw [hreal x hx0.symm, hreal y hy0.symm, this]
  have f3 : DifferentiableOn ℂ f (halfDisk ρ) := by
    refine (N79_1For.chart_diff hR1).comp (DifferentiableOn.comp hg.2.1 (by unfold ech; fun_prop) fun w hw => ech_mem hw.1) fun w hw => hsub _ (hdom w hw.1)
  obtain ⟨u, hu1, hu2, hu3⟩ := hB f ρ hρ0 f1 f2 f3 (fun w hw => fV w hw.1)
    (fun y hy => by
      show f (y : ℂ) ∈ _
      rw [hfr _ (Complex.ofReal_im y), Complex.ofReal_re]
      exact h1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩) (ρ / 2) ⟨by linarith, by linarith⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (ρ / 2) := mem_ball_self (by linarith)
  have hu0 : u 0 = 0 := by
    have := hu3 0 h0
    rw [star_zero] at this; linarith
  have huc : ContinuousAt u 0 := (hu1 0 h0).1.continuousAt
  refine ech_back θ ?_
  rw [Complex.ofReal_zero]
  have hl : Tendsto u (𝓝[H] 0) (𝓝 0) := by
    have := huc.tendsto.mono_left (nhdsWithin_le_nhds (s := H)); rwa [hu0] at this
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0)] with w hw hw1
  exact hu2 ⟨hw, hw1⟩

end IGBlueprint.Lib.N79_1Fsl
