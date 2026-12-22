import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart

/-! 9.3/13. The interior of the logarithmic strip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem pt_mem_closure_half {w : ℂ} (hw : 0 ≤ w.im) : pt w ∈ closure half := by
  have h1 : w ∈ closure QuantumZipper.H := by
    show w ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]; exact hw
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, h1, rfl⟩

theorem logPoint_mem_half {z : ℂ} (hz : z ∈ Sopen) : logPoint z ∈ half := by
  refine N17_2Chart.mem_half.2 ?_
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

theorem logPoint_mem_closure_half {z : ℂ} (hz : z ∈ Sclosed) : logPoint z ∈ closure half := by
  refine pt_mem_closure_half ?_
  rw [Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)

theorem bijOn_logPoint : BijOn logPoint Sopen half := by
  refine ⟨fun z hz => logPoint_mem_half hz, fun z hz w hw h => ?_, fun p hp => ?_⟩
  · have e : Complex.exp z = Complex.exp w := OnePoint.coe_injective h
    have hπ := Real.pi_pos
    have h1 := Complex.log_exp (x := z) (by linarith [hz.1]) hz.2.le
    have h2 := Complex.log_exp (x := w) (by linarith [hw.1]) hw.2.le
    rw [← h1, ← h2, e]
  · obtain ⟨w, hw, rfl⟩ := hp
    have hw' : 0 < w.im := hw
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw'
    refine ⟨Complex.log w, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.log_im]
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw'.le) fun h => ?_
      exact hw'.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    · rw [Complex.log_im]
      exact Complex.arg_lt_pi_iff.2 (Or.inr hw'.ne')
    · show pt (Complex.exp (Complex.log w)) = pt w
      rw [Complex.exp_log hw0]

/-- Both ends of a physical ray are the two distinguished points. -/
theorem pt_zero_mem_closure_ray (s : Side) : pt 0 ∈ closure s.physicalRay := by
  have h : Tendsto (fun n : ℕ => realPt (s.sign * (1/((n:ℝ)+1)))) atTop (𝓝 (pt 0)) := by
    have h0 : Tendsto (fun n : ℕ => ((s.sign * (1/((n:ℝ)+1)) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.sign
      rw [mul_zero] at h1
      exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h1
    exact (OnePoint.continuous_coe.tendsto _).comp h0
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < s.sign * (s.sign * (1/((n:ℝ)+1)))
  have hn : (0 : ℝ) < 1/((n:ℝ)+1) := by positivity
  cases s <;> simpa [Side.sign] using hn

theorem pole_mem_closure_ray (s : Side) : pole ∈ closure s.physicalRay := by
  have h : Tendsto (fun n : ℕ => realPt (s.sign * ((n:ℝ)+1))) atTop (𝓝 pole) := by
    refine Tendsto.comp (OnePoint.tendsto_coe_infty (X := ℂ)) ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have e : (fun n : ℕ => ‖((s.sign * ((n:ℝ)+1) : ℝ) : ℂ)‖) = fun n : ℕ => (n:ℝ)+1 := by
      funext n
      have hn : (0 : ℝ) ≤ (n:ℝ)+1 := by positivity
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      cases s <;> simp [Side.sign, abs_of_nonneg hn]
    rw [e]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < s.sign * (s.sign * ((n:ℝ)+1))
  have hn : (0 : ℝ) < (n:ℝ)+1 := by positivity
  cases s <;> simpa [Side.sign] using hn

/-- A bank of the strip goes to the corresponding physical ray. -/
theorem logPoint_mem_ray {z : ℂ} {s : Side} (h : z.im = bankCoord s) :
    logPoint z ∈ s.physicalRay := by
  refine ⟨s.sign * Real.exp z.re, ?_, ?_⟩
  · show 0 < s.sign * (s.sign * Real.exp z.re)
    have := Real.exp_pos z.re
    cases s <;> simpa [Side.sign] using this
  · show pt ((s.sign * Real.exp z.re : ℝ) : ℂ) = pt (Complex.exp z)
    refine congrArg pt ?_
    cases s
    · have e : z = (z.re : ℂ) + (π : ℂ) * Complex.I := by
        refine Complex.ext (by simp) ?_
        simpa [bankCoord, Side.select] using h
      conv_rhs => rw [e, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
      simp [Side.sign]
    · have e : z = (z.re : ℂ) := by
        refine Complex.ext (by simp) ?_
        simpa [bankCoord, Side.select] using h
      conv_rhs => rw [e, ← Complex.ofReal_exp]
      simp [Side.sign]

theorem StripInterior {f : SphereMap} {U : Region} (hf : Extended f half U) (hu : U ⊆ half) :
    ContinuousOn (fun z : ℂ => f (logPoint z)) Sclosed ∧
    (∀ z ∈ Sopen, f (logPoint z) = pt (localCoord f (Complex.exp z))) ∧
    DifferentiableOn ℂ (localCoord f ∘ Complex.exp) Sopen ∧
    BijOn (fun z : ℂ => f (logPoint z)) Sopen U ∧ InjOn (localCoord f ∘ Complex.exp) Sopen := by
  have hbij : BijOn (fun z : ℂ => f (logPoint z)) Sopen U :=
    hf.1.2.2.1.comp bijOn_logPoint
  have hne : ∀ z ∈ Sopen, f (logPoint z) ≠ pole := by
    intro z hz h
    obtain ⟨w, -, hw⟩ := hu (hbij.mapsTo hz)
    rw [h] at hw
    exact OnePoint.coe_ne_infty w hw
  have hval : ∀ z ∈ Sopen, f (logPoint z) = pt (localCoord f (Complex.exp z)) :=
    fun z hz => (N17_2Chart.pt_value (hne z hz)).symm
  refine ⟨?_, hval, ?_, hbij, ?_⟩
  · exact hf.2.comp (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn
      fun z hz => logPoint_mem_closure_half hz
  · intro z hz
    have h := hf.1.2.2.2.2 (Complex.exp z) (logPoint_mem_half hz) (hne z hz)
    exact (h.comp z Complex.differentiableAt_exp).differentiableWithinAt
  · intro z hz w hw h
    refine hbij.injOn hz hw ?_
    show f (logPoint z) = f (logPoint w)
    rw [hval z hz, hval w hw]
    exact congrArg pt h

end IGBlueprint.Lib.N9_3
