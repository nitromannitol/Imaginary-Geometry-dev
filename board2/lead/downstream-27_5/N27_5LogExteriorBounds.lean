import IGBlueprint.Lib.N27_5LogExterior

/-! Uniform right-half-plane bounds for the actual log inverse. The
normalized disk logarithm is bounded on every compact smaller disk,
and its derivative correction tends uniformly to zero at the center. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5LogExteriorBounds
open N21_3 N29_1 N27_5LogExterior

/-- The error from the affine log map is uniformly bounded in the
entire region to the right of any positive real coordinate. -/
theorem Psi_error_bound {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {r : ℝ} (hr : 0<r) :
    ∃ M : ℝ,0≤M ∧ ∀ w : ℂ,r≤w.re→‖Psi e s w-((s:ℂ)+w)‖≤M := by
  let B := logAt D (diskB s (e.inv s)) 0 0
  let R := Real.exp (-r)
  have hR : 0<R := Real.exp_pos _
  have hR1 : R<1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hr)
  have hKD : closedBall (0:ℂ) R⊆D := closedBall_subset_ball hR1
  have hBc := (logAt_diskB hf (zero_mem_trace e s)).1.continuousOn.mono hKD
  obtain ⟨v,hv,hvmax⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hR.le⟩ hBc.norm
  refine ⟨‖B v‖,norm_nonneg _,fun w hw=>?_⟩
  have hwD : Complex.exp (-w)∈closedBall (0:ℂ) R := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.2 (neg_le_neg hw)
  have he : Psi e s w-((s:ℂ)+w)=B (Complex.exp (-w)) := by unfold Psi B;ring
  rw [he]
  exact isMaxOn_iff.1 hvmax _ hwD

/-- The exact derivative in terms of the derivative of the normalized
logarithm on the reciprocal disk. -/
theorem deriv_Psi_disk {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ} (hw : w∈RightHalf) :
    deriv (Psi e s) w=1-deriv (logAt D (diskB s (e.inv s)) 0 0) (Complex.exp (-w))*Complex.exp (-w) := by
  let B := logAt D (diskB s (e.inv s)) 0 0
  have hd := (logAt_diskB hf (zero_mem_trace e s)).1.differentiableAt
    (isOpen_D'.mem_nhds (exp_neg_mem hw).1)
  have h := hd.hasDerivAt.comp w ((hasDerivAt_id' w).neg.cexp)
  have h' := ((hasDerivAt_const w (s:ℂ)).add (hasDerivAt_id' w)).add h
  change deriv (fun w : ℂ=>(s:ℂ)+w+B (Complex.exp (-w))) w=_
  rw [h'.deriv]
  ring

/-- For every tolerance there is a right half-plane on which the
actual derivative differs uniformly from one by that tolerance. -/
theorem deriv_Psi_uniform {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {ε : ℝ} (hε : 0<ε) :
    ∃ R : ℝ,0<R ∧ ∀ w : ℂ,R≤w.re→‖deriv (Psi e s) w-1‖≤ε := by
  let B := logAt D (diskB s (e.inv s)) 0 0
  have hd := (logAt_diskB hf (zero_mem_trace e s)).1.deriv isOpen_D'
  have hc : ContinuousAt (fun z : ℂ=>deriv B z*z) 0 :=
    ((hd.continuousOn 0 zero_mem_D).continuousAt (isOpen_D'.mem_nhds zero_mem_D)).mul continuous_id.continuousAt
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.1 hc ε hε
  have hdec : Tendsto (fun t : ℝ=>Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hev : ∀ᶠ t : ℝ in atTop,Real.exp (-t)<δ := hdec.eventually (gt_mem_nhds hδ)
  obtain ⟨R,hR⟩ := eventually_atTop.1 hev
  refine ⟨max 1 R,lt_of_lt_of_le one_pos (le_max_left _ _),fun w hw=>?_⟩
  have hw' : w∈RightHalf := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left 1 R)) hw
  have hnorm : dist (Complex.exp (-w)) 0<δ := by
    rw [dist_zero_right,Complex.norm_exp,Complex.neg_re]
    exact hR _ ((le_max_right 1 R).trans hw)
  have h := hsmall hnorm
  rw [mul_zero,dist_zero_right] at h
  rw [deriv_Psi_disk hf hw']
  have he : 1-deriv B (Complex.exp (-w))*Complex.exp (-w)-1=
      -(deriv B (Complex.exp (-w))*Complex.exp (-w)) := by ring
  rw [he,norm_neg]
  exact h.le

/-- The same uniform estimate holds for every divided difference of
points in that right half-plane, including diagonal pairs. -/
theorem dslope_Psi_uniform {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {ε : ℝ} (hε : 0<ε) :
    ∃ R : ℝ,0<R ∧ ∀ u v : ℂ,R≤u.re→R≤v.re→‖dslope (Psi e s) u v-1‖≤ε := by
  obtain ⟨R,hR,hD⟩ := deriv_Psi_uniform hf hε
  refine ⟨R,hR,fun u v hu hv=>?_⟩
  have hu' : u∈RightHalf := hR.trans_le hu
  have hv' : v∈RightHalf := hR.trans_le hv
  have hAlong : ∀ t∈Icc (0:ℝ) 1,R≤(N4_1.along u v t).re :=
    fun t ht=>N4_1.along_mem (convex_halfSpace_re_ge R) hu hv ht
  have hc : ContinuousOn (fun t=>deriv (Psi e s) (N4_1.along u v t)) (Icc (0:ℝ) 1) :=
    ((differentiableOn_Psi hf).deriv isOpen_rightHalf).continuousOn.comp (by unfold N4_1.along;fun_prop)
      (fun t ht=>hR.trans_le (hAlong t ht))
  have hc' : ContinuousOn (fun t=>deriv (Psi e s) (N4_1.along u v t)) (uIcc (0:ℝ) 1) := by
    rwa [uIcc_of_le zero_le_one]
  have hi : IntervalIntegrable (fun t=>deriv (Psi e s) (N4_1.along u v t)) volume 0 1 := hc'.intervalIntegrable
  rw [N4_1.segment_slope isOpen_rightHalf convex_rightHalf (differentiableOn_Psi hf) hu' hv']
  rw [←show (∫ _ : ℝ in 0..1,(1:ℂ))=1 from by simp,
    ←intervalIntegral.integral_sub hi intervalIntegrable_const]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (f:=fun t=>deriv (Psi e s) (N4_1.along u v t)-1) (C:=ε) (fun t ht=>
      hD _ (hAlong t (by rw [uIoc_of_le zero_le_one] at ht;exact ⟨ht.1.le,ht.2⟩)))
  simpa using h

end IGBlueprint.Lib.N27_5LogExteriorBounds

#print axioms IGBlueprint.Lib.N27_5LogExteriorBounds.Psi_error_bound
#print axioms IGBlueprint.Lib.N27_5LogExteriorBounds.deriv_Psi_disk
#print axioms IGBlueprint.Lib.N27_5LogExteriorBounds.deriv_Psi_uniform
#print axioms IGBlueprint.Lib.N27_5LogExteriorBounds.dslope_Psi_uniform
