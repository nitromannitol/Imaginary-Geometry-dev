import IGBlueprint.Lib.N76_8FinWnd
import IGBlueprint.Lib.N76_8FinDefs
import IGBlueprint.Lib.N75_0FinDrift
import IGBlueprint.Lib.N81_3FinProc
import IGBlueprint.Lib.N77_1FinPairMea
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Node 76.8: the winding is asymptotically normal

`windStep`: after centering and division by `√(2n)` the readout is a normal variable of the exact limit variance plus an error which tends to zero in
probability.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)

attribute [-instance] curveTopology

variable {K r b : ℝ}

theorem std_ray {P : Measure PlaneRay} (hP : ∀ᵐ e ∂P, RG e) : StdAe P :=
  ⟨N23_1Fin.RayCode,inferInstance,inferInstance,N23_1Fin.encodeRay,N23_1Fin.decodeRay,N23_1Fin.measurable_encodeRay,N23_1Fin.measurable_decodeRay,
    hP.mono fun _ h => N23_1Fin.decode_encode ⟨N24_5.continuous_U_of_generated h.gen,h.cont,h.gap⟩⟩

theorem path_M {e : PlaneRay} (h : RG e) : e.path = N24_5.pathM e := N24_5.path_eq_pathM (N24_5.mem_regSet h.gen h.trans)

/-- The readout is measurable for the law of the trace. -/
theorem trace_aem (b : ℝ) (hK : 0 < K) (hr : -2 < r) (n : ℕ) : AEMeasurable (fun A => windingReadout A n) (wpTrace K r b) := by
  have := N73_1Fin.wp_prob (μ := b) hK hr
  have hP := rg_ae b hK hr
  rw [N74_3Fin.trace_eq b hK hr]
  exact N77_1Fin.aem_of_comp (std_ray hP) N24_5.measurable_pathM.aemeasurable
    ((readout_aem hP n).congr (hP.mono fun e h => congrArg (windingReadout · n) (path_M h)))

/-- The law of a function of the readout. -/
theorem trace_map (b : ℝ) (hK : 0 < K) (hr : -2 < r) (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    (wpTrace K r b).map (fun A => g (windingReadout A n)) = (wpLaw K r b).map fun e => g (windingReadout e.path n) := by
  have hP := rg_ae b hK hr
  have h1 := trace_aem b hK hr n
  rw [N74_3Fin.trace_eq b hK hr] at h1 ⊢
  have h2 : AEMeasurable (fun A => g (windingReadout A n)) ((wpLaw K r b).map N24_5.pathM) := hg.comp_aemeasurable h1
  rw [AEMeasurable.map_map_of_aemeasurable h2 N24_5.measurable_pathM.aemeasurable]
  exact Measure.map_congr (hP.mono fun e h => by simp only [Function.comp_apply,path_M h])

theorem sq_top : Tendsto (fun n : ℕ => Real.sqrt (2*n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

/-- The limit law. -/
def lim (K r : ℝ) : Measure ℝ := gaussianReal 0 (4*K/(r+2)^2).toNNReal

/-- **The normal part.** -/
theorem normal_part (b : ℝ) (hK : 0 < K) (hr : -2 < r) : ∃ N : ℕ → PlaneRay → ℝ, (∀ n, Measurable (N n)) ∧
    (∀ n : ℕ, 0 < n → (wpLaw K r b).map (fun e => N n e/Real.sqrt (2*n)) = lim K r) ∧
    ∀ (n : ℕ) (e : PlaneRay), e.reciprocalCenter r n-e.reciprocalCenter r (-(n:ℝ)) = -(N n e+(2*n)*2*K*b/(r+2)) := by
  have hn : 0 < r+2 := by linarith
  have H := fun n : ℕ => N75_0Fin.driftStep K r b hK hr (-(n:ℝ))
  choose B hBm hB h using H
  refine ⟨fun n e => 2*Real.sqrt K/(r+2)*B n (2*n) e,fun n => (hBm n _).const_mul _,fun n hn0 => ?_,fun n e => ?_⟩
  · have h1 := (hB n).toIsPreBrownianReal.hasLaw_eval (2*n)
    have hn' : (0:ℝ) < 2*n := by positivity
    set c := 2*Real.sqrt K/(r+2)/Real.sqrt (2*n)
    have e1 : (fun e => 2*Real.sqrt K/(r+2)*B n (2*n) e/Real.sqrt (2*n)) = (fun x => c*x) ∘ B n (2*n) := by
      funext e; simp only [c,Function.comp_apply]; ring
    rw [e1,←Measure.map_map (measurable_const_mul c) (hBm n _),h1.map_eq,gaussianReal_map_const_mul,mul_zero]
    unfold lim
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity)]
    show c^2*((2*n : ℝ≥0) : ℝ) = _
    push_cast
    simp only [c]
    rw [div_pow,div_pow,mul_pow,Real.sq_sqrt hK.le,Real.sq_sqrt hn'.le]
    field_simp
    ring
  · have h1 := h n e (2*n)
    push_cast at h1
    rw [show -(n:ℝ)+2*n = n by ring] at h1
    rw [h1]
    ring

/-- **The normal limit for the ray.** -/
theorem ray_clt (b : ℝ) (hK : 0 < K) (hr : -2 < r) : letI := N73_1Fin.wp_prob (μ := b) hK hr;
    letI : IsProbabilityMeasure (lim K r) := by unfold lim; infer_instance;
    TendstoInDistribution (fun (n : ℕ) (e : PlaneRay) => (windingReadout e.path n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n)) atTop (id : ℝ → ℝ)
      (fun _ => wpLaw K r b) (lim K r) := by
  have := N73_1Fin.wp_prob (μ := b) hK hr
  have : IsProbabilityMeasure (lim K r) := by unfold lim; infer_instance
  have hP := rg_ae b hK hr
  obtain ⟨N,hNm,hNl,hN⟩ := normal_part b hK hr
  let X : ℕ → PlaneRay → ℝ := fun n e => N n e/Real.sqrt (2*n)
  have hX : ∀ n, Measurable (X n) := fun n => (hNm n).div_const _
  have h1 : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ => wpLaw K r b) (lim K r) := by
    refine ⟨fun n => (hX n).aemeasurable,aemeasurable_id,?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Subtype.ext ((Measure.map_id).trans (hNl n hn).symm)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ fun n => ((readout_aem hP n).sub_const _).div_const _
  refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
  obtain ⟨C,hC⟩ := readout_err hr
  let M : ℕ → ℝ := fun n => (ε*Real.sqrt (2*n)-C-1)/3
  have hM : Tendsto M atTop atTop :=
    ((tendsto_atTop_add_const_right _ (-C-1) (sq_top.const_mul_atTop hε)).atTop_div_const (by norm_num : (0:ℝ) < 3)).congr fun n => by
      simp only [M]; ring
  have hv : ∀ t : ℝ, AEMeasurable (fun e : PlaneRay => e.viewedAt t) (wpLaw K r b) := fun t => (N24_5.measurable_viewedAt t).aemeasurable
  have t1 := shift_tail (P := wpLaw K r b) (T := fun n e => e.viewedAt n) (fun n => hv n) (fun n => N73_1Fin.wp_view hK hr _) (wE_aem hP) hM
  have t2 := shift_tail (P := wpLaw K r b) (T := fun n e => e.viewedAt n) (fun n => hv n) (fun n => N73_1Fin.wp_view hK hr _) (vE_aem (ρ := r) hP) hM
  have t3 := shift_tail (P := wpLaw K r b) (T := fun n e => e.viewedAt (-(n:ℝ))) (fun n => hv _) (fun n => N73_1Fin.wp_view hK hr _)
    (vE_aem (ρ := r) hP) hM
  have t4 := (t1.add t2).add t3
  rw [add_zero,add_zero] at t4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t4 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  filter_upwards [hP] with e he h2
  by_contra hno
  have hs : 0 < Real.sqrt (2*n) := Real.sqrt_pos.2 (by positivity)
  have n1 : |wE (e.viewedAt n)| ≤ M n := not_lt.1 fun h => hno (Or.inl (Or.inl h))
  have n2 : |vE r (e.viewedAt n)| ≤ M n := not_lt.1 fun h => hno (Or.inl (Or.inr h))
  have n3 : |vE r (e.viewedAt (-(n:ℝ)))| ≤ M n := not_lt.1 fun h => hno (Or.inr h)
  have h3 := hC e he n
  rw [hN n e] at h3
  have h4 : ε ≤ dist ((windingReadout e.path n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n)-N n e/Real.sqrt (2*n)) 0 := h2
  rw [Real.dist_eq,sub_zero,←sub_div,abs_div,abs_of_pos hs,le_div_iff₀ hs,
    show windingReadout e.path n-(2*n)*2*K*b/(r+2)-N n e = windingReadout e.path n+-(N n e+(2*n)*2*K*b/(r+2)) by ring] at h4
  have h5 : 3*M n = ε*Real.sqrt (2*n)-C-1 := by simp only [M]; ring
  linarith

/-- **Step 3.** -/
theorem windStep : WindStep := by
  intro K r b hK hr
  refine ⟨trace_aem b hK hr,lim K r,?_,?_⟩
  · have h := N81_3Fin.normalAt_gaussian 0 (4*K/(r+2)^2).toNNReal
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  · intro f hf hb
    have := N73_1Fin.wp_prob (μ := b) hK hr
    have : IsProbabilityMeasure (lim K r) := by unfold lim; infer_instance
    have hc : Continuous f := Metric.continuous_iff.2 fun x ε hε => by
      obtain ⟨δ,hδ,h⟩ := hf x ε hε
      exact ⟨δ,hδ,fun y hy => by rw [dist_comm,Real.dist_eq]; exact h y (by rwa [dist_comm])⟩
    obtain ⟨C,hC⟩ := hb
    let F : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hc C hC
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (ray_clt b hK hr).tendsto F
    have h2 : ∀ n : ℕ, (wpTrace K r b).map (fun A => (windingReadout A n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n)) =
        (wpLaw K r b).map fun e => (windingReadout e.path n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n) := fun n =>
      trace_map b hK hr n (g := fun x => (x-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n)) ((measurable_id.sub_const _).div_const _)
    simp_rw [h2]
    have h3 : ((lim K r).map (id : ℝ → ℝ)) = lim K r := Measure.map_id
    have h4 : Tendsto (fun n : ℕ => ∫ x, f x ∂(wpLaw K r b).map fun e => (windingReadout e.path n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n)) atTop
        (𝓝 (∫ x, f x ∂(lim K r).map (id : ℝ → ℝ))) := h1
    rwa [h3] at h4

/-- **Step 4.** -/
theorem readStep : ReadStep := fun _ hA n => readout_rev hA n

end IGBlueprint.Lib.N76_8Fin
