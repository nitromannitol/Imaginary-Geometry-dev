import IGBlueprint.Lib.N76_8FinClt

/-!
# Node 76.8: the parameters of a reversed law

`paramStep`: two trace laws with the same laws of the winding have the same parameters. The rate of the drift is fixed by tightness, then the limit
variance fixes the force, and the drift follows.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N74_1Ray (sig sig_pos sig_lt_one sig_strictMono)

attribute [-instance] curveTopology

variable {N N' : Measure ℝ} {m m' : ℝ} {L : ℕ → Measure ℝ}

/-- The centered and scaled variable. -/
def nrm (m : ℝ) (n : ℕ) (x : ℝ) : ℝ := (x-(2*n)*m)/Real.sqrt (2*n)

theorem nrm_meas (m : ℝ) (n : ℕ) : Measurable (nrm m n) := (measurable_id.sub_const _).div_const _

theorem weak_test {μ : ℕ → Measure ℝ} (h : WeakFor dist atTop μ N) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂N)) := by
  refine h f (fun x ε hε => ?_) hb
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.1 hf x ε hε
  exact ⟨δ,hδ,fun y hy => by rw [←Real.dist_eq,dist_comm]; exact h y (by rwa [dist_comm])⟩

theorem sig_abs (x : ℝ) : |sig x| ≤ 1 := by rw [abs_of_pos (sig_pos x)]; exact (sig_lt_one x).le

theorem sig_int {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Measurable g) : Integrable (fun x => sig (g x)) μ :=
  Integrable.of_bound (sig_cont.measurable.comp hg).aestronglyMeasurable 1 (ae_of_all _ fun _ => sig_abs _)

theorem sig_bot : Tendsto sig atBot (𝓝 0) := by
  have h1 : Tendsto (fun x => Real.exp x/(1+Real.exp x)) atBot (𝓝 (0/(1+0))) :=
    Real.tendsto_exp_atBot.div (tendsto_const_nhds.add Real.tendsto_exp_atBot) (by norm_num)
  rw [zero_div] at h1
  exact h1

/-- **The rate is unique.** -/
theorem no_drift [∀ n, IsProbabilityMeasure (L n)] [IsProbabilityMeasure N] [IsProbabilityMeasure N']
    (h : WeakFor dist atTop (fun n => (L n).map (nrm m n)) N) (h' : WeakFor dist atTop (fun n => (L n).map (nrm m' n)) N') : ¬ m < m' := by
  intro hlt
  have t' := weak_test h' sig_cont ⟨1,sig_abs⟩
  have key : ∀ M : ℕ, ∫ x, sig x ∂N' ≤ ∫ x, sig (x-M) ∂N := fun M => by
    have hc : Continuous fun x : ℝ => sig (x-M) := sig_cont.comp (continuous_id.sub continuous_const)
    have t := weak_test h hc ⟨1,fun x => sig_abs _⟩
    refine le_of_tendsto_of_tendsto t' t ?_
    have h1 := (sq_top.const_mul_atTop (sub_pos.2 hlt)).eventually_ge_atTop (M:ℝ)
    filter_upwards [h1,eventually_gt_atTop 0] with n h2 hn
    rw [integral_map (nrm_meas m' n).aemeasurable sig_cont.aestronglyMeasurable,integral_map (nrm_meas m n).aemeasurable hc.aestronglyMeasurable]
    refine integral_mono (sig_int (nrm_meas m' n)) (sig_int ((nrm_meas m n).sub_const _)) fun x => sig_strictMono.monotone ?_
    have h0 : (0:ℝ) < 2*n := by positivity
    have hs := Real.sqrt_pos.2 h0
    have e : nrm m' n x = nrm m n x-(m'-m)*Real.sqrt (2*n) := by
      unfold nrm
      rw [eq_sub_iff_add_eq,div_add' _ _ _ hs.ne',mul_assoc (m'-m),Real.mul_self_sqrt h0.le]
      congr 1; ring
    rw [e]; linarith
  have hz : Tendsto (fun M : ℕ => ∫ x, sig (x-M) ∂N) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := N) (F := fun (M : ℕ) x => sig (x-M)) (f := fun _ => 0) (fun _ => 1)
      (fun M => (sig_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable) (integrable_const _)
      (fun M => ae_of_all _ fun x => sig_abs _) (ae_of_all _ fun x => sig_bot.comp ?_)
    · simpa using this
    · exact (tendsto_atBot_add_const_left _ x (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr fun M => by
        simp only [Function.comp_apply]; ring
  have h0 : ∫ x, sig x ∂N' ≤ 0 := ge_of_tendsto' hz key
  have h1 : 0 < ∫ x, sig x ∂N' := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (sig_pos x).le) (sig_int measurable_id)]
    rw [show Function.support sig = univ from Set.eq_univ_of_forall fun x => (sig_pos x).ne',measure_univ]
    exact one_pos
  linarith

theorem normal_cos {v : ℝ} (h : NormalAt N 0 v) : ∫ x, Real.cos x ∂N = Real.exp (-v/2) := by
  have := h.1
  have h1 := h.2.2 1
  have hi : Integrable (fun x : ℝ => cis (1*x)) N := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
    · have : Continuous fun x : ℝ => cis (1*x) := by unfold cis; fun_prop
      exact this.aestronglyMeasurable
    · unfold cis; exact (Complex.norm_exp_ofReal_mul_I _).le
  have h2 := integral_re hi
  have h3 : ∀ x : ℝ, RCLike.re (cis (1*x)) = Real.cos x := fun x => by
    rw [one_mul]; exact Complex.exp_ofReal_mul_I_re x
  simp_rw [h3] at h2
  rw [h2,h1]
  unfold charGaussian
  have h4 : Complex.I*((1*0 : ℝ) : ℂ)-((1^2*v : ℝ) : ℂ)/2 = ((-v/2 : ℝ) : ℂ) := by push_cast; ring
  rw [h4]
  exact Complex.exp_ofReal_re _

/-- **The variance is unique.** -/
theorem same_var {v v' : ℝ} (h : WeakFor dist atTop (fun n => (L n).map (nrm m n)) N) (h' : WeakFor dist atTop (fun n => (L n).map (nrm m n)) N')
    (hN : NormalAt N 0 v) (hN' : NormalAt N' 0 v') : v = v' := by
  have h1 := tendsto_nhds_unique (weak_test h Real.continuous_cos ⟨1,Real.abs_cos_le_one⟩) (weak_test h' Real.continuous_cos ⟨1,Real.abs_cos_le_one⟩)
  rw [normal_cos hN,normal_cos hN'] at h1
  linarith [Real.exp_injective h1]

theorem trace_proper {K r : ℝ} (b : ℝ) (hK : 0 < K) (hr : -2 < r) : ∀ᵐ A ∂wpTrace K r b, A ∈ properCurves := by
  have := N73_1Fin.wp_prob (μ := b) hK hr
  have hP := rg_ae b hK hr
  rw [N74_3Fin.trace_eq b hK hr]
  exact N26_1Fin.ae_push (std_ray hP) N24_5.measurable_pathM.aemeasurable (q := fun A => A ∈ properCurves)
    (hP.mono fun e h => by rw [←path_M h]; exact path_proper h)

/-- **Step 5.** -/
theorem paramStep : ParamStep := by
  intro hW hR K r b r' b' hK hr hr' h
  have := N73_1Fin.wp_prob (μ := b) hK hr
  have : IsProbabilityMeasure (wpTrace K r b) := by
    rw [N74_3Fin.trace_eq b hK hr]; infer_instance
  obtain ⟨m1,N,hN,w⟩ := hW K r b hK hr
  obtain ⟨m2,N',hN',w'⟩ := hW K r' b' hK hr'
  have := hN.1
  have := hN'.1
  let L : ℕ → Measure ℝ := fun n => (wpTrace K r b).map fun A => windingReadout A n
  have hL : ∀ n, IsProbabilityMeasure (L n) := fun n => inferInstance
  have hL' : ∀ n, (wpTrace K r' b').map (fun A => windingReadout A n) = L n := fun n => by
    have h1 := m2 n
    rw [←h] at h1 ⊢
    rw [AEMeasurable.map_map_of_aemeasurable h1 N77_2Fin.meas_inv.aemeasurable]
    exact Measure.map_congr ((trace_proper b hK hr).mono fun A hA => hR A hA n)
  have e1 : ∀ n : ℕ, (wpTrace K r b).map (fun A => (windingReadout A n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n)) = (L n).map (nrm (2*K*b/(r+2)) n) := fun n => by
    rw [AEMeasurable.map_map_of_aemeasurable (nrm_meas _ n).aemeasurable (m1 n)]
    refine congrArg (fun f => Measure.map f _) (funext fun A => ?_)
    simp only [Function.comp_apply,nrm]; ring
  have e2 : ∀ n : ℕ, (wpTrace K r' b').map (fun A => (windingReadout A n-(2*n)*2*K*b'/(r'+2))/Real.sqrt (2*n)) = (L n).map (nrm (2*K*b'/(r'+2)) n) := fun n => by
    rw [←hL' n,AEMeasurable.map_map_of_aemeasurable (nrm_meas _ n).aemeasurable (m2 n)]
    refine congrArg (fun f => Measure.map f _) (funext fun A => ?_)
    simp only [Function.comp_apply,nrm]; ring
  simp_rw [e1] at w
  simp_rw [e2] at w'
  have hm : 2*K*b'/(r'+2) = 2*K*b/(r+2) := le_antisymm (not_lt.1 (no_drift w w')) (not_lt.1 (no_drift w' w))
  rw [hm] at w'
  have hv := same_var w w' hN hN'
  have p1 : 0 < r+2 := by linarith
  have p2 : 0 < r'+2 := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at hv
  have h3 : (r'+2)^2 = (r+2)^2 := mul_left_cancel₀ (by positivity : 4*K ≠ 0) hv
  have h4 : r'+2 = r+2 := (pow_left_inj₀ p2.le p1.le two_ne_zero).1 h3
  have h5 : r' = r := by linarith
  subst h5
  refine ⟨rfl,?_⟩
  rw [div_left_inj' p1.ne'] at hm
  exact mul_left_cancel₀ (by positivity : 2*K ≠ 0) hm

end IGBlueprint.Lib.N76_8Fin
