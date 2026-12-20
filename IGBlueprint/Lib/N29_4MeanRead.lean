import IGBlueprint.Lib.N29_4ArgRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Along the imaginary axis the actual hydrodynamic map is in the upper
half plane and has the inverse-radius displacement required by the moment read. -/
theorem actual_imaginary_bound {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ r : ℝ, R ≤ r →
      0 < (a.g t (r*I)).im ∧ ‖a.g t (r*I)-r*I‖ ≤ C/r := by
  obtain ⟨R,hR,hest⟩ := actual_hydro_expansion ha t
  refine ⟨8*(a.cap t : ℝ),4*R,by positivity,by positivity,fun r hr => ?_⟩
  have hr0 : 0 < r := (by positivity : 0 < 4*R).trans_le hr
  have hnorm : ‖(r : ℂ)*I‖ = r := by rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hr0]
  have hH : (r : ℂ)*I ∈ H := by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0
  obtain ⟨he,hb⟩ := hest _ hH (by rwa [hnorm])
  have hg := (actual_mapOut ha t).1.2.mapsTo (by rwa [←exterior_eq_fill ha] : (r : ℂ)*I ∈ H \ fillH (a.track t))
  refine ⟨hg,?_⟩
  rw [hnorm] at hb
  have hcap : 0 ≤ (a.cap t : ℝ) := NNReal.coe_nonneg _
  have hc : ‖(2*(a.cap t : ℂ))/((r : ℂ)*I)‖ = 2*(a.cap t : ℝ)/r := by
    rw [norm_div,norm_mul,hnorm]; norm_num
  calc ‖a.g t (r*I)-r*I‖ = ‖(a.g t (r*I)-r*I-2*(a.cap t : ℂ)/(r*I)) + 2*(a.cap t : ℂ)/(r*I)‖ := by rw [sub_add_cancel]
    _ ≤ ‖a.g t (r*I)-r*I-2*(a.cap t : ℂ)/(r*I)‖ + ‖2*(a.cap t : ℂ)/(r*I)‖ := norm_add_le _ _
    _ ≤ 24*R*(a.cap t : ℝ)/r^2+2*(a.cap t : ℝ)/r := by rw [hc]; exact add_le_add hb le_rfl
    _ ≤ 8*(a.cap t : ℝ)/r := by
      have hh : 24*R*(a.cap t : ℝ)/r^2 ≤ 6*(a.cap t : ℝ)/r := by
        apply (div_le_div_iff₀ (by positivity : 0 < r^2) hr0).2
        nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg hcap hr0.le)]
      calc _ ≤ 6*(a.cap t : ℝ)/r+2*(a.cap t : ℝ)/r := add_le_add hh le_rfl
        _ = _ := by ring

/-- The actual calibrated argument of the derivative has zero first sine moment. -/
theorem actual_arg_imaginary_decay {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    Tendsto (fun r : ℝ => r*a.argDeriv t (r*I)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hfar⟩ := actual_arg_far ha t
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,hB,hest⟩ := actual_deriv_decay ha t (ε := min (ε/4) (1/2)) (by positivity)
  filter_upwards [eventually_gt_atTop (max A (max B 1))] with r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans (le_max_right A _)) |>.trans hr
  have hr1 : 1 ≤ r := ((le_max_right B 1).trans (le_max_right A _)).trans hr.le
  have hnorm : ‖(r : ℂ)*I‖ = r := by rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hr0]
  have hH : (r : ℂ)*I ∈ H := by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0
  have hfar' := hfar _ hH (by rw [hnorm]; exact (le_max_left _ _).trans_lt hr)
  have hest' := (hest _ hH (by rw [hnorm]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hr.le)).2
  rw [hnorm] at hest'
  have hsmall : ‖deriv (a.g t) (r*I)-1‖ ≤ 1/2 :=
    hest'.trans ((div_le_div_of_nonneg_right (min_le_right _ _) hr0.le).trans (div_le_self (by norm_num) hr1))
  have harg := abs_arg_one_add (δ := deriv (a.g t) (r*I)-1) hsmall
  rw [show (1 : ℂ)+(deriv (a.g t) (r*I)-1) = deriv (a.g t) (r*I) by ring] at harg
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hr0,hfar']
  calc r*|(deriv (a.g t) (r*I)).arg| ≤ r*(2*‖deriv (a.g t) (r*I)-1‖) := by gcongr
    _ ≤ r*(2*(ε/4/r)) := by gcongr; exact hest'.trans (div_le_div_of_nonneg_right (min_le_left _ _) hr0.le)
    _ < ε := by field_simp; linarith

/-- The force mean is continuous on every surviving exterior, including the
calibrated derivative argument selected in the frozen formula. -/
theorem actual_force_continuous {a : HalfPath} (ha : a.valid) (q : ℝ) (w : Word) (b : ℝ)
    (t : ℝ≥0) (W e : ℝ) : ContinuousOn (a.forceMean q w b t W e) (a.exterior t) := by
  have hg : ContinuousOn (a.g t) (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact (actual_mapOut ha t).1.1.continuousOn
  have harg (v : ℝ) : ContinuousOn (fun z => (a.g t z-v).arg) (a.exterior t) := by
    refine continuousOn_arg.comp (hg.sub continuousOn_const) fun z hz => Or.inr ?_
    have h := (actual_mapOut ha t).1.2.mapsTo (by rwa [←exterior_eq_fill ha] : z ∈ H \ fillH (a.track t))
    simpa using (ne_of_gt (show 0 < (a.g t z).im from h))
  have hsum (s : Side) : ContinuousOn (fun z => a.weightedArgs w s t (a.g t z)) (a.exterior t) := by
    unfold HalfPath.weightedArgs
    exact continuousOn_finset_sum _ fun i _ => continuousOn_const.mul (harg _)
  unfold HalfPath.forceMean
  exact (continuousOn_const.sub (continuousOn_const.mul (((continuousOn_const.mul (harg W)).add
    ((hsum .left).add (hsum .right))).add (continuousOn_const.mul ((harg _).sub (harg _)))))).sub
    (continuousOn_const.mul (actual_arg_spec ha t).1.1)

/-- The infinity moment of the actual mean formula, with all hydrodynamic hypotheses discharged. -/
theorem actual_force_readout {a : HalfPath} (ha : a.valid) (q : ℝ) (w : Word) (b : ℝ)
    (t : ℝ≥0) (W e : ℝ) :
    Tendsto (fun r : ℝ => r*(a.forceMean q w b t W e (r*I)-
      (b-(Real.sqrt q)⁻¹*(2+tot w .left+tot w .right)*(π/2)))) atTop
      (𝓝 (-(Real.sqrt q)⁻¹*(2*readA a w t W e))) := by
  obtain ⟨C,R,hC,hR,hg⟩ := actual_imaginary_bound ha t
  exact forceMean_readout a q w b t W e hR hC hg (actual_arg_imaginary_decay ha t)

/-- Equal tested force formulas determine the same first sine moment. -/
theorem actual_readA_unique {a : HalfPath} (ha : a.valid) {q : ℝ} (hq : 0 < q)
    (w : Word) (b : ℝ) (t : ℝ≥0) {W e W' e' : ℝ} {m : HTest → ℝ}
    (h : a.formula q w b t W e m) (h' : a.formula q w b t W' e' m) :
    readA a w t W e = readA a w t W' e' := by
  obtain ⟨C,R,hC,hR,hg⟩ := actual_imaginary_bound ha t
  have he := forceMean_eq_of_formula a q w b t h h' (exterior_open ha t) subset_rfl
    (actual_force_continuous ha q w b t W e) (actual_force_continuous ha q w b t W' e')
  apply readA_unique a hq w b t hR hC hg (actual_arg_imaginary_decay ha t)
  obtain ⟨B,hB,hest⟩ := actual_hydro_expansion ha t
  filter_upwards [eventually_ge_atTop (4*B)] with r hr
  have hr0 : 0 < r := (by positivity : 0 < 4*B).trans_le hr
  have hnorm : ‖(r : ℂ)*I‖ = r := by rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hr0]
  have hH : (r : ℂ)*I ∈ H := by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0
  exact he ((hest _ hH (by rwa [hnorm])).1)

/-- With a fixed shift the actual tested mean recovers the driver. -/
theorem actual_driver_unique {a : HalfPath} (ha : a.valid) {q : ℝ} (hq : 0 < q)
    (w : Word) (b : ℝ) (t : ℝ≥0) {W W' e : ℝ} {m : HTest → ℝ}
    (h : a.formula q w b t W e m) (h' : a.formula q w b t W' e m) : W = W' := by
  have hh := actual_readA_unique ha hq w b t h h'
  unfold readA at hh
  linarith

/-- With a supplied driver the tested formula recovers the extra mass at every positive cut. -/
theorem actual_shift_unique {a : HalfPath} (ha : a.valid) {q : ℝ} (hq : 0 < q)
    (w : Word) (b : ℝ) {t : ℝ≥0} (ht : 0 < a.cap t) {W e e' : ℝ} {m : HTest → ℝ}
    (h : a.formula q w b t W e m) (h' : a.formula q w b t W e' m) : e = e' := by
  have hh := actual_readA_unique ha hq w b t h h'
  unfold readA at hh
  have hLR := (n29_3 a ha).2.2.2.2.2.2.1 t ht
  apply mul_right_cancel₀ (sub_pos.2 hLR).ne'
  linarith

end IGBlueprint.Lib.N29_4
