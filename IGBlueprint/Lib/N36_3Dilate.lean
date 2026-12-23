import IGBlueprint.Lib.N36_3Mix
import InteractingSLE.Spec.Jordan.Chart
import LQGMetric.Field.GreenFn
import InteractingSLE.WangWu.Defs

/-! The dilation of the bare word field by two is mixing: the covariance with a
test function concentrated near the origin tends to zero. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N36_3
open IGBlueprint QuantumZipper LQGMetric
open InteractingSLE InteractingSLE.Sec7.Lemma725RefFull InteractingSLE.Sec7.Dilation

/-- The test function `4 φ(2 ·)`. -/
def pushTwo : HTest → HTest := Chart.pushTest (Chart.isConformal_dilation (two_pos : (0 : ℝ) < 2))

theorem pushTwo_apply {φ : HTest} {z : ℂ} (hz : 0 < z.im) : pushTwo φ z = 4 * φ (2 * z) := by
  have hc := Chart.isConformal_dilation (two_pos : (0 : ℝ) < 2)
  have h : ((Chart.dilation (2 : ℝ)).1 : ℂ → ℂ) = fun w => 2 * w := by
    funext w; rfl
  have hz' : z ∈ (Chart.dilation (2 : ℝ)).dom := by
    change z ∈ ((Chart.dilation (2 : ℝ)).dom : Set ℂ)
    rw [hc.coe_dom]
    refine ⟨2 * z, ?_, ?_⟩
    · show 0 < (2 * z).im
      simpa using mul_pos two_pos hz
    · change (2 * z) / ((2 : ℝ) : ℂ) = z
      push_cast
      ring
  rw [pushTwo, Chart.pushTest_apply_of_mem hc φ hz', h, deriv_const_mul_id]
  norm_num

theorem iterate_pushTwo_apply (ψ : HTest) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (pushTwo^[n] ψ) z = 4 ^ n * ψ (2 ^ n * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have h2 : 0 < ((2 : ℂ) * z).im := by simpa using mul_pos two_pos hz
    rw [Function.iterate_succ_apply', pushTwo_apply hz, ih h2,
      show (2 : ℂ) ^ n * (2 * z) = 2 ^ (n + 1) * z by ring]
    ring

theorem dilate_iterate (h : HField) (n : ℕ) (ψ : HTest) :
    (dilField (two_pos : (0 : ℝ) < 2))^[n] h ψ = h (pushTwo^[n] ψ) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']
    rfl

theorem measurable_greenH_smul (c : ℝ) :
    Measurable fun p : ℂ × ℂ => QuantumZipper.greenH p.1 (c • p.2) := by
  have h : Continuous fun p : ℂ × ℂ => (p.1, c • p.2) :=
    continuous_fst.prodMk (continuous_snd.const_smul c)
  exact Measurable.comp (g := fun q : ℂ × ℂ => QuantumZipper.greenH q.1 q.2)
    QuantumZipper.measurable_greenH h.measurable

/-- The covariance with a test function concentrated by the factor `r`. -/
theorem greenCov_scaled (φ ψ χ : HTest) (r : ℝ) (hr0 : 0 < r) (happ : ∀ z : ℂ, χ z = r ^ 2 * ψ (r • z)) :
    greenCov (upperHalfPlaneOpens : Set ℂ) φ χ =
      ∫ p, φ p.1 * ψ p.2 * greenH p.1 (r⁻¹ • p.2) ∂((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
  have hm : QuantumZipper.K3.IsConformalOnto (id : ℂ → ℂ) (upperHalfPlaneOpens : Set ℂ) H :=
    ⟨upperHalfPlaneOpens.isOpen, differentiableOn_id, injOn_id _, by rw [image_id]; rfl,
      fun z _ => by simp⟩
  have h0 := zeroGFFTestCov_eq_green (V := upperHalfPlaneOpens) subset_rfl hm φ χ
  refine h0.trans ?_
  set μ := (volume : Measure ℂ).prod (volume : Measure ℂ) with hμ
  set F : ℂ × ℂ → ℝ := fun p => φ p.1 * ψ p.2 * greenH p.1 (r⁻¹ • p.2) with hF
  have hFm : Measurable F :=
    ((φ.continuous.measurable.comp measurable_fst).mul (ψ.continuous.measurable.comp measurable_snd)).mul
      (measurable_greenH_smul r⁻¹)
  have hmap : μ.map (Prod.map id fun z : ℂ => r • z) = ENNReal.ofReal ((r ^ 2)⁻¹) • μ := by
    rw [hμ, ← Measure.map_prod_map _ _ measurable_id (measurable_const_smul r), Measure.map_id,
      Measure.map_addHaar_smul volume hr0.ne', Complex.finrank_real_complex,
      abs_of_nonneg (by positivity), Measure.prod_smul_right]
  have h := integral_map (μ := μ) (φ := Prod.map id fun z : ℂ => r • z)
    (measurable_id.prodMap (measurable_const_smul r)).aemeasurable (f := F)
    hFm.aestronglyMeasurable
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  have e : ∀ p : ℂ × ℂ, φ p.1 * χ p.2 * greenH (id p.1) (id p.2) =
      r ^ 2 * F (Prod.map id (fun z : ℂ => r • z) p) := fun p => by
    simp only [hF, Prod.map_fst, Prod.map_snd, id, happ, inv_smul_smul₀ hr0.ne']
    ring
  simp_rw [e]
  rw [integral_const_mul, ← h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr0.ne'), one_mul]

/-- The concentrated covariances tend to zero. -/
theorem integral_greenH_concentrate (φ ψ : HTest) :
    Tendsto (fun n : ℕ => ∫ p, φ p.1 * ψ p.2 * greenH p.1 (((2 : ℝ) ^ n)⁻¹ • p.2)
      ∂((volume : Measure ℂ).prod (volume : Measure ℂ))) atTop (𝓝 0) := by
  set μ := (volume : Measure ℂ).prod (volume : Measure ℂ) with hμ
  set F : ℕ → ℂ × ℂ → ℝ := fun n p => φ p.1 * ψ p.2 * greenH p.1 (((2 : ℝ) ^ n)⁻¹ • p.2) with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((φ.continuous.measurable.comp measurable_fst).mul (ψ.continuous.measurable.comp measurable_snd)).mul
      (measurable_greenH_smul (((2 : ℝ) ^ n)⁻¹))
  rw [show (0 : ℝ) = ∫ _ : ℂ × ℂ, (0 : ℝ) ∂μ by rw [integral_zero]]
  -- the supports are compact subsets of the half-plane
  have hφc : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hψc : IsCompact (tsupport ψ) := ψ.hasCompactSupport
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ tsupport φ, a ≤ x.im := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, hmin⟩ := hφc.exists_isMinOn h Complex.continuous_im.continuousOn
      exact ⟨x.im, φ.tsupport_subset hx, fun y hy => hmin hy⟩
  obtain ⟨R, hR0, hR⟩ := (hφc.union hψc).isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * R / a) (one_lt_two (α := ℝ))
  set C : ℝ := Real.log ((R + a / 2) / (a / 2)) with hC
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => C * (‖φ p.1‖ * ‖ψ p.2‖)) (Eventually.of_forall fun n => (hFm n).aestronglyMeasurable)
    ?_ ?_ ?_
  · refine eventually_atTop.2 ⟨N, fun n hn => Eventually.of_forall fun p => ?_⟩
    by_cases h1 : φ p.1 = 0
    · simp [hF, h1]
    by_cases h2 : ψ p.2 = 0
    · simp [hF, h2]
    have hx : p.1 ∈ tsupport φ := subset_tsupport _ h1
    have hw : p.2 ∈ tsupport ψ := subset_tsupport _ h2
    have hwim : 0 < p.2.im := ψ.tsupport_subset hw
    set y := ((2 : ℝ) ^ n)⁻¹ • p.2 with hy
    have hyim : 0 < y.im := by
      rw [hy, Complex.smul_im, smul_eq_mul]; positivity
    have hyn : ‖y‖ ≤ a / 2 := by
      have h2n : 2 * R / a ≤ (2 : ℝ) ^ n := hN.le.trans (pow_le_pow_right₀ one_le_two hn)
      rw [hy, norm_smul, norm_inv, norm_pow, Real.norm_ofNat,
        inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
      rw [div_le_iff₀ ha0] at h2n
      have := hR p.2 (Or.inr hw)
      linarith
    have hxy : a / 2 ≤ ‖p.1 - y‖ := by
      have h3 := Complex.abs_im_le_norm (p.1 - y)
      have h4 := (Complex.abs_im_le_norm y).trans hyn
      rw [Complex.sub_im] at h3
      have h5 := ha _ hx
      linarith [le_abs_self (p.1.im - y.im), le_abs_self y.im]
    have hne : p.1 ≠ y := fun h => by
      rw [h, sub_self, norm_zero] at hxy; linarith
    have hx0 : 0 < p.1.im := ha0.trans_le (ha _ hx)
    have hg : greenH p.1 y = Real.log (‖p.1 - conj y‖ / ‖p.1 - y‖) :=
      InteractingSLE.WangWu.greenH_eq_log_div hx0 hyim hne
    have hup : ‖p.1 - conj y‖ ≤ R + a / 2 :=
      (norm_sub_le _ _).trans (add_le_add (hR _ (Or.inl hx)) (by rwa [Complex.norm_conj]))
    have hlow : ‖p.1 - y‖ ≤ ‖p.1 - conj y‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_pos hx0 hyim]
    have hpos : 0 < ‖p.1 - y‖ := lt_of_lt_of_le (by positivity) hxy
    have h1le : 1 ≤ ‖p.1 - conj y‖ / ‖p.1 - y‖ := (one_le_div hpos).2 hlow
    have hg0 : 0 ≤ greenH p.1 y := hg ▸ Real.log_nonneg h1le
    have hgC : greenH p.1 y ≤ C := by
      rw [hg, hC]
      refine Real.log_le_log (lt_of_lt_of_le one_pos h1le) ?_
      exact div_le_div₀ (by positivity) hup (by positivity) hxy
    change ‖φ p.1 * ψ p.2 * greenH p.1 y‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hg0, mul_comm C]
    exact mul_le_mul_of_nonneg_left hgC (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mul_prod
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm).const_mul C
  · refine Eventually.of_forall fun p => ?_
    by_cases h1 : φ p.1 = 0
    · simp [hF, h1]
    by_cases h2 : ψ p.2 = 0
    · simp [hF, h2]
    have hx0 : 0 < p.1.im := ha0.trans_le (ha _ (subset_tsupport _ h1))
    have hwim : 0 < p.2.im := ψ.tsupport_subset (subset_tsupport _ h2)
    have hy : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ • p.2) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).smul_const p.2
      simpa only [inv_pow, zero_smul] using this
    have hx1 : p.1 ≠ 0 := fun h => by rw [h] at hx0; simp at hx0
    have hlim : Tendsto (fun n : ℕ => Real.log (‖p.1 - conj (((2 : ℝ) ^ n)⁻¹ • p.2)‖ /
        ‖p.1 - ((2 : ℝ) ^ n)⁻¹ • p.2‖)) atTop (𝓝 0) := by
      have hn0 : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hx1
      have h3 := ((Complex.continuous_conj.tendsto _).comp hy).const_sub p.1
      have h4 := (hy.const_sub p.1).norm
      rw [map_zero, sub_zero] at h3
      rw [sub_zero] at h4
      have h5 := (h3.norm.div h4 hn0).log (by rw [div_self hn0]; exact one_ne_zero)
      rwa [div_self hn0, Real.log_one] at h5
    have hG : Tendsto (fun n : ℕ => greenH p.1 (((2 : ℝ) ^ n)⁻¹ • p.2)) atTop (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [hy.eventually (Metric.ball_mem_nhds (0 : ℂ) hx0)] with n hn
      rw [dist_zero_right] at hn
      have hyim : 0 < (((2 : ℝ) ^ n)⁻¹ • p.2).im := by
        rw [Complex.smul_im, smul_eq_mul]; positivity
      have hne : p.1 ≠ ((2 : ℝ) ^ n)⁻¹ • p.2 := fun h => by
        have := (le_abs_self p.1.im).trans (Complex.abs_im_le_norm p.1)
        rw [h] at this
        exact absurd (this.trans_lt hn) (by rw [h]; exact lt_irrefl _)
      exact (InteractingSLE.WangWu.greenH_eq_log_div hx0 hyim hne).symm
    simpa only [hF, mul_zero] using hG.const_mul (φ p.1 * ψ p.2)

/-- Test functions of the half-plane decorrelate under concentration at the origin. -/
theorem greenCov_pushTwo_tendsto (φ ψ : HTest) :
    Tendsto (fun n => greenCov (upperHalfPlaneOpens : Set ℂ) φ (pushTwo^[n] ψ : HTest)) atTop (𝓝 0) := by
  have hψ0 : ∀ (χ : HTest) (x : ℂ), ¬0 < x.im → χ x = 0 := fun χ x hx => χ.zero_on_compl hx
  refine (integral_greenH_concentrate φ ψ).congr fun n => ?_
  symm
  refine greenCov_scaled φ ψ _ ((2 : ℝ) ^ n) (by positivity) fun z => ?_
  have e1 : ((2 : ℂ) ^ n * z) = ((2 : ℝ) ^ n) • z := by rw [Complex.real_smul]; push_cast; ring
  have e2 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n, pow_mul]; norm_num
  by_cases hz : 0 < z.im
  · rw [iterate_pushTwo_apply ψ n hz, e1, e2]
  · have hz' : ¬0 < (((2 : ℝ) ^ n) • z).im := by
      rw [Complex.smul_im, smul_eq_mul]
      exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hz))
    rw [hψ0 _ z hz, hψ0 ψ _ hz', mul_zero]

/-- The dilation of the bare word field by two is mixing. -/
theorem bare_mixing {K : ℝ} (hK : 0 < K) :
    Mixing (Word.bare.field K) (dilField (two_pos : (0 : ℝ) < 2)) := by
  set T := dilField (two_pos : (0 : ℝ) < 2) with hT
  set P := Word.bare.field K with hP
  have hTm : Measurable T := measurable_dilField _
  have hbare : IGBlueprint.Lib.N61_1.wdil 2 Word.bare = Word.bare := rfl
  have hinv : P.map T = P := by
    rw [hP, hT, IGBlueprint.Lib.N5_3.word_field_dilation hK two_pos IGBlueprint.Lib.N4_6.ready_bare.1, hbare]
  have hgff : GFF P id (Word.bare.mean K) :=
    IGBlueprint.Lib.N25_2.gff_gffLaw N7_1F.hWin_adm (N7_1F.locInt_mean K Word.bare)
  haveI : IsProbabilityMeasure P := hgff.1
  set ev : HField → HTest → ℝ := fun h φ => h φ with hev
  set S : Set (Set HField) := (preimage ev) '' measurableCylinders (fun _ : HTest => ℝ) with hS
  have hgen : (inferInstance : MeasurableSpace HField) = MeasurableSpace.generateFrom S := by
    change MeasurableSpace.comap ev MeasurableSpace.pi = _
    rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  have hpi : IsPiSystem S := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    refine ⟨A ∩ B, isPiSystem_measurableCylinders A hA B hB ?_, rfl⟩
    exact hne.image ev |>.mono (image_preimage_subset ev (A ∩ B))
  refine IGBlueprint.Lib.N24_4.mixing_of_isPiSystem hTm hinv hgen hpi ?_
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  obtain ⟨I, A', hA', rfl⟩ := (mem_measurableCylinders A).1 hA
  obtain ⟨J, B', hB', rfl⟩ := (mem_measurableCylinders B).1 hB
  set X : HField → I → ℝ := fun h i => h i.1 with hX
  set Y : ℕ → HField → J → ℝ := fun n h j => (T^[n] h) j.1 with hY
  have heval : ∀ φ : HTest, Measurable fun h : HField => h φ := fun φ => by
    have h : Measurable ev := comap_measurable ev
    exact (measurable_pi_apply φ).comp h
  have hXm : Measurable X := measurable_pi_iff.2 fun i => heval i.1
  have hY0m : Measurable (Y 0) := measurable_pi_iff.2 fun j => heval j.1
  have hYn : ∀ n, Y n = Y 0 ∘ T^[n] := fun n => rfl
  have hYm : ∀ n, Measurable (Y n) := fun n => hY0m.comp (hTm.iterate n)
  have hinvn : ∀ n, P.map (T^[n]) = P := fun n =>
    (MeasurePreserving.iterate ⟨hTm, hinv⟩ n).map_eq
  have hlaw : ∀ n, P.map (Y n) = P.map (Y 0) := fun n => by
    rw [hYn n, ← Measure.map_map hY0m (hTm.iterate n), hinvn n]
  have htest : ∀ n (j : J), (fun h => Y n h j) = fun h : HField => h (pushTwo^[n] j.1) :=
    fun n j => funext fun h => dilate_iterate h n j.1
  set m : HTest → ℝ := fun φ => ∫ z, Word.bare.mean K z * φ z with hm
  have hZ := hgff.2.2
  have hg : ∀ n, HasGaussianLaw (fun h => Sum.elim (X h) (Y n h)) P := by
    intro n
    set τ : I ⊕ J → HTest := Sum.elim (fun i => i.1) (fun j => pushTwo^[n] j.1) with hτ
    have h1 : IsGaussianProcess (fun (k : I ⊕ J) (h : HField) => h (τ k) - m (τ k)) P :=
      hZ.gaussian.comp_right τ
    have h2 : HasGaussianLaw (fun h : HField => fun k => h (τ k) - m (τ k)) P :=
      (h1.hasGaussianLaw Finset.univ).map_fun
        (ContinuousLinearMap.pi fun k : I ⊕ J =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Finset.univ : Finset (I ⊕ J)) => ℝ)
            ⟨k, Finset.mem_univ k⟩)
    have h3 : HasGaussianLaw (fun h : HField => fun k => h (τ k)) P := by
      have e : P.map (fun (h : HField) (k : I ⊕ J) => h (τ k)) =
          (P.map (fun (h : HField) k => h (τ k) - m (τ k))) ∗ Measure.dirac (fun k => m (τ k)) := by
        rw [Measure.conv_dirac, AEMeasurable.map_map_of_aemeasurable
          (show Measurable (fun y : I ⊕ J → ℝ => y + fun k => m (τ k)) from
            measurable_id.add_const _).aemeasurable h2.aemeasurable]
        congr 1
        funext h k
        simp
      have := h2.isGaussian_map
      have := h1.isProbabilityMeasure
      refine ⟨(measurable_pi_iff.2 fun k => ?_).aemeasurable, by rw [e]; infer_instance⟩
      exact (measurable_pi_apply (τ k)).comp (comap_measurable ev)
    refine h3.congr (Eventually.of_forall fun h => funext fun k => ?_)
    rcases k with i | j
    · simp [hτ, hX]
    · exact (dilate_iterate h n j.1).symm
  have hcov : ∀ (i : I) (j : J), Tendsto (fun n => cov[fun h => X h i, fun h => Y n h j; P])
      atTop (𝓝 0) := by
    intro i j
    have h : ∀ n, cov[fun h => X h i, fun h => Y n h j; P] =
        greenCov (upperHalfPlaneOpens : Set ℂ) i.1 (pushTwo^[n] j.1 : HTest) := fun n => by
      have hc := hZ.covariance_eq i.1 (pushTwo^[n] j.1)
      have hint : ∀ φ : HTest, Integrable (fun h : HField => h φ) P := fun φ => by
        have h1 := (hZ.gaussian.hasGaussianLaw_eval φ).integrable.add (integrable_const (m φ))
        exact h1.congr (Eventually.of_forall fun h => by simp [hm])
      rw [htest n j]
      change cov[fun h : HField => h i.1, fun h : HField => h (pushTwo^[n] j.1); P] = _
      rw [← covariance_sub_const_left (hint _) (m i.1),
        ← covariance_sub_const_right (hint _) (m (pushTwo^[n] j.1))]
      exact hc
    simp_rw [h]
    exact greenCov_pushTwo_tendsto i.1 j.1
  have h := tendsto_joint_of_gaussian P X Y hXm hYm hg hlaw hcov hA' hB'
  exact h

/-- A dilation invariant event of the bare field has probability zero or one. -/
theorem bare_zero_one {K : ℝ} (hK : 0 < K) {E : Set HField} (hE : MeasurableSet E)
    (hinv : dilField (two_pos : (0 : ℝ) < 2) ⁻¹' E = E) :
    (Word.bare.field K) E = 0 ∨ (Word.bare.field K) E = 1 := by
  haveI := IGBlueprint.Lib.N7_1F.isProb_word K Word.bare
  exact IGBlueprint.Lib.N29_2.mixing_zero_one (bare_mixing hK) hE hinv

end IGBlueprint.Lib.N36_3
