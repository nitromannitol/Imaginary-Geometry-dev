import IGBlueprint.Lib.N21_3Var
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N2_3Restrict

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped ENNReal NNReal Real RealInnerProductSpace

/-! Node 29.7: a free field with a continuous mean is determined by the laws of its
pairings with countably many tests. -/
namespace IGBlueprint.Lib.N29_7.Marginals
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- A test on a window, as a test on the plane. -/
def up (W : Window) (φ : Test W) : PlaneTest := N2_3R.incl W ⊤ φ

theorem up_apply {W : Window} (φ : Test W) (z : ℂ) : up W φ z = φ z := by
  have hle : W ≤ (⊤ : Window) := le_top
  simp [up, N2_3R.incl, TestFunction.monoCLM_apply, hle]

theorem coe_up {W : Window} (φ : Test W) : ⇑(up W φ) = ⇑φ := funext (up_apply φ)

theorem integrable_mul {W : Window} {m : ℂ → ℝ} (hm : ContinuousOn m (points W))
    (ψ : PlaneTest) (hψ : tsupport ψ ⊆ points W) : Integrable (fun z => m z * ψ z) := by
  have h : IntegrableOn (fun z => m z * ψ z) (tsupport ψ) :=
    ((hm.mono hψ).mul ψ.continuous.continuousOn).integrableOn_compact
      ψ.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h
  exact fun z hz => subset_tsupport _ (right_ne_zero_of_mul hz)

/-- Gaussian laws of all single pairings, with the mean `m` and the Green variance, make the
restriction a free field with that mean. -/
theorem gff_of_marginals {W : Window} (hadm : ZBAdmissible W) {μ : Measure PlaneField}
    [IsProbabilityMeasure μ] {m : ℂ → ℝ} (hm : ContinuousOn m (points W))
    (h : ∀ ψ : PlaneTest, tsupport ψ ⊆ points W → μ.map (fun y => y ψ) =
      gaussianReal (∫ z, m z * ψ z) (greenCov (points W) ψ ψ).toNNReal) :
    GFF μ (restrictField W) m := by
  have hle : W ≤ (⊤ : Window) := le_top
  have hmeas : Measurable (restrictField W : PlaneField → Fld W) :=
    N2_3R.measurable_restrictField hle
  have happ (y : PlaneField) (φ : Test W) : restrictField W y φ = y (up W φ) := by
    rw [N2_3R.restrictField_apply hle, N2_3R.asTest_eq hle]; rfl
  refine ⟨inferInstance, hmeas, ?_⟩
  let X : Test W → PlaneField → ℝ := fun φ y => y (up W φ) - ∫ z, m z * φ z
  have hX : (fun (φ : Test W) (y : PlaneField) => restrictField W y φ - ∫ z, m z * φ z)
      = X := by
    funext φ y; rw [happ]
  rw [hX]
  have hXm (φ : Test W) : Measurable (X φ) := (measurable_distOn_apply _).sub_const _
  have hs (φ : Test W) : tsupport (up W φ) ⊆ points W := by
    rw [coe_up]; exact φ.tsupport_subset
  let v : Test W → ℝ≥0 := fun φ => (QuantumZipper.zeroGFFTestCov W φ φ).toNNReal
  have hlaw (φ : Test W) : μ.map (X φ) = gaussianReal 0 (v φ) := by
    have h1 := h (up W φ) (hs φ)
    rw [coe_up] at h1
    have e : μ.map (X φ)
        = (μ.map (fun y => y (up W φ))).map (fun a => a - ∫ z, m z * φ z) := by
      rw [Measure.map_map (measurable_sub_const _) (measurable_distOn_apply _)]
      rfl
    rw [e, h1, gaussianReal_map_sub_const, sub_self]
    rfl
  have hL2 (φ : Test W) : MemLp (X φ) 2 μ := by
    have h1 : MemLp id 2 (μ.map (X φ)) := by
      rw [hlaw]
      simpa using memLp_id_gaussianReal (μ := 0) (v := v φ) 2
    exact h1.comp_of_map (hXm φ).aemeasurable
  have hvar (φ : Test W) : Var[X φ; μ] = QuantumZipper.zeroGFFTestCov W φ φ := by
    rw [← variance_id_map (hXm φ).aemeasurable, hlaw, variance_id_gaussianReal]
    exact Real.coe_toNNReal _ (zeroGFFTestCov_self_nonneg hadm φ)
  have hint (φ : Test W) : Integrable (fun z => m z * φ z) := by
    have h1 := integrable_mul hm (up W φ) (hs φ)
    rwa [coe_up] at h1
  have hXadd (a c : Test W) : X (a + c) = X a + X c := by
    funext y
    have e1 : up W (a + c) = up W a + up W c := map_add (N2_3R.incl W ⊤) a c
    have e2 : ∫ z, m z * (a + c) z = (∫ z, m z * a z) + ∫ z, m z * c z := by
      rw [← integral_add (hint a) (hint c)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change m z * (a z + c z) = _
      ring
    simp only [X, Pi.add_apply, e1, map_add, e2]
    ring
  have hXsmul (r : ℝ) (a : Test W) : X (r • a) = r • X a := by
    funext y
    have e1 : up W (r • a) = r • up W a := map_smul (N2_3R.incl W ⊤) r a
    have e2 : ∫ z, m z * (r • a) z = r * ∫ z, m z * a z := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change m z * (r * a z) = _
      ring
    simp only [X, Pi.smul_apply, e1, map_smul, e2, smul_eq_mul]
    ring
  refine ⟨hXm, ?_, ?_, ?_⟩
  · refine ⟨fun I => ?_⟩
    have hYm : Measurable (fun y : PlaneField => I.restrict (X · y)) :=
      measurable_pi_iff.2 fun i => hXm i
    refine ⟨hYm.aemeasurable, ⟨fun L => ?_⟩⟩
    classical
    let Xl : Test W →ₗ[ℝ] (PlaneField → ℝ) :=
      { toFun := X, map_add' := hXadd, map_smul' := hXsmul }
    let c : I → ℝ := fun i => L (fun j => if i = j then 1 else 0)
    let χ : Test W := ∑ i : I, c i • (i : Test W)
    have hL (y : PlaneField) : L (I.restrict (X · y)) = X χ y := by
      have e : X χ = ∑ i : I, c i • X (i : Test W) := by
        change Xl χ = _
        simp only [χ, map_sum, map_smul]
        rfl
      have e2 := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) (I.restrict (X · y))
      change L (I.restrict (X · y)) = _ at e2
      rw [e2, e, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.restrict, Pi.smul_apply, smul_eq_mul, c]
      exact mul_comm _ _
    have e : (μ.map (fun y => I.restrict (X · y))).map L = gaussianReal 0 (v χ) := by
      rw [Measure.map_map L.continuous.measurable hYm,
        show (L ∘ fun y : PlaneField => I.restrict (X · y)) = X χ from funext hL]
      exact hlaw χ
    have hm0 : (μ.map (fun y => I.restrict (X · y)))[L] = 0 := by
      have h1 := integral_map (μ := μ.map (fun y => I.restrict (X · y))) (f := fun a : ℝ => a)
        L.continuous.measurable.aemeasurable aestronglyMeasurable_id
      rw [e, integral_id_gaussianReal] at h1
      exact h1.symm
    have hv : Var[L; μ.map (fun y => I.restrict (X · y))] = v χ := by
      rw [← variance_id_map L.continuous.measurable.aemeasurable, e, variance_id_gaussianReal]
    rw [hm0, hv, Real.toNNReal_coe]
    exact e
  · intro φ
    have h1 := integral_map (μ := μ) (f := fun a : ℝ => a) (hXm φ).aemeasurable
      aestronglyMeasurable_id
    rw [hlaw, integral_id_gaussianReal] at h1
    exact h1.symm
  · intro φ ψ
    have h1 := variance_add (hL2 φ) (hL2 ψ)
    rw [← hXadd, hvar, hvar, hvar] at h1
    have h2 : QuantumZipper.zeroGFFTestCov W (φ + ψ : Test W) (φ + ψ : Test W)
        = QuantumZipper.zeroGFFTestCov W φ φ + 2 * QuantumZipper.zeroGFFTestCov W φ ψ
          + QuantumZipper.zeroGFFTestCov W ψ ψ := by
      rw [zeroGFFTestCov_eq_inner hadm, zeroGFFTestCov_eq_inner hadm,
        zeroGFFTestCov_eq_inner hadm, zeroGFFTestCov_eq_inner hadm, N21_3.zbRiesz_addV hadm,
        inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (zbRiesz W φ) (zbRiesz W ψ)]
      ring
    change cov[X φ, X ψ; μ] = QuantumZipper.zeroGFFTestCov W φ ψ
    linarith

/-- The finite union of rational balls coded by `k`. -/
def ballWin (k : Finset (ℚ × ℚ × ℚ)) : Window :=
  win (⋃ q ∈ k, ball (⟨q.1, q.2.1⟩ : ℂ) q.2.2)

/-- The countable family of tests. -/
def basic (k : Finset (ℚ × ℚ × ℚ)) (c : CoordJ) : PlaneTest :=
  up (ballWin k) (LQGMetric.comb (ballWin k) c)

theorem points_ballWin (k : Finset (ℚ × ℚ × ℚ)) :
    points (ballWin k) = ⋃ q ∈ k, ball (⟨q.1, q.2.1⟩ : ℂ) q.2.2 :=
  (isOpen_biUnion fun _ _ => isOpen_ball).interior_eq

theorem tsupport_basic (k : Finset (ℚ × ℚ × ℚ)) (c : CoordJ) :
    tsupport (basic k c) ⊆ points (ballWin k) := by
  rw [basic, coe_up]
  exact (LQGMetric.comb (ballWin k) c).tsupport_subset

theorem exists_ballWin {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ k, K ⊆ points (ballWin k) ∧ points (ballWin k) ⊆ W := by
  let B : ℚ × ℚ × ℚ → Set ℂ := fun q => ball ⟨q.1, q.2.1⟩ q.2.2
  have hcov : K ⊆ ⋃ q : {q // B q ⊆ W}, B q.1 := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW z (hKW hz)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - r / 8 < z.re + r / 8 by linarith)
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show z.im - r / 8 < z.im + r / 8 by linarith)
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show r / 4 < r / 2 by linarith)
    have hd : dist z ⟨a, c⟩ < r / 4 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |z.re - a| < r / 8 := by
        rw [abs_lt]; constructor <;> linarith
      have h2 : |z.im - c| < r / 8 := by
        rw [abs_lt]; constructor <;> linarith
      simp only [Complex.sub_re, Complex.sub_im]
      linarith
    refine mem_iUnion.2 ⟨⟨(a, c, ρ), fun w hw => hball ?_⟩, ?_⟩
    · have hw' : dist w ⟨a, c⟩ < ρ := hw
      rw [mem_ball]
      calc dist w z ≤ dist w ⟨a, c⟩ + dist ⟨a, c⟩ z := dist_triangle _ _ _
        _ < r := by rw [dist_comm (⟨a, c⟩ : ℂ)]; linarith
    · exact mem_ball.2 (hd.trans hρ1)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : {q // B q ⊆ W} => B q.1)
    (fun _ => isOpen_ball) hcov
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · rw [points_ballWin, Finset.set_biUnion_finset_image]
    exact ht
  · rw [points_ballWin, Finset.set_biUnion_finset_image]
    exact iUnion₂_subset fun q _ => q.2

set_option maxHeartbeats 1000000 in
/-- The laws of the countably many pairings give the laws of all pairings. -/
theorem all_marginals {W : Window} (hadm : ZBAdmissible W) {μ : Measure PlaneField}
    [IsProbabilityMeasure μ] {m : ℂ → ℝ} (hm : ContinuousOn m (points W))
    (h : ∀ k (c : CoordJ), points (ballWin k) ⊆ points W →
      μ.map (fun y => y (basic k c)) = gaussianReal (∫ z, m z * basic k c z)
        (greenCov (points W) (basic k c) (basic k c)).toNNReal)
    (ψ : PlaneTest) (hψ : tsupport ψ ⊆ points W) :
    μ.map (fun y => y ψ) =
      gaussianReal (∫ z, m z * ψ z) (greenCov (points W) ψ ψ).toNNReal := by
  obtain ⟨k, hk1, hk2⟩ := exists_ballWin ψ.hasCompactSupport.isCompact W.isOpen hψ
  set V := ballWin k with hV
  let ψV : Test V := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hk1⟩
  obtain ⟨n, hn⟩ := exists_exhaustK_superset V ψ.hasCompactSupport.isCompact hk1
  let ψK := mkT V ψV hn
  have hψK : iotaK V n ψK = ψV := by ext; rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1
    (show ψK ∈ closure (combSub V n : Set _) by
      rw [(dense_combSub V n).closure_eq]; trivial)
  choose c hc using hs
  let Φ : ℕ → PlaneTest := fun j => basic k (c j)
  have hupψ : up V ψV = ψ := by
    ext z; rw [up_apply]; rfl
  have hΦ : Tendsto Φ atTop (𝓝 ψ) := by
    have h1 := (((N2_3R.incl V ⊤).comp (iotaK V n)).continuous.tendsto ψK).comp hlim
    have e1 : ((N2_3R.incl V ⊤).comp (iotaK V n)) ψK = ψ := by
      rw [ContinuousLinearMap.comp_apply, hψK]; exact hupψ
    rw [e1] at h1
    refine h1.congr fun j => ?_
    change N2_3R.incl V ⊤ (iotaK V n (s j)) = up V (LQGMetric.comb V (c j))
    rw [hc j]; rfl
  set K' : Set ℂ := (exhaustK V n : Set ℂ) with hK'def
  have hK' : IsCompact K' := (exhaustK V n).isCompact
  have hK'W : K' ⊆ points W := (exhaustK_subset V n).trans hk2
  have hsupp (j : ℕ) : tsupport (Φ j) ⊆ K' := by
    have e : ⇑(Φ j) = ⇑(s j) := by
      funext z
      change up V (LQGMetric.comb V (c j)) z = s j z
      rw [up_apply, hc j]; rfl
    rw [e]
    exact closure_minimal (fun z hz => by_contra fun h => hz ((s j).zero_on_compl h))
      hK'.isClosed
  have hsψ : tsupport ψ ⊆ K' := hn
  have happ (y : PlaneField) : Tendsto (fun j => y (Φ j)) atTop (𝓝 (y ψ)) :=
    (y.continuous.tendsto ψ).comp hΦ
  set T := TestFunction.toBoundedContinuousFunctionCLM ℝ (Ω := (⊤ : Window)) (F := ℝ) (n := ⊤)
    with hTdef
  have hT : Tendsto (fun j => ‖T (Φ j) - T ψ‖) atTop (𝓝 0) := by
    have := ((T.continuous.tendsto ψ).comp hΦ).sub_const (T ψ)
    simpa using this.norm
  have hmean : Tendsto (fun j => ∫ z, m z * Φ j z) atTop (𝓝 (∫ z, m z * ψ z)) := by
    have hmK : IntegrableOn (fun z => ‖m z‖) K' := (hm.mono hK'W).norm.integrableOn_compact hK'
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun j => ‖T (Φ j) - T ψ‖ * ∫ z in K', ‖m z‖) (fun j => ?_)
      (by simpa using hT.mul_const (∫ z in K', ‖m z‖))
    have hz : ∀ z ∉ K', m z * Φ j z - m z * ψ z = 0 := by
      intro z hz
      have h1 : Φ j z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hsupp j h)
      have h2 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hsψ h)
      rw [h1, h2]; ring
    rw [← integral_sub (integrable_mul hm (Φ j) ((hsupp j).trans hK'W))
      (integrable_mul hm ψ hψ), ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hmK.const_mul _) (ae_of_all _ fun z => ?_)
    have hb : ‖Φ j z - ψ z‖ ≤ ‖T (Φ j) - T ψ‖ := by
      have := BoundedContinuousFunction.norm_coe_le_norm (T (Φ j) - T ψ) z
      simpa [hTdef] using this
    calc ‖m z * Φ j z - m z * ψ z‖ = ‖m z‖ * ‖Φ j z - ψ z‖ := by rw [← mul_sub, norm_mul]
      _ ≤ ‖m z‖ * ‖T (Φ j) - T ψ‖ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ‖T (Φ j) - T ψ‖ * ‖m z‖ := mul_comm _ _
  have hcov : Tendsto (fun j => greenCov (points W) (Φ j) (Φ j)) atTop
      (𝓝 (greenCov (points W) ψ ψ)) := by
    have hcont := N21_3.continuous_greenCov_param (U := (⊤ : Window)) (V := W) hadm hK' hK'W
      (Φ := fun φ : {φ : PlaneTest // tsupport φ ⊆ K'} => φ.1) continuous_subtype_val
      (fun y => y.2)
    have ht : Tendsto (fun j => (⟨Φ j, hsupp j⟩ : {φ : PlaneTest // tsupport φ ⊆ K'}))
        atTop (𝓝 ⟨ψ, hsψ⟩) := tendsto_subtype_rng.2 hΦ
    have hc1 := (hcont.tendsto (⟨ψ, hsψ⟩ : {φ : PlaneTest // tsupport φ ⊆ K'})).comp ht
    simp only [Function.comp_def] at hc1
    exact hc1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hlim1 : Tendsto (fun j => charFun (μ.map fun y => y (Φ j)) t) atTop
      (𝓝 (charFun (μ.map fun y => y ψ) t)) := by
    have e (χ : PlaneTest) : charFun (μ.map fun y => y χ) t
        = ∫ y, Complex.exp ((t : ℂ) * (y χ : ℂ) * Complex.I) ∂μ := by
      rw [charFun_apply_real, integral_map (measurable_distOn_apply χ).aemeasurable]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    have hc : Continuous fun a : ℝ => Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) := by
      fun_prop
    simp only [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (hc.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable)
      (integrable_const 1) (fun j => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => (hc.tendsto _).comp (happ y))
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hlim2 : Tendsto (fun j => charFun (μ.map fun y => y (Φ j)) t) atTop
      (𝓝 (charFun (gaussianReal (∫ z, m z * ψ z)
        (greenCov (points W) ψ ψ).toNNReal) t)) := by
    have e (j : ℕ) : μ.map (fun y => y (Φ j)) = gaussianReal (∫ z, m z * Φ j z)
        (greenCov (points W) (Φ j) (Φ j)).toNNReal := h k (c j) hk2
    simp only [e, charFun_gaussianReal]
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.sub ?_ ?_)
    · exact (((Complex.continuous_ofReal.tendsto _).comp hmean).const_mul _).mul_const _
    · exact (((Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp
        (tendsto_real_toNNReal hcov))).mul_const _).div_const _
  exact tendsto_nhds_unique hlim1 hlim2

end IGBlueprint.Lib.N29_7.Marginals
