import IGBlueprint.Lib.N39_3FinIso
import IGBlueprint.Lib.N9_5G
import IGBlueprint.Lib.N25_2Far

/-!
# Node 39.3: Cameron and Martin for a vector of the energy space

`exists_fn`: every vector `v` of the energy space is a function `w`. `cm_seq`: the field shifted by `w` has a square integrable
density, the limit of the densities `dn φ` for tests `φ` whose vectors tend to `v`. `tv_vec`: the distance is at most
`√(exp ‖v‖² - 1)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3

variable {D : Window}

/-- `w` is the function of `v`. -/
def FnOf (D : Window) (w : ℂ → ℝ) (v : EH D) : Prop :=
  LocallyIntegrableOn w (points D) ∧ ∀ φ : Test D, ∫ z, w z * φ z = ⟪rz φ, v⟫

theorem exists_fn (hD : Bornology.IsBounded (points D)) (hne : (points D).Nonempty) (v : EH D) : ∃ w, FnOf D w v := by
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin D v)
  choose u hu using hx
  have hl' : Tendsto (fun n => gradLin D (u n)) atTop (𝓝 v) := by simpa only [hu] using hl
  have hb : (⊥ : Window) ≤ D := bot_le
  have hv : v ∈ (sub hb)ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun y hy => ?_
    refine sub_ind hb (S := {y | ⟪y, v⟫ = 0}) (isClosed_eq (by fun_prop) continuous_const) (fun f => ?_) hy
    have h0 : inc hb f = 0 := Subtype.ext (funext fun x => image_eq_zero_of_notMem_tsupport fun h => f.2.2.2 h)
    change ⟪gradLin D (inc hb f), v⟫ = 0
    rw [h0, map_zero, inner_zero_left]
  obtain ⟨w, -, hw, hlim, -⟩ := lim_rep hD hne hb hv hl'
  refine ⟨w, (hw.locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun φ => ?_⟩
  have h1 := pair_lim (fun n => zs_memLp (u n).2) hw (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport (p := 2)) hlim
  refine tendsto_nhds_unique h1 ?_
  have h2 : Tendsto (fun n => ⟪rz φ, gradLin D (u n)⟫) atTop (𝓝 ⟪rz φ, v⟫) := tendsto_const_nhds.inner hl'
  exact h2.congr fun n => rz_inner (adm_bdd hD) hne φ (u n)

theorem fn_apply {w : ℂ → ℝ} {v : EH D} (h : FnOf D w v) (φ : Test D) : regular D w φ = ⟪rz φ, v⟫ := by
  rw [N25_2.regular_apply h.1, h.2]

/-- The density for a test. -/
def dn (φ : Test D) (h : Fld D) : ℝ := Real.exp (h φ - greenCov (points D) φ φ / 2)

section

variable (hD : Bornology.IsBounded (points D)) (hne : (points D).Nonempty)
include hD hne

omit hne in
theorem cm_test (φ : Test D) {w : ℂ → ℝ} (hw : FnOf D w (rz φ)) : gffLaw D w = weight (gffLaw D 0) (dn φ) := by
  have hA := adm_bdd hD
  have h1 := IGBlueprint.Lib.N9_5.cm_green hA (m := fun _ => 0) locallyIntegrableOn_zero φ (G := regular D w) fun g => by
    rw [fn_apply hw, cov_eq hA, real_inner_comm]
  have h2 := law_shift hA hw.1
  refine h2.symm.trans (h1.trans ?_)
  unfold weight dn
  congr 1
  funext T
  rw [N25_2.regular_zero]
  simp only [sub_zero]

theorem dn_int (φ : Test D) : Integrable (dn φ) (gffLaw D 0) ∧ ∫ h, dn φ h ∂gffLaw D 0 = 1 := by
  obtain ⟨w, hw⟩ := exists_fn hD hne (rz φ)
  have h1 := cm_test hD φ hw
  have hp : IsProbabilityMeasure (gffLaw D w) := N25_2.isProbabilityMeasure_gffLaw (adm_bdd hD) hw.1
  have hm : Measurable (dn φ) := by
    exact Real.measurable_exp.comp ((N25_2.measurable_eval φ).sub_const _)
  have h2 : ∫⁻ h, ENNReal.ofReal (dn φ h) ∂gffLaw D 0 = 1 := by
    have := hp.measure_univ
    rwa [h1, weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have h3 : Integrable (dn φ) (gffLaw D 0) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun h => (Real.exp_pos _).le : 0 ≤ᵐ[_] dn φ), h2]
    exact ENNReal.one_lt_top
  refine ⟨h3, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun h => (Real.exp_pos _).le : 0 ≤ᵐ[_] dn φ) h3.1, h2, ENNReal.toReal_one]

theorem dn_mul (φ ψ : Test D) (h : Fld D) : dn φ h * dn ψ h = Real.exp ⟪rz φ, rz ψ⟫ * dn (φ + ψ) h := by
  have hA := adm_bdd hD
  have h1 : rz (φ + ψ) = rz φ + rz ψ := (rzL hA hne).map_add φ ψ
  have h2 : greenCov (points D) ((φ + ψ : Test D) : ℂ → ℝ) ((φ + ψ : Test D) : ℂ → ℝ) =
      greenCov (points D) φ φ + 2 * ⟪rz φ, rz ψ⟫ + greenCov (points D) ψ ψ := by
    rw [cov_eq hA (φ + ψ), cov_eq hA φ, cov_eq hA ψ, h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact norm_add_sq_real _ _
  unfold dn
  rw [← Real.exp_add, ← Real.exp_add, map_add, h2]
  congr 1
  ring

theorem dn_int_mul (φ ψ : Test D) : Integrable (fun h => dn φ h * dn ψ h) (gffLaw D 0) ∧
    ∫ h, dn φ h * dn ψ h ∂gffLaw D 0 = Real.exp ⟪rz φ, rz ψ⟫ := by
  obtain ⟨h1, h2⟩ := dn_int hD hne (φ + ψ)
  simp only [dn_mul hD hne φ ψ]
  exact ⟨h1.const_mul _, by rw [integral_const_mul, h2, mul_one]⟩

theorem dn_memLp (φ : Test D) : MemLp (dn φ) 2 (gffLaw D 0) := by
  refine (memLp_two_iff_integrable_sq (dn_int hD hne φ).1.1).2 ?_
  simpa only [sq] using (dn_int_mul hD hne φ φ).1

/-- The densities as vectors. -/
def dv (φ : Test D) : Lp ℝ 2 (gffLaw D 0) := (dn_memLp hD hne φ).toLp _

theorem dv_inner (φ ψ : Test D) : ⟪dv hD hne φ, dv hD hne ψ⟫ = Real.exp ⟪rz φ, rz ψ⟫ := by
  rw [← (dn_int_mul hD hne φ ψ).2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(dn_memLp hD hne φ).coeFn_toLp, (dn_memLp hD hne ψ).coeFn_toLp] with h h1 h2
  change ⟪(dn_memLp hD hne φ).toLp _ h, (dn_memLp hD hne ψ).toLp _ h⟫ = _
  rw [h1, h2]
  exact mul_comm _ _

/-- **Cameron and Martin**, with a density which is a limit. -/
theorem cm_seq {v : EH D} {φ : ℕ → Test D} (hφ : Tendsto (fun n => rz (φ n)) atTop (𝓝 v)) {w : ℂ → ℝ} (hw : FnOf D w v) :
    ∃ ρ : Lp ℝ 2 (gffLaw D 0), Tendsto (fun n => dv hD hne (φ n)) atTop (𝓝 ρ) ∧ (∀ᵐ h ∂gffLaw D 0, 0 ≤ ρ h) ∧
      ‖ρ‖ ^ 2 = Real.exp (‖v‖ ^ 2) ∧ ∫ h, ρ h ∂gffLaw D 0 = 1 ∧ gffLaw D w = weight (gffLaw D 0) ρ := by
  have hA := adm_bdd hD
  have hp := prob_zero hA
  have hii : Tendsto (fun p : ℕ × ℕ => ⟪rz (φ p.1), rz (φ p.2)⟫) atTop (𝓝 (‖v‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq, ← prod_atTop_atTop_eq]
    exact (hφ.comp tendsto_fst).inner (hφ.comp tendsto_snd)
  have hC : CauchySeq fun n => dv hD hne (φ n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hd : Tendsto (fun n => (n, n)) atTop (atTop : Filter (ℕ × ℕ)) := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
    have h1 : Tendsto (fun p : ℕ × ℕ => Real.exp ⟪rz (φ p.1), rz (φ p.1)⟫ - 2 * Real.exp ⟪rz (φ p.1), rz (φ p.2)⟫ +
        Real.exp ⟪rz (φ p.2), rz (φ p.2)⟫) atTop (𝓝 0) := by
      have a1 : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
      have a2 : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
      have b1 := (Real.continuous_exp.tendsto _).comp ((hii.comp hd).comp a1)
      have b2 := (Real.continuous_exp.tendsto _).comp ((hii.comp hd).comp a2)
      have b3 := (Real.continuous_exp.tendsto _).comp hii
      have := (b1.sub (b3.const_mul 2)).add b2
      rw [show Real.exp (‖v‖ ^ 2) - 2 * Real.exp (‖v‖ ^ 2) + Real.exp (‖v‖ ^ 2) = 0 by ring] at this
      exact this
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun p => ?_
    rw [dist_eq_norm, ← dv_inner hD hne, ← dv_inner hD hne, ← dv_inner hD hne, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨ρ, hρ⟩ := cauchySeq_tendsto_of_complete hC
  have hρi : Integrable ρ (gffLaw D 0) := (Lp.memLp ρ).integrable one_le_two
  -- integrals against bounded functions converge
  have hlim : ∀ g : Fld D → ℂ, AEStronglyMeasurable g (gffLaw D 0) → (∀ h, ‖g h‖ ≤ 1) →
      Tendsto (fun n => ∫ h, g h * dn (φ n) h ∂gffLaw D 0) atTop (𝓝 (∫ h, g h * ρ h ∂gffLaw D 0)) := by
    intro g hg hg1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hρ)
    have i1 : ∀ {f : Fld D → ℝ}, Integrable f (gffLaw D 0) → Integrable (fun h => g h * f h) (gffLaw D 0) := fun hf =>
      (hf.ofReal (𝕜 := ℂ)).bdd_mul hg (.of_forall hg1)
    have h0 : MemLp (fun h => dn (φ n) h - ρ h) 2 (gffLaw D 0) := (dn_memLp hD hne _).sub (Lp.memLp ρ)
    rw [← integral_sub (i1 (dn_int hD hne _).1) (i1 hρi)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (h0.integrable one_le_two).abs (.of_forall fun h => ?_)).trans ((N25_2.integral_abs_le_sqrt h0).trans ?_))
    · change ‖g h * (dn (φ n) h : ℂ) - g h * (ρ h : ℂ)‖ ≤ |dn (φ n) h - ρ h|
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg1 h)
    · refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, le_of_eq ?_⟩
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (dv hD hne (φ n)) ρ, (dn_memLp hD hne (φ n)).coeFn_toLp] with h h1 h2
      rw [h1, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      congr 2
      exact h2.symm
  have hsq : Tendsto (fun n => ‖dv hD hne (φ n)‖ ^ 2) atTop (𝓝 (Real.exp (‖v‖ ^ 2))) := by
    have := (Real.continuous_exp.tendsto _).comp ((hφ.inner hφ))
    rw [real_inner_self_eq_norm_sq] at this
    exact this.congr fun n => by rw [← real_inner_self_eq_norm_sq, dv_inner]; rfl
  have h0 : ∀ᵐ h ∂gffLaw D 0, 0 ≤ ρ h := by
    obtain ⟨ns, -, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hρ).exists_seq_tendsto_ae
    filter_upwards [h1, ae_all_iff.2 fun n => (dn_memLp hD hne (φ n)).coeFn_toLp] with h h2 h3
    refine ge_of_tendsto h2 (.of_forall fun k => ?_)
    have h4 : dv hD hne (φ (ns k)) h = dn (φ (ns k)) h := h3 (ns k)
    rw [h4]
    exact (Real.exp_pos _).le
  have h1 : ∫ h, ρ h ∂gffLaw D 0 = 1 := by
    have h2 := hlim (fun _ => 1) aestronglyMeasurable_const (fun _ => by simp)
    simp only [one_mul] at h2
    have h3 : ∀ n, ∫ h, (dn (φ n) h : ℂ) ∂gffLaw D 0 = 1 := fun n => by
      rw [integral_complex_ofReal, (dn_int hD hne _).2, Complex.ofReal_one]
    simp only [h3] at h2
    have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
    rw [integral_complex_ofReal] at h4
    exact_mod_cast h4
  refine ⟨ρ, hρ, h0, tendsto_nhds_unique (hρ.norm.pow 2) hsq, h1, ?_⟩
  -- the law
  have hQ : IsProbabilityMeasure (weight (gffLaw D 0) ρ) := by
    refine ⟨?_⟩
    rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hρi h0, h1,
      ENNReal.ofReal_one]
  have hwt : ∀ (r : Fld D → ℝ) (g : Fld D → ℂ), AEMeasurable r (gffLaw D 0) → (∀ᵐ h ∂gffLaw D 0, 0 ≤ r h) →
      ∫ h, g h ∂weight (gffLaw D 0) r = ∫ h, g h * r h ∂gffLaw D 0 := by
    intro r g hr hr0
    rw [weight, integral_withDensity_eq_integral_toReal_smul₀ hr.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hr0] with h hh
    rw [ENNReal.toReal_ofReal hh, Complex.real_smul, mul_comm]
  have hch : ∀ ψ : Test D, ∫ h, cis (h ψ) ∂weight (gffLaw D 0) ρ = charGaussian (∫ z, w z * ψ z) (greenCov (points D) ψ ψ) := by
    intro ψ
    rw [hwt _ _ (Lp.aestronglyMeasurable ρ).aemeasurable h0, hw.2]
    refine tendsto_nhds_unique (hlim (fun h => cis (h ψ)) (cont_cis.measurable.comp (N25_2.measurable_eval ψ)).aestronglyMeasurable
      fun h => (Complex.norm_exp_ofReal_mul_I _).le) ?_
    have h2 : ∀ n, ∫ h, cis (h ψ) * dn (φ n) h ∂gffLaw D 0 = charGaussian ⟪rz ψ, rz (φ n)⟫ (greenCov (points D) ψ ψ) := fun n => by
      obtain ⟨wn, hwn⟩ := exists_fn hD hne (rz (φ n))
      rw [← hwt _ _ (dn_int hD hne _).1.1.aemeasurable (.of_forall fun h => (Real.exp_pos _).le), ← cm_test hD _ hwn, ← hwn.2]
      exact N26_1Fin.gff_char hA (N25_2.gff_gffLaw hA hwn.1) ψ
    simp only [h2]
    have hcc : Continuous fun q : ℝ => charGaussian q (greenCov (points D) ψ ψ) := by unfold charGaussian; fun_prop
    exact (hcc.tendsto _).comp (tendsto_const_nhds.inner hφ)
  have h3 := N27_1Fin.map_eq_gff hA hw.1 (N26_1Fin.gff_of_char hA hw.1 (h := id) (P := weight (gffLaw D 0) ρ) measurable_id hch)
  rw [Measure.map_id] at h3
  exact h3.symm

/-- **The distance of the shifted field.** -/
theorem tv_vec {v : EH D} {w : ℂ → ℝ} (hw : FnOf D w v) {S : Set (Fld D)} (hS : MeasurableSet S) :
    gffLaw D w S ≤ gffLaw D 0 S + ENNReal.ofReal √(Real.exp (‖v‖ ^ 2) - 1) := by
  have hA := adm_bdd hD
  have hp := prob_zero hA
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 (dense_rz hA hne v)
  choose φ hφ using hx
  have hl' : Tendsto (fun n => rz (φ n)) atTop (𝓝 v) := hl.congr fun n => (hφ n).symm
  obtain ⟨ρ, -, h0, h1, h2, h3⟩ := cm_seq hD hne hl' hw
  have hρ := Lp.memLp ρ
  have hρi : Integrable ρ (gffLaw D 0) := hρ.integrable one_le_two
  have h4 : MemLp (fun h => ρ h - 1) 2 (gffLaw D 0) := hρ.sub (memLp_const 1)
  have h5 : ∫ h, (ρ h - 1) ^ 2 ∂gffLaw D 0 = Real.exp (‖v‖ ^ 2) - 1 := by
    have h6 : ∫ h, ρ h ^ 2 ∂gffLaw D 0 = Real.exp (‖v‖ ^ 2) := by
      rw [← h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun h => ?_)
      change _ = ⟪ρ h, ρ h⟫
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have h7 : ∀ h, (ρ h - 1) ^ 2 = ρ h ^ 2 - 2 * ρ h + 1 := fun h => by ring
    simp only [h7]
    refine ((integral_add (hρ.integrable_sq.sub (hρi.const_mul 2)) (integrable_const _)).trans
      (congrArg (· + _) (integral_sub hρ.integrable_sq (hρi.const_mul 2)))).trans ?_
    rw [integral_const_mul, h6, h2]
    simp; ring
  have h6 : ∫ h in S, ρ h ∂gffLaw D 0 ≤ (gffLaw D 0).real S + √(Real.exp (‖v‖ ^ 2) - 1) := by
    have h7 : ∫ h in S, ρ h ∂gffLaw D 0 = ∫ h in S, (ρ h - 1) ∂gffLaw D 0 + (gffLaw D 0).real S := by
      rw [integral_sub hρi.integrableOn (integrable_const _)]; simp
    have h8 : ∫ h in S, (ρ h - 1) ∂gffLaw D 0 ≤ ∫ h, |ρ h - 1| ∂gffLaw D 0 :=
      (integral_mono (h4.integrable one_le_two).integrableOn (h4.integrable one_le_two).abs.integrableOn fun h => le_abs_self _).trans
        (setIntegral_le_integral (h4.integrable one_le_two).abs (.of_forall fun h => abs_nonneg _))
    have h9 := N25_2.integral_abs_le_sqrt h4
    rw [h5] at h9
    linarith
  rw [h3, weight, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hρi.integrableOn (ae_restrict_of_ae h0)]
  refine (ENNReal.ofReal_le_ofReal h6).trans ?_
  rw [ENNReal.ofReal_add measureReal_nonneg (Real.sqrt_nonneg _), ofReal_measureReal]

end

end IGBlueprint.Lib.N39_3Fin
