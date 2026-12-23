import IGBlueprint.Lib.N79_2DiskCM

/-! The Cameron-Martin density of a shift in a window of the unit disk, with its second moment, and
the two-sided bound between the two laws which depends only on the size of the shift. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N79_2

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin
  IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N4_1 MarkovZB MarkovHarm

variable {W : Window}

/-- **The density of a limit of compactly supported shifts**, with its second moment. -/
theorem density_shift_limW (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld W}
    (hh : IsZeroBoundaryGFF W h P) {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points W))
    (f : ℕ → zsSub (W : Set ℂ)) (v : GradSpace (W : Set ℂ))
    (hfv : Tendsto (fun n => gradFeat (W : Set ℂ) (f n).1) atTop (𝓝 v))
    (hfg : ∀ φ : Test W, Tendsto (fun n => ∫ z, (f n).1 z * φ z) atTop
      (𝓝 (∫ z, g z * φ z))) :
    ∃ D : Ω → ℝ, Measurable D ∧ (∀ᵐ ω ∂P, 0 ≤ D ω) ∧ MemLp D 2 P ∧
      ∫ ω, D ω ^ 2 ∂P = Real.exp (‖v‖ ^ 2) ∧
      (P.withDensity fun ω => ENNReal.ofReal (D ω)).map h =
        (P.map h).map (· + regular W g) := by
  set X : Test W → Ω → ℝ := fun φ ω => h ω φ with hXdef
  have hX : IsZBGFFProcess W X P := hh.process
  set σ : ℕ → Test W →₀ ℝ := fun n => MQ.cmSigma (f n) with hσ
  have hc : Tendsto (fun p : ℕ × ℕ => cov[CameronMartin.comb X (σ p.1),
      CameronMartin.comb X (σ p.2); P]) atTop (𝓝 ⟪v, v⟫) := by
    have e : ∀ p : ℕ × ℕ, cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); P] =
        ⟪gradFeat (W : Set ℂ) (f p.1).1, gradFeat (W : Set ℂ) (f p.2).1⟫ := by
      intro p
      rw [hσ, comb_cmSigmaW, comb_cmSigmaW, hX.covariance_eq, zeroGFFTestCov_eq_inner hadm,
        MQ.zbRiesz_cmTestOn_mq hadm, MQ.zbRiesz_cmTestOn_mq hadm]
    simp only [e]
    rw [← prod_atTop_atTop_eq]
    exact (hfv.comp tendsto_fst).inner (hfv.comp tendsto_snd)
  have hm : ∀ φ : Test W, Tendsto (fun n => covShift X P (σ n) φ) atTop
      (𝓝 (∫ z, g z * φ z)) := by
    intro φ
    have e : ∀ n, covShift X P (σ n) φ = ∫ z, (f n).1 z * φ z := fun n =>
      MQ.covShift_cmSigma hadm hne hX (f n) φ
    simp only [e]
    exact hfg φ
  obtain ⟨D, hDm, hD0, hD2, hDL, hlim⟩ :=
    GaussCM.exists_L2_limit hX.gaussian hX.measurable hX.centered σ _ hc
  obtain ⟨-, hD⟩ := GaussCM.density_of_limit hX.gaussian hX.measurable hX.centered σ _ hm D hDm
    hD0 hD2 hlim
  refine ⟨D, hDm, hD0, hD2, ?_, ?_⟩
  · have hF : ∀ n, MemLp (tiltDensity X P (σ n)) 2 P := fun n =>
      GaussCM.memLp_tiltDensity hX.gaussian hX.measurable hX.centered (σ n)
    have hnorm : ∀ {u : Ω → ℝ} (hu : MemLp u 2 P), ‖hu.toLp u‖ ^ 2 = ∫ ω, u ω ^ 2 ∂P := by
      intro u hu
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp] with ω h1
      simp only [h1, RCLike.inner_apply, conj_trivial, sq]
    have hT : Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hD2.toLp D)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hDL.congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [(hF n).coeFn_toLp, hD2.coeFn_toLp] with ω h1 h2
      simp only [Pi.sub_apply, h1, h2]
    have h1 := hT.norm.pow 2
    have h2 : Tendsto (fun n => ‖(hF n).toLp _‖ ^ 2) atTop (𝓝 (Real.exp (‖v‖ ^ 2))) := by
      have e : ∀ n, ‖(hF n).toLp _‖ ^ 2 =
          Real.exp (cov[CameronMartin.comb X (σ n), CameronMartin.comb X (σ n); P]) := by
        intro n
        rw [hnorm, ← GaussCM.integral_tiltDensity_mul hX.gaussian hX.measurable hX.centered]
        simp only [sq]
      simp only [e]
      rw [← real_inner_self_eq_norm_sq]
      have hdg : Tendsto (fun n : ℕ => (n, n)) atTop atTop := by
        rw [← prod_atTop_atTop_eq]
        exact tendsto_id.prodMk tendsto_id
      have hdiag : ∀ (g : ℕ × ℕ → ℝ) (l : ℝ), Tendsto g atTop (𝓝 l) →
          Tendsto (fun n => g (n, n)) atTop (𝓝 l) := fun g l hg => hg.comp hdg
      have h3 := hdiag (fun p => cov[CameronMartin.comb X (σ p.1),
        CameronMartin.comb X (σ p.2); P]) _ hc
      exact h3.rexp
    rw [← hnorm hD2]
    exact tendsto_nhds_unique h1 h2
  · have hev : ((P.withDensity fun ω => ENNReal.ofReal (D ω)).map h).map N25_2.ev =
        ((P.map h).map (· + regular W g)).map N25_2.ev := by
      have hadd := N25_2.measurable_add_fld (regular W g)
      rw [Measure.map_map N25_2.measurable_ev hh.measurable,
        Measure.map_map N25_2.measurable_ev hadd, Measure.map_map
        (N25_2.measurable_ev.comp hadd) hh.measurable]
      refine Eq.trans ?_ (hD.trans (congrArg (fun F => P.map F) ?_))
      · rfl
      funext ω j
      show h ω j + ∫ x, g x * j x = (h ω + regular W g) j
      rw [show (h ω + regular W g) j = h ω j + regular W g j from rfl, N25_2.regular_apply hg]
    refine Measure.ext fun s hs => ?_
    rcases hs with ⟨B, hB, rfl⟩
    have e := congrArg (fun μ => μ B) hev
    rw [Measure.map_apply N25_2.measurable_ev hB, Measure.map_apply N25_2.measurable_ev hB] at e
    exact e

/-- Cauchy-Schwarz for a density with a given second moment. -/
theorem real_le_of_density {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → E} (hh : Measurable h) {D : Ω → ℝ}
    (hDm : Measurable D) (hD0 : ∀ᵐ ω ∂P, 0 ≤ D ω) (hD2 : MemLp D 2 P) {c : ℝ}
    (hc : ∫ ω, D ω ^ 2 ∂P = Real.exp c) {S : Set E} (hS : MeasurableSet S) :
    ((P.withDensity fun ω => ENNReal.ofReal (D ω)).map h).real S ≤
      Real.exp (c / 2) * Real.sqrt ((P.map h).real S) := by
  set A := h ⁻¹' S with hA
  have hAm : MeasurableSet A := hh hS
  have hDi : Integrable D P := hD2.integrable one_le_two
  have h1 : ((P.withDensity fun ω => ENNReal.ofReal (D ω)).map h).real S =
      ∫ ω, D ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P := by
    rw [measureReal_def, Measure.map_apply hh hS, ← hA, withDensity_apply _ hAm,
      ← ofReal_integral_eq_lintegral_ofReal hDi.integrableOn (ae_restrict_of_ae hD0),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hD0)),
      ← integral_indicator hAm]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ A <;> simp [hω]
  have h2 : (P.map h).real S = P.real A := by
    rw [measureReal_def, Measure.map_apply hh hS, measureReal_def]
  have hi : MemLp (A.indicator fun _ => (1 : ℝ)) 2 P := (memLp_const 1).indicator hAm
  have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
    (f := D) (g := A.indicator fun _ => (1 : ℝ)) Real.HolderConjugate.two_two hD0
    (Eventually.of_forall fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    (by simpa using hD2) (by simpa using hi)
  have h4 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ^ (2 : ℝ) ∂P = P.real A := by
    rw [show (fun ω => A.indicator (fun _ => (1 : ℝ)) ω ^ (2 : ℝ)) =
      A.indicator fun _ => (1 : ℝ) from funext fun ω => by by_cases hω : ω ∈ A <;> simp [hω]]
    rw [integral_indicator_const _ hAm, smul_eq_mul, mul_one]
  have h5 : ∫ ω, D ω ^ (2 : ℝ) ∂P = Real.exp c := by
    simpa only [Real.rpow_two] using hc
  rw [h1, h2]
  refine h3.trans (le_of_eq ?_)
  rw [h4, h5, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.exp_half]

theorem regular_neg_of {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points W)) :
    regular W (-g) = -regular W g := by
  have e : ∀ φ : Test W, regular W (-g) φ = -regular W g φ := fun φ => by
    rw [N25_2.regular_apply hg.neg, N25_2.regular_apply hg, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp)
  exact DFunLike.ext _ _ fun φ => e φ

theorem DiskCut.neg {G : ℂ → ℝ} (hG : DiskCut W G) : DiskCut W (-G) := by
  obtain ⟨M, hM0, hM⟩ := hG.bound
  obtain ⟨K, hK, hKW, hGK⟩ := hG.supp
  refine ⟨hG.smooth.neg, ⟨M, hM0, fun z hz => ?_⟩, K, hK, hKW, fun z hz h => hGK z hz ?_⟩
  · rw [Pi.neg_apply, abs_neg, fderiv_neg, norm_neg]
    exact hM z hz
  · simpa using h

/-- **Cameron-Martin in a window of the disk, with bounds.** The two laws are bounded by each
other with a constant which depends only on the size `M` of the shift. -/
theorem exists_bound_shift_disk : ∃ C : ℝ, ∀ (W : Window), points W ⊆ ball 0 1 →
    (points W).Nonempty → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Fld W), IsZeroBoundaryGFF W h P →
    ∀ (G : ℂ → ℝ), DiskCut W G → ∀ M : ℝ, 0 ≤ M →
    (∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ M * rho z ∧ ‖fderiv ℝ G z‖ ≤ M) →
    ∀ S : Set (Fld W), MeasurableSet S →
      ((P.map h).map (· + regular W G)).real S ≤
          Real.exp (C * M ^ 2) * Real.sqrt ((P.map h).real S) ∧
        (P.map h).real S ≤
          Real.exp (C * M ^ 2) * Real.sqrt (((P.map h).map (· + regular W G)).real S) := by
  obtain ⟨B, hB⟩ := exists_deriv_bound_st
  refine ⟨(4 * (B : ℝ) + 1) ^ 2 / 4, fun W hWD hne Ω _ P _ h hh G hG M hM0 hM => ?_⟩
  have key : ∀ G : ℂ → ℝ, DiskCut W G →
      (∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ M * rho z ∧ ‖fderiv ℝ G z‖ ≤ M) →
      ∀ S : Set (Fld W), MeasurableSet S → ((P.map h).map (· + regular W G)).real S ≤
        Real.exp ((4 * (B : ℝ) + 1) ^ 2 / 4 * M ^ 2) * Real.sqrt ((P.map h).real S) := by
    intro G hG hM S hS
    obtain ⟨v, hv⟩ := exists_tendsto_gradFeat_cutD hG hWD
    obtain ⟨D, hDm, hD0, hD2, hDs, hmap⟩ := density_shift_limW
      (zbAdmissible_of_subset_disk hWD) hne hh (locallyIntegrableOn_diskCut hG hWD)
      (fun n => ⟨cutD G n, mem_zeroSpace_cutD hG n⟩) v hv (tendsto_integral_cutD hG hWD)
    have hle : ‖v‖ ^ 2 ≤ (M * 4 * B + M) ^ 2 / 2 := by
      refine le_of_tendsto (hv.norm.pow 2) (Eventually.of_forall fun n => ?_)
      have hV := isDNSpace_zeroSpace (points W)
      have hmem := mem_zeroSpace_cutD hG n
      rw [norm_gradFeat_sq (hV.smooth _ hmem) (hV.energy _ hmem)]
      unfold dirichletEnergyOn
      have hfin : volume (points W) ≠ ⊤ :=
        ((measure_mono hWD).trans_lt measure_ball_lt_top).ne
      have hvol : volume.real (points W) ≤ Real.pi := by
        refine (measureReal_mono hWD measure_ball_lt_top.ne).trans (le_of_eq ?_)
        rw [measureReal_def, Complex.volume_ball]
        simp
      have hint : ∫ z in points W, ‖fderiv ℝ (cutD G n) z‖ ^ 2 ≤
          (M * 4 * B + M) ^ 2 * Real.pi := by
        have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := points W)
          (f := fun z => ‖fderiv ℝ (cutD G n) z‖ ^ 2) (C := (M * 4 * B + M) ^ 2)
          hfin.lt_top (fun z _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_cutD_le hG hB hM0 hM n z) 2)
        exact (Real.le_norm_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)))
      calc (2 * Real.pi)⁻¹ * ∫ z in points W, ‖fderiv ℝ (cutD G n) z‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * ((M * 4 * B + M) ^ 2 * Real.pi) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = (M * 4 * B + M) ^ 2 / 2 := by
            field_simp
    rw [← hmap]
    refine (real_le_of_density hh.measurable hDm hD0 hD2 hDs hS).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _))
    have e : (4 * (B : ℝ) + 1) ^ 2 / 4 * M ^ 2 = (M * 4 * B + M) ^ 2 / 2 / 2 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hle zero_le_two
  intro S hS
  refine ⟨key G hG hM S hS, ?_⟩
  have hGl := locallyIntegrableOn_diskCut hG hWD
  have hneg : ∀ z ∈ ball (0 : ℂ) 1, |(-G) z| ≤ M * rho z ∧ ‖fderiv ℝ (-G) z‖ ≤ M := by
    intro z hz
    rw [Pi.neg_apply, abs_neg, fderiv_neg, norm_neg]
    exact hM z hz
  have hT : MeasurableSet ((· + regular W G) ⁻¹' S) := N25_2.measurable_add_fld _ hS
  have h1 := key (-G) hG.neg hneg _ hT
  have e1 : ((P.map h).map (· + regular W (-G))).real ((· + regular W G) ⁻¹' S) =
      (P.map h).real S := by
    rw [measureReal_def, Measure.map_apply (N25_2.measurable_add_fld _) hT, measureReal_def]
    congr 2
    ext x
    simp only [mem_preimage, regular_neg_of hGl, neg_add_cancel_right]
  have e2 : (P.map h).real ((· + regular W G) ⁻¹' S) =
      ((P.map h).map (· + regular W G)).real S := by
    rw [measureReal_def, measureReal_def, Measure.map_apply (N25_2.measurable_add_fld _) hS]
  rwa [e1, e2] at h1

#print axioms exists_bound_shift_disk

end IGBlueprint.Lib.N79_2
