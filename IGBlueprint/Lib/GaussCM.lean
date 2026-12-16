import QuantumZipper.Proofs.Probability.CameronMartin

/-!
# Cameron–Martin for a limit of finite shifts

Let `X : I → Ω → ℝ` be a centred Gaussian process and `σ n : I →₀ ℝ` finite combinations whose
Gaussian coordinates `Xσ n` converge in `L²` (the covariances `cov[Xσ n, Xσ k]` converge to a
common limit `c`), with shifts `K(·, σ n) → m` pointwise. Then the law of `X + m` is the law of `X`
under a density (`exists_density`), the `L²` limit of the Cameron–Martin densities
`exp(Xσ n − K(σ n, σ n)/2)`, and the laws of `X + m` and `X` are mutually absolutely continuous
(`map_shift_ac`, `map_shift_equiv`). The density is `exp(Y − c/2)` for the `L²` limit `Y` of the
Gaussian coordinates `Xσ n` (`exists_coordinate`).

Route: `∫ D σ · D τ = exp cov[Xσ, Xτ]` (the exponential moment of a centred Gaussian), so the
densities are Cauchy in `L²`; the `L²` limit `D` satisfies `∫ Ψ D = lim ∫ Ψ D n` for bounded `Ψ`;
on finite-dimensional marginals and bounded continuous test functions, QZ's
`integral_mul_tiltDensity` and dominated convergence identify `D · P` mapped by `X` with the law of
`X + m`; measurable cylinders then give equality on the path space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.GaussCM

open QuantumZipper.CameronMartin

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : I → Ω → ℝ}

section Lemmas

variable (hX : IsGaussianProcess X P) (hmeas : ∀ i, Measurable (X i))
  (hcent : ∀ i, P[X i] = 0)
include hX

theorem memLp_comb (σ : I →₀ ℝ) : MemLp (comb X σ) 2 P :=
  memLp_two_finsetComb hX σ.support σ

theorem covNorm_eq_cov (σ : I →₀ ℝ) : covNorm X P σ = cov[comb X σ, comb X σ; P] := by
  rw [covariance_self (memLp_comb hX σ).aemeasurable, variance_comb hX]

include hmeas hcent

theorem memLp_tiltDensity (σ : I →₀ ℝ) : MemLp (tiltDensity X P σ) 2 P :=
  (memLp_two_iff_integrable_sq (measurable_tiltDensity hX hmeas σ).aestronglyMeasurable).2
    (integral_tiltDensity_sq hX hmeas hcent σ).1

/-- `∫ D σ · D τ = exp cov[Xσ, Xτ]`. -/
theorem integral_tiltDensity_mul (σ τ : I →₀ ℝ) :
    ∫ ω, tiltDensity X P σ ω * tiltDensity X P τ ω ∂P =
      Real.exp (cov[comb X σ, comb X τ; P]) := by
  have := hX.isProbabilityMeasure
  classical
  set J := σ.support ∪ τ.support
  have hZ := hasGaussianLaw_finsetComb hX J (fun i => σ i + τ i)
  have hZm := integral_finsetComb hX hcent J (fun i => σ i + τ i)
  obtain ⟨-, he⟩ := gauss_exp hX hcent hZ hZm
  have eZ : (fun ω => ∑ i ∈ J, (σ i + τ i) * X i ω) = comb X σ + comb X τ := by
    funext ω
    simp only [Pi.add_apply]
    rw [comb_eq_sum_subset hX σ Finset.subset_union_left, comb_eq_sum_subset hX τ
      Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have he' : ∫ ω, Real.exp ((comb X σ + comb X τ) ω) ∂P =
      Real.exp (Var[comb X σ + comb X τ; P] / 2) := by
    rw [← eZ]; exact he
  rw [variance_add (memLp_comb hX σ) (memLp_comb hX τ),
    ← covariance_self (memLp_comb hX σ).aemeasurable,
    ← covariance_self (memLp_comb hX τ).aemeasurable] at he'
  have e : (fun ω => tiltDensity X P σ ω * tiltDensity X P τ ω) = fun ω =>
      Real.exp ((comb X σ + comb X τ) ω) *
        Real.exp (-(covNorm X P σ / 2 + covNorm X P τ / 2)) := by
    funext ω
    simp only [tiltDensity, Pi.add_apply, ← Real.exp_add]
    congr 1
    ring
  rw [e, integral_mul_const, he', ← Real.exp_add, covNorm_eq_cov hX σ, covNorm_eq_cov hX τ]
  congr 1
  ring

end Lemmas

theorem tendsto_diag_fst : Tendsto (fun p : ℕ × ℕ => (p.1, p.1)) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst.prodMk tendsto_fst

theorem tendsto_diag_snd : Tendsto (fun p : ℕ × ℕ => (p.2, p.2)) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd.prodMk tendsto_snd

section Limit

variable (hX : IsGaussianProcess X P) (hmeas : ∀ i, Measurable (X i))
  (hcent : ∀ i, P[X i] = 0)
include hX hmeas hcent

/-- **The `L²` limit of the Cameron–Martin densities.** -/
theorem exists_L2_limit (σ : ℕ → I →₀ ℝ) (c : ℝ)
    (hc : Tendsto (fun p : ℕ × ℕ => cov[comb X (σ p.1), comb X (σ p.2); P]) atTop (𝓝 c)) :
    ∃ D : Ω → ℝ, Measurable D ∧ (∀ᵐ ω ∂P, 0 ≤ D ω) ∧ MemLp D 2 P ∧
      Tendsto (fun n => eLpNorm (tiltDensity X P (σ n) - D) 2 P) atTop (𝓝 0) ∧
      ∀ Ψ : Ω → ℝ, Measurable Ψ → (∃ C, ∀ ω, |Ψ ω| ≤ C) →
        Tendsto (fun n => ∫ ω, Ψ ω * tiltDensity X P (σ n) ω ∂P) atTop
          (𝓝 (∫ ω, Ψ ω * D ω ∂P)) := by
  have := hX.isProbabilityMeasure
  set F : ℕ → Lp ℝ 2 P := fun n => (memLp_tiltDensity hX hmeas hcent (σ n)).toLp _ with hF
  have hinner : ∀ n k, ⟪F n, F k⟫ = Real.exp (cov[comb X (σ n), comb X (σ k); P]) := by
    intro n k
    rw [L2.inner_def, ← integral_tiltDensity_mul hX hmeas hcent]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_tiltDensity hX hmeas hcent (σ n)).coeFn_toLp,
      (memLp_tiltDensity hX hmeas hcent (σ k)).coeFn_toLp] with ω h1 h2
    simp only [hF, h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  have hdist : ∀ n k, dist (F n) (F k) ^ 2 =
      Real.exp (cov[comb X (σ n), comb X (σ n); P]) -
        2 * Real.exp (cov[comb X (σ n), comb X (σ k); P]) +
          Real.exp (cov[comb X (σ k), comb X (σ k); P]) := by
    intro n k
    rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hinner, hinner, hinner]
  have hcauchy : CauchySeq F := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h2 : Tendsto (fun p : ℕ × ℕ => dist (F p.1) (F p.2) ^ 2) atTop (𝓝 0) := by
      simp only [hdist]
      have t1 := (Real.continuous_exp.tendsto c).comp (hc.comp tendsto_diag_fst)
      have t2 := (Real.continuous_exp.tendsto c).comp hc
      have t3 := (Real.continuous_exp.tendsto c).comp (hc.comp tendsto_diag_snd)
      have := (t1.sub (t2.const_mul 2)).add t3
      simp only [Function.comp_apply] at this
      rwa [show Real.exp c - 2 * Real.exp c + Real.exp c = 0 by ring] at this
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun p => ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq dist_nonneg
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, (Lp.stronglyMeasurable L).measurable, ?_, Lp.memLp L, ?_, ?_⟩
  · obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
    have hall : ∀ᵐ ω ∂P, ∀ n, F n ω = tiltDensity X P (σ n) ω :=
      ae_all_iff.2 fun n => (memLp_tiltDensity hX hmeas hcent (σ n)).coeFn_toLp
    filter_upwards [hns, hall] with ω h1 h2
    refine ge_of_tendsto h1 (Eventually.of_forall fun i => ?_)
    rw [h2]
    exact (Real.exp_pos _).le
  · have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F L).1 hL
    refine h.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(memLp_tiltDensity hX hmeas hcent (σ n)).coeFn_toLp] with ω h1
    simp only [Pi.sub_apply, hF, h1]
  · intro Ψ hΨ hb
    obtain ⟨C, hC⟩ := hb
    have hΨL : MemLp Ψ 2 P := MemLp.of_bound hΨ.aestronglyMeasurable C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
    set G := hΨL.toLp Ψ
    have e1 : ∀ n, ∫ ω, Ψ ω * tiltDensity X P (σ n) ω ∂P = ⟪G, F n⟫ := by
      intro n
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΨL.coeFn_toLp,
        (memLp_tiltDensity hX hmeas hcent (σ n)).coeFn_toLp] with ω h1 h2
      simp only [G, hF, h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real]
      ring
    have e2 : ∫ ω, Ψ ω * L ω ∂P = ⟪G, L⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΨL.coeFn_toLp] with ω h1
      simp only [G, h1, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real]
      ring
    simp only [e1, e2]
    exact tendsto_const_nhds.inner hL

/-- The law identity for any density with the limit property of `exists_L2_limit`. -/
theorem density_of_limit (σ : ℕ → I →₀ ℝ) (m : I → ℝ)
    (hm : ∀ j, Tendsto (fun n => covShift X P (σ n) j) atTop (𝓝 (m j)))
    (D : Ω → ℝ) (hDm : Measurable D) (hD0 : ∀ᵐ ω ∂P, 0 ≤ D ω) (hD2 : MemLp D 2 P)
    (hlim : ∀ Ψ : Ω → ℝ, Measurable Ψ → (∃ C, ∀ ω, |Ψ ω| ≤ C) →
        Tendsto (fun n => ∫ ω, Ψ ω * tiltDensity X P (σ n) ω ∂P) atTop
          (𝓝 (∫ ω, Ψ ω * D ω ∂P))) :
    Integrable D P ∧ (P.withDensity fun ω => ENNReal.ofReal (D ω)).map (fun ω j => X j ω) =
        P.map (fun ω j => X j ω + m j) := by
  have := hX.isProbabilityMeasure
  have hDi : Integrable D P := hD2.integrable one_le_two
  set Q := P.withDensity fun ω => ENNReal.ofReal (D ω) with hQ
  have hQint : ∀ g : Ω → ℝ, ∫ ω, g ω ∂Q = ∫ ω, D ω * g ω ∂P := by
    intro g
    rw [hQ, integral_withDensity_eq_integral_toReal_smul hDm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hD0] with ω h
    simp [ENNReal.toReal_ofReal h]
  -- total mass
  have hint1 : ∫ ω, D ω ∂P = 1 := by
    have h := hlim (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
    simp only [one_mul, (tiltDensity_integral hX hmeas hcent _).2] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hQprob : IsProbabilityMeasure Q := by
    constructor
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hDi hD0, hint1, ENNReal.ofReal_one]
  have hp : Measurable fun ω j ↦ X j ω := measurable_pi_iff.mpr hmeas
  have hp' : Measurable fun ω j ↦ X j ω + m j :=
    measurable_pi_iff.mpr fun j ↦ (hmeas j).add_const _
  -- finite-dimensional marginals
  have hmarg : ∀ J : Finset I, Q.map (fun ω => J.restrict (fun j => X j ω)) =
      P.map (fun ω => J.restrict (fun j => X j ω + m j)) := by
    intro J
    have hV : Measurable fun ω ↦ J.restrict (fun j ↦ X j ω) :=
      measurable_pi_iff.mpr fun j ↦ hmeas j
    have hV' : Measurable fun ω ↦ J.restrict (fun j ↦ X j ω + m j) :=
      measurable_pi_iff.mpr fun j ↦ (hmeas j).add_const _
    have : IsProbabilityMeasure (Q.map fun ω => J.restrict (fun j => X j ω)) :=
      (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map fun ω => J.restrict (fun j => X j ω + m j)) :=
      (Measure.isProbabilityMeasure_map_iff hV'.aemeasurable).mpr inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hV.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hV'.aemeasurable f.continuous.aestronglyMeasurable, hQint]
    have hΦ : Measurable fun x : I → ℝ => f (J.restrict x) :=
      f.continuous.measurable.comp (Finset.measurable_restrict J)
    have hΨ : Measurable fun ω => f (J.restrict (fun j => X j ω)) := hΦ.comp hp
    have h1 := hlim (fun ω => f (J.restrict (fun j => X j ω))) hΨ
      ⟨‖f‖, fun ω => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
    have e1 : ∀ n, ∫ ω, f (J.restrict (fun j => X j ω)) * tiltDensity X P (σ n) ω ∂P =
        ∫ ω, f (J.restrict (fun j => X j ω + covShift X P (σ n) j)) ∂P := fun n =>
      integral_mul_tiltDensity hX hmeas hcent (σ n) _ hΦ
    simp only [e1] at h1
    have h2 : Tendsto (fun n => ∫ ω, f (J.restrict (fun j => X j ω + covShift X P (σ n) j)) ∂P)
        atTop (𝓝 (∫ ω, f (J.restrict (fun j => X j ω + m j)) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
        (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _)
        (ae_of_all _ fun ω => ?_)
      · exact (hΦ.comp (measurable_pi_iff.mpr fun j ↦ (hmeas j).add_const _)).aestronglyMeasurable
      · refine (f.continuous.tendsto _).comp ?_
        rw [tendsto_pi_nhds]
        intro j
        exact tendsto_const_nhds.add (hm j)
    rw [tendsto_nhds_unique h2 h1]
    simp_rw [mul_comm (D _)]
  refine ⟨hDi, ?_⟩
  have : IsProbabilityMeasure (Q.map fun ω j ↦ X j ω) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map fun ω j ↦ X j ω + m j) :=
    (Measure.isProbabilityMeasure_map_iff hp'.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite (measurableCylinders fun _ : I ↦ ℝ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_)
    (by simp [measure_univ])
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hs
  rw [Measure.map_apply hp hS.cylinder, Measure.map_apply hp' hS.cylinder]
  have := congrArg (fun μ : Measure (J → ℝ) ↦ μ S) (hmarg J)
  have hV : Measurable fun ω ↦ J.restrict (fun j ↦ X j ω) :=
    measurable_pi_iff.mpr fun j ↦ hmeas j
  have hV' : Measurable fun ω ↦ J.restrict (fun j ↦ X j ω + m j) :=
    measurable_pi_iff.mpr fun j ↦ (hmeas j).add_const _
  beta_reduce at this
  rwa [Measure.map_apply hV hS, Measure.map_apply hV' hS] at this

/-- **Cameron–Martin for a limit of finite shifts (density form).** -/
theorem exists_density (σ : ℕ → I →₀ ℝ) (c : ℝ) (m : I → ℝ)
    (hc : Tendsto (fun p : ℕ × ℕ => cov[comb X (σ p.1), comb X (σ p.2); P]) atTop (𝓝 c))
    (hm : ∀ j, Tendsto (fun n => covShift X P (σ n) j) atTop (𝓝 (m j))) :
    ∃ D : Ω → ℝ, Measurable D ∧ (∀ᵐ ω ∂P, 0 ≤ D ω) ∧ Integrable D P ∧
      (P.withDensity fun ω => ENNReal.ofReal (D ω)).map (fun ω j => X j ω) =
        P.map (fun ω j => X j ω + m j) := by
  obtain ⟨D, hDm, hD0, hD2, -, hlim⟩ := exists_L2_limit hX hmeas hcent σ c hc
  obtain ⟨hDi, hD⟩ := density_of_limit hX hmeas hcent σ m hm D hDm hD0 hD2 hlim
  exact ⟨D, hDm, hD0, hDi, hD⟩

/-- **The Gaussian coordinate of the limit shift.** The coordinates `Xσ n` converge in `L²` to
`Y`, and the law of `X + m` is the law of `X` under the density `exp(Y − c/2)`. -/
theorem exists_coordinate (σ : ℕ → I →₀ ℝ) (c : ℝ) (m : I → ℝ)
    (hc : Tendsto (fun p : ℕ × ℕ => cov[comb X (σ p.1), comb X (σ p.2); P]) atTop (𝓝 c))
    (hm : ∀ j, Tendsto (fun n => covShift X P (σ n) j) atTop (𝓝 (m j))) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ MemLp Y 2 P ∧
      Tendsto (fun n => eLpNorm (comb X (σ n) - Y) 2 P) atTop (𝓝 0) ∧
      (P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - c / 2))).map
          (fun ω j => X j ω) = P.map (fun ω j => X j ω + m j) := by
  have := hX.isProbabilityMeasure
  obtain ⟨D, hDm, hD0, hD2, hDL, hlim⟩ := exists_L2_limit hX hmeas hcent σ c hc
  obtain ⟨-, hD⟩ := density_of_limit hX hmeas hcent σ m hm D hDm hD0 hD2 hlim
  -- the coordinates are Cauchy in `L²`
  set G : ℕ → Lp ℝ 2 P := fun n => (memLp_comb hX (σ n)).toLp _ with hG
  have hcen : ∀ σ' : I →₀ ℝ, P[comb X σ'] = 0 := fun σ' =>
    integral_finsetComb hX hcent σ'.support σ'
  have hinner : ∀ n k, ⟪G n, G k⟫ = cov[comb X (σ n), comb X (σ k); P] := by
    intro n k
    rw [covariance_eq_sub (memLp_comb hX (σ n)) (memLp_comb hX (σ k)), hcen, zero_mul, sub_zero,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_comb hX (σ n)).coeFn_toLp, (memLp_comb hX (σ k)).coeFn_toLp]
      with ω h1 h2
    simp only [hG, h1, h2, Pi.mul_apply, real_inner_eq_re_inner, RCLike.inner_apply,
      conj_trivial, RCLike.re_to_real]
    ring
  have hcauchy : CauchySeq G := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h2 : Tendsto (fun p : ℕ × ℕ => dist (G p.1) (G p.2) ^ 2) atTop (𝓝 0) := by
      have e : ∀ p : ℕ × ℕ, dist (G p.1) (G p.2) ^ 2 =
          cov[comb X (σ p.1), comb X (σ p.1); P] - 2 * cov[comb X (σ p.1), comb X (σ p.2); P] +
            cov[comb X (σ p.2), comb X (σ p.2); P] := fun p => by
        rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, hinner, hinner, hinner]
      simp only [e]
      have := ((hc.comp tendsto_diag_fst).sub (hc.const_mul 2)).add (hc.comp tendsto_diag_snd)
      simp only [Function.comp_apply] at this
      rwa [show c - 2 * c + c = 0 by ring] at this
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun p => ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq dist_nonneg
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hYL : Tendsto (fun n => eLpNorm (comb X (σ n) - ⇑L) 2 P) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' G L).1 hL
    refine h.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(memLp_comb hX (σ n)).coeFn_toLp] with ω h1
    simp only [Pi.sub_apply, hG, h1]
  refine ⟨L, (Lp.stronglyMeasurable L).measurable, Lp.memLp L, hYL, ?_⟩
  -- identify the density
  have hm1 : ∀ n, AEStronglyMeasurable (comb X (σ n)) P := fun n =>
    (memLp_comb hX (σ n)).aestronglyMeasurable
  obtain ⟨ns, hns, hYae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hm1
    (Lp.aestronglyMeasurable L) hYL).exists_seq_tendsto_ae
  have hDL' : Tendsto (fun i => eLpNorm (tiltDensity X P (σ (ns i)) - D) 2 P) atTop (𝓝 0) :=
    hDL.comp hns.tendsto_atTop
  obtain ⟨ms, hms, hDae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun i => (measurable_tiltDensity hX hmeas (σ (ns i))).aestronglyMeasurable)
    hDm.aestronglyMeasurable hDL').exists_seq_tendsto_ae
  have hdiag : Tendsto (fun n => cov[comb X (σ n), comb X (σ n); P]) atTop (𝓝 c) := by
    have h := hc.comp (tendsto_atTop_diagonal (α := ℕ))
    simpa only [Function.comp_def] using h
  have hDeq : ∀ᵐ ω ∂P, D ω = Real.exp (L ω - c / 2) := by
    filter_upwards [hYae, hDae] with ω h1 h2
    have h1' : Tendsto (fun i => comb X (σ (ns (ms i))) ω) atTop (𝓝 (L ω)) :=
      h1.comp hms.tendsto_atTop
    have hk : Tendsto (fun i => cov[comb X (σ (ns (ms i))), comb X (σ (ns (ms i))); P]) atTop
        (𝓝 c) := by
      have h := hdiag.comp (hns.comp hms).tendsto_atTop
      simpa only [Function.comp_def] using h
    have h3 : Tendsto (fun i => Real.exp (comb X (σ (ns (ms i))) ω -
        cov[comb X (σ (ns (ms i))), comb X (σ (ns (ms i))); P] / 2)) atTop
        (𝓝 (Real.exp (L ω - c / 2))) :=
      (Real.continuous_exp.tendsto _).comp (h1'.sub (hk.div_const 2))
    have e : ∀ i, tiltDensity X P (σ (ns (ms i))) ω = Real.exp (comb X (σ (ns (ms i))) ω -
        cov[comb X (σ (ns (ms i))), comb X (σ (ns (ms i))); P] / 2) := fun i => by
      rw [tiltDensity, covNorm_eq_cov hX]
    have h2' : Tendsto (fun i => tiltDensity X P (σ (ns (ms i))) ω) atTop (𝓝 (D ω)) := h2
    simp only [e] at h2'
    exact tendsto_nhds_unique h2' h3
  have hW : (P.withDensity fun ω => ENNReal.ofReal (Real.exp (L ω - c / 2))) =
      P.withDensity fun ω => ENNReal.ofReal (D ω) :=
    withDensity_congr_ae (by filter_upwards [hDeq] with ω h; rw [h])
  rw [hW, hD]

/-- **Cameron–Martin for a limit of finite shifts:** the law of `X + m` is absolutely continuous
with respect to the law of `X`. -/
theorem map_shift_ac (σ : ℕ → I →₀ ℝ) (c : ℝ) (m : I → ℝ)
    (hc : Tendsto (fun p : ℕ × ℕ => cov[comb X (σ p.1), comb X (σ p.2); P]) atTop (𝓝 c))
    (hm : ∀ j, Tendsto (fun n => covShift X P (σ n) j) atTop (𝓝 (m j))) :
    P.map (fun ω j => X j ω + m j) ≪ P.map (fun ω j => X j ω) := by
  obtain ⟨D, -, -, -, hD⟩ := exists_density hX hmeas hcent σ c m hc hm
  rw [← hD]
  exact (withDensity_absolutelyContinuous _ _).map (measurable_pi_iff.mpr hmeas)

omit hX hmeas hcent in
theorem comb_neg (σ : I →₀ ℝ) : comb X (-σ) = -comb X σ := by
  funext ω
  simp [comb, Finsupp.support_neg, Finset.sum_neg_distrib, neg_mul]

omit hX hmeas hcent in
theorem covShift_neg (σ : I →₀ ℝ) (j : I) : covShift X P (-σ) j = -covShift X P σ j := by
  simp [covShift, Finsupp.support_neg, Finset.sum_neg_distrib, neg_mul]

/-- **Cameron–Martin for a limit of finite shifts:** the laws of `X + m` and `X` are mutually
absolutely continuous. -/
theorem map_shift_equiv (σ : ℕ → I →₀ ℝ) (c : ℝ) (m : I → ℝ)
    (hc : Tendsto (fun p : ℕ × ℕ => cov[comb X (σ p.1), comb X (σ p.2); P]) atTop (𝓝 c))
    (hm : ∀ j, Tendsto (fun n => covShift X P (σ n) j) atTop (𝓝 (m j))) :
    P.map (fun ω j => X j ω + m j) ≪ P.map (fun ω j => X j ω) ∧
      P.map (fun ω j => X j ω) ≪ P.map (fun ω j => X j ω + m j) := by
  refine ⟨map_shift_ac hX hmeas hcent σ c m hc hm, ?_⟩
  have hc' : Tendsto (fun p : ℕ × ℕ => cov[comb X (-σ p.1), comb X (-σ p.2); P]) atTop
      (𝓝 c) := by
    simpa only [comb_neg, covariance_neg_left, covariance_neg_right, neg_neg] using hc
  have hm' : ∀ j, Tendsto (fun n => covShift X P (-σ n) j) atTop (𝓝 (-m j)) := fun j => by
    simpa only [covShift_neg] using (hm j).neg
  have h := map_shift_ac hX hmeas hcent (fun n => -σ n) c (fun j => -m j) hc' hm'
  have hp : Measurable fun ω j ↦ X j ω := measurable_pi_iff.mpr hmeas
  have hT : Measurable fun x : I → ℝ => x + m := measurable_id.add_const m
  have hp' : Measurable fun ω j ↦ X j ω + -m j :=
    measurable_pi_iff.mpr fun j ↦ (hmeas j).add_const _
  have h2 := h.map hT
  rw [Measure.map_map hT hp', Measure.map_map hT hp] at h2
  convert h2 using 2 <;> funext ω j <;> simp

end Limit

end IGBlueprint.Lib.GaussCM
