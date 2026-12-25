import IGBlueprint.Lib.PrintedP4CondLaw
import IGBlueprint.Lib.N22_1AmbientIso

/-!
# The conditional law of the field given its restriction near the domain: the moved mean
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace
open InnerProductSpace QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint
open IGBlueprint.Lib.N30_2AmbientCov IGBlueprint.Lib.N30_2EnergyDistribution
open IGBlueprint.Lib.N30_2MultiplierRiesz IGBlueprint.Lib.N22_1

namespace IGBlueprint.PrintedIV.General

lemma ambientRiesz_self {U : Window} (hU : ZBAdmissible U) (φ : Test U) :
    ambientRiesz U φ = zbRiesz U φ := by
  have h := ambientVector_incl (U := U) (A := U) hU le_rfl φ
  have e : GM.testIncl U U φ = φ := DFunLike.ext _ _ fun z => by rw [GM.coe_testIncl le_rfl]
  rw [e] at h
  exact congrArg Subtype.val h

lemma ambientRiesz_cmTest {U : Window} (hU : ZBAdmissible U) (θ : zsSub (U : Set ℂ)) :
    ambientRiesz U (cmTestOn θ) = gradFeat U θ.1 := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  rw [ambientRiesz_self hU]
  exact zbRiesz_cmTestOn hh hU θ

/-- The Riesz vectors of the cut off tests converge to the gradient of `f`. -/
lemma riesz_shift_tendsto {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (h0 : ∀ x : ℝ, f x = 0) {ψ : ℕ → HTest}
    (hψ : ∀ n z, ψ n z = negLap f z * Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)) :
    Tendsto (fun n => ambientRiesz hWin (ψ n)) atTop (𝓝 (gradFeat hWin f)) := by
  refine limit_eq_gradFeat hf hfc h0 (v := fun n => ambientRiesz hWin (ψ n))
    (fun n => ambientRiesz_mem hWin (ψ n)) (cauchy_riesz hf hfc hψ) fun θ hθ => ?_
  set θ' : zsSub (hWin : Set ℂ) := ⟨θ, hθ⟩ with hθ'
  have e : gradFeat hWin θ = ambientRiesz hWin (cmTestOn θ') := (ambientRiesz_cmTest hWin_adm' θ').symm
  rw [e, inner_gradFeat_riesz hf hfc h0]
  obtain ⟨ψ', c, hψ', -, hj⟩ := exists_shift_tests hf hfc h0
  have eψ : ψ' = ψ := funext fun n => DFunLike.ext _ _ fun z => by rw [hψ', hψ]
  refine (hj (cmTestOn θ')).congr fun n => ?_
  rw [eψ, real_inner_comm]
  exact ambient_cov_eq_inner (U := hWin) (A := hWin) hWin_adm' subset_rfl (cmTestOn θ') (ψ n)

lemma eq_of_eval_win {W : Window} {μ ν : Measure (Fld W)}
    (h : μ.map (fun ω (j : Test W) => ω j) = ν.map (fun ω (j : Test W) => ω j)) : μ = ν := by
  have hΦ : Measurable fun (ω : Fld W) (j : Test W) => ω j :=
    measurable_pi_iff.2 fun j => measurable_distOn_apply j
  refine Measure.ext fun s hs => ?_
  have hs' : MeasurableSet[MeasurableSpace.comap (fun (T : Fld W) (j : ℕ × ℕ) => T (distGen W j))
      MeasurableSpace.pi] s := by
    rw [← distOn_measurableSpace_eq_comap]; exact hs
  obtain ⟨B, hB, rfl⟩ := hs'
  have hπ : Measurable fun (x : Test W → ℝ) (j : ℕ × ℕ) => x (distGen W j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have e := congrArg (fun m : Measure (Test W → ℝ) =>
    m ((fun (x : Test W → ℝ) (j : ℕ × ℕ) => x (distGen W j)) ⁻¹' B)) h
  simp only [Measure.map_apply hΦ (hπ hB)] at e
  exact e

lemma integrable_mul_win {W : Window} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points W)) (φ : Test W) :
    Integrable fun z => m z * φ z := by
  have h : IntegrableOn (fun z => m z * φ z) (tsupport φ) :=
    (hm.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact).mul_continuousOn
      φ.continuous.continuousOn φ.hasCompactSupport.isCompact
  exact (integrableOn_iff_integrable_of_support_subset
    fun z hz => subset_tsupport _ (right_ne_zero_of_mul (Function.mem_support.1 hz))).1 h

/-- **The part of `f` seen from `W`** is carried by a harmonic function on `W`. -/
lemma exists_harmonic_part {W : Window} (hW : W ≤ hWin) (hWne : (points W).Nonempty) {f : ℂ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) (h0 : ∀ x : ℝ, f x = 0) :
    ∃ F : ℂ → ℝ, HarmonicOnNhd F (points W) ∧ ∀ j : Test W, ∫ z, F z * j z = (∫ z, f z * j z)
      - ⟪(inclEnergy hW (ambientVector W (asTest hWin j))).1, gradFeat hWin f⟫ := by
  have hWadm : ZBAdmissible W := zbAdmissible_of_subset_H hW
  have hinc : ∀ j : Test W, ⇑(asTest hWin j) = ⇑j := fun j =>
    Lib.N2_3.coe_asTest j (j.tsupport_subset.trans hW)
  obtain ⟨ψ, -, hψ, -, -⟩ := exists_shift_tests hf hfc h0
  have hvm : gradFeat hWin f ∈ gradClosure (hWin : Set ℂ) (zeroSpace (hWin : Set ℂ)) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (riesz_shift_tendsto hf hfc h0 hψ)
      (Eventually.of_forall fun k => ambientRiesz_mem hWin (ψ k))
  obtain ⟨v, hv⟩ : ∃ v : gradClosure (hWin : Set ℂ) (zeroSpace (hWin : Set ℂ)),
      v.1 = gradFeat hWin f := ⟨⟨_, hvm⟩, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : gradClosure (W : Set ℂ) (zeroSpace (W : Set ℂ)),
      ∀ a, ⟪inclEnergy (U := hWin) (A := W) hW a, v⟫ = ⟪a, G⟫ :=
    ⟨ContinuousLinearMap.adjoint (inclEnergy (U := hWin) (A := W) hW).toContinuousLinearMap v,
      fun a => (ContinuousLinearMap.adjoint_inner_right
        (inclEnergy (U := hWin) (A := W) hW).toContinuousLinearMap a v).symm⟩
  obtain ⟨T, hT⟩ : ∃ T : Fld W, T = regular W f
      - restrictField W (energyDist (U := hWin) (hWne.mono hW) hWin_adm'
        (inclEnergy (U := hWin) (A := W) hW G)) := ⟨_, rfl⟩
  have hfl : LocallyIntegrableOn f (points W) := hf.continuous.locallyIntegrable.locallyIntegrableOn _
  have hTj : ∀ j : Test W, T j = (∫ z, f z * j z)
      - ⟪inclEnergy (U := hWin) (A := W) hW (ambientVector W (asTest hWin j)), v⟫ := fun j => by
    have h1 : T j = regular W f j - restrictField W (energyDist (U := hWin) (hWne.mono hW) hWin_adm'
        (inclEnergy (U := hWin) (A := W) hW G)) j := by
      rw [hT]; rfl
    rw [h1, Lib.N25_2.regular_apply hfl, Lib.N2_3R.restrictField_apply hW, energyDist_apply]
    have h2 := inner_inclEnergy_ambient (U := hWin) (A := W) (hWne.mono hW) hWin_adm' hW (asTest hWin j)
      G
    have h3 : ⟪testVector (asTest hWin j), inclEnergy (U := hWin) (A := W) hW G⟫
        = ⟪inclEnergy (U := hWin) (A := W) hW (ambientVector W (asTest hWin j)), v⟫ := by
      rw [hG]
      exact h2
    exact congrArg (fun t => (∫ z, f z * j z) - t) h3
  have hweak : ∀ θ : zsSub (W : Set ℂ), T (cmTestOn θ) = 0 := fun θ => by
    have hθH : θ.1 ∈ zeroSpace (hWin : Set ℂ) := ⟨θ.2.1, θ.2.2.1, θ.2.2.2.trans hW⟩
    obtain ⟨θ', hθ'⟩ : ∃ θ' : zsSub (hWin : Set ℂ), θ' = ⟨θ.1, hθH⟩ := ⟨_, rfl⟩
    have e1 : ambientVector W (asTest hWin (cmTestOn θ)) = gradLin W θ := by
      have e0 : asTest hWin (cmTestOn θ) = GM.testIncl W hWin (cmTestOn θ) :=
        DFunLike.ext _ _ fun z => by rw [hinc, GM.coe_testIncl hW]
      rw [e0, ambientVector_incl hWin_adm' hW]
      refine Subtype.ext ?_
      show zbRiesz W (cmTestOn θ) = gradFeat W θ.1
      rw [← ambientRiesz_self hWadm]
      exact ambientRiesz_cmTest hWadm θ
    have e2 : inclEnergy (U := hWin) (A := W) hW (gradLin W θ) = gradLin hWin θ' := by
      rw [hθ']; exact inclEnergy_gradLin hW θ
    have e3 : (gradLin hWin θ').1 = ambientRiesz hWin (cmTestOn θ') :=
      (ambientRiesz_cmTest hWin_adm' θ').symm
    have e4 : ⇑(cmTestOn θ') = ⇑(cmTestOn θ) := by rw [hθ']; rfl
    have e5 : ⟪gradLin hWin θ', v⟫ = ∫ z, f z * cmTestOn θ z := by
      rw [Submodule.coe_inner, e3, hv, real_inner_comm, inner_gradFeat_riesz hf hfc h0, e4]
    rw [hTj, e1, e2, e5, sub_self]
  obtain ⟨F, hF, hFT⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T hweak
  refine ⟨F, hF, fun j => ?_⟩
  rw [← hFT j, hTj, Submodule.coe_inner, hv]

set_option maxHeartbeats 1000000 in
/-- **The moved mean.** Tilting the field on `W` by the normalized exponential of `ℓ` adds to its mean
`f - F`, where `F` is harmonic on `W` and carries the part of `f` seen from `W`. -/
lemma tilt_mean {W : Window} (hW : W ≤ hWin) (hWne : (points W).Nonempty) {M m f : ℂ → ℝ}
    (hM : LocallyIntegrableOn M (points W))
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) (h0 : ∀ x : ℝ, f x = 0)
    {ψ : ℕ → HTest}
    (hψ : ∀ n z, ψ n z = negLap f z * Real.smoothTransition (((n : ℝ) + 1) * z.im - 1))
    {χ : ℕ → Test W} (hχ : ∀ n z, χ n z = ψ n z)
    {n : ℕ → ℕ} (hn : StrictMono n) {ℓ : Fld W → ℝ}
    (hae : ∀ᵐ w ∂gffLaw W M, Tendsto (fun k => w (χ (n k)) - ∫ z, m z * ψ (n k) z) atTop (𝓝 (ℓ w)))
    (c : ℝ) :
    ∃ F : ℂ → ℝ, HarmonicOnNhd F (points W) ∧
      (∀ j : Test W, ∫ z, F z * j z = (∫ z, f z * j z)
        - ⟪(inclEnergy hW (ambientVector W (asTest hWin j))).1, gradFeat hWin f⟫) ∧
      ∫⁻ w, ENNReal.ofReal (Real.exp (ℓ w - c / 2)) ∂gffLaw W M ≠ 0 ∧
      ∫⁻ w, ENNReal.ofReal (Real.exp (ℓ w - c / 2)) ∂gffLaw W M ≠ ⊤ ∧
      (∫⁻ w, ENNReal.ofReal (Real.exp (ℓ w - c / 2)) ∂gffLaw W M)⁻¹ •
          (gffLaw W M).withDensity (fun w => ENNReal.ofReal (Real.exp (ℓ w - c / 2)))
        = gffLaw W (fun z => M z + (f z - F z)) := by
  have hWadm : ZBAdmissible W := zbAdmissible_of_subset_H hW
  have hinc : ∀ j : Test W, ⇑(asTest hWin j) = ⇑j := fun j => Lib.N2_3.coe_asTest j (j.tsupport_subset.trans hW)
  set ν := gffLaw W M with hν
  have hG := Lib.N25_2.gff_gffLaw hWadm (m := M) hM
  have hP : IsProbabilityMeasure ν := hG.1
  obtain ⟨X, hXdef⟩ : ∃ X : Test W → Fld W → ℝ, X = fun φ ω => ω φ - ∫ z, M z * φ z := ⟨_, rfl⟩
  have hX : IsZBGFFProcess W X ν := by rw [hXdef]; exact hG.2.2
  -- the energy vector of `f` and its part seen from `W`
  have hconv := riesz_shift_tendsto hf hfc h0 hψ
  have hvm : gradFeat hWin f ∈ gradClosure (hWin : Set ℂ) (zeroSpace (hWin : Set ℂ)) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hconv
      (Eventually.of_forall fun k => ambientRiesz_mem hWin (ψ k))
  obtain ⟨v, hv⟩ : ∃ v : gradClosure (hWin : Set ℂ) (zeroSpace (hWin : Set ℂ)),
      v.1 = gradFeat hWin f := ⟨⟨_, hvm⟩, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (inclEnergy (U := hWin) (A := W) hW).toContinuousLinearMap := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = ContinuousLinearMap.adjoint J v := ⟨_, rfl⟩
  have hJR : ∀ φ : HTest, ambientVector W φ = ContinuousLinearMap.adjoint J (testVector φ) := fun φ => by
    refine ext_inner_left ℝ fun a => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
      real_inner_comm (testVector φ) (J a), hJ]
    exact (inner_inclEnergy_ambient (U := hWin) (A := W) (hWne.mono hW) hWin_adm' hW φ a).symm
  have hTV : Tendsto (fun k => testVector (ψ k)) atTop (𝓝 v) := by
    refine tendsto_subtype_rng.2 ?_
    rw [hv]
    refine hconv.congr fun k => ?_
    exact ambientRiesz_self hWin_adm' (ψ k)
  have hWG : Tendsto (fun k => ambientVector W (ψ k)) atTop (𝓝 G) := by
    simp only [hJR, hGd]
    exact ((ContinuousLinearMap.adjoint J).continuous.tendsto v).comp hTV
  -- covariances in `W`
  have hcov : ∀ (a b : Test W), cov[X a, X b; ν]
      = ⟪ambientVector W (asTest hWin a), ambientVector W (asTest hWin b)⟫ := fun a b => by
    rw [hX.covariance_eq a b]
    have h1 := ambient_cov_eq_inner (U := hWin) (A := W) hWin_adm' hW (asTest hWin a) (asTest hWin b)
    rw [hinc, hinc] at h1
    exact h1
  have hχψ : ∀ k, asTest hWin (χ k) = ψ k := fun k =>
    DFunLike.ext _ _ fun z => by rw [hinc, hχ]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Test W →₀ ℝ, σ = fun k => Finsupp.single (χ k) 1 := ⟨_, rfl⟩
  have hcomb : ∀ k, QuantumZipper.CameronMartin.comb X (σ k) = X (χ k) := fun k => by
    funext ω
    simp [QuantumZipper.CameronMartin.comb, hσ]
  obtain ⟨c', hc'd'⟩ : ∃ c' : ℝ, c' = ⟪G, G⟫ := ⟨_, rfl⟩
  have hc' : Tendsto (fun p : ℕ × ℕ => cov[QuantumZipper.CameronMartin.comb X (σ p.1),
      QuantumZipper.CameronMartin.comb X (σ p.2); ν]) atTop (𝓝 c') := by
    simp only [hcomb, hcov, hχψ]
    rw [← prod_atTop_atTop_eq, hc'd']
    exact (hWG.comp tendsto_fst).inner (hWG.comp tendsto_snd)
  obtain ⟨m', hm'd⟩ : ∃ m' : Test W → ℝ, m' = fun j : Test W => ⟪ambientVector W (asTest hWin j), G⟫ :=
    ⟨_, rfl⟩
  have hm' : ∀ j : Test W, Tendsto (fun k => QuantumZipper.CameronMartin.covShift X ν (σ k) j) atTop
      (𝓝 (m' j)) := by
    intro j
    have e : ∀ k, QuantumZipper.CameronMartin.covShift X ν (σ k) j
        = ⟪ambientVector W (asTest hWin j), ambientVector W (ψ k)⟫ := fun k => by
      have h1 : QuantumZipper.CameronMartin.covShift X ν (σ k) j = cov[X j, X (χ k); ν] := by
        simp [QuantumZipper.CameronMartin.covShift, QuantumZipper.CameronMartin.covK, hσ]
      rw [h1, hcov, hχψ]
    simp only [e, hm'd]
    exact tendsto_const_nhds.inner hWG
  obtain ⟨Y, hYm, -, hYlim, hlaw⟩ := Lib.GaussCM.exists_coordinate hX.gaussian hX.measurable
    hX.centered σ c' m' hc' hm'
  simp only [hcomb] at hYlim
  -- `ℓ` is `Y` up to a constant
  have hXa : ∀ k, AEStronglyMeasurable (X (χ (n k))) ν := fun k =>
    (hX.measurable _).aestronglyMeasurable
  have hmeas : TendstoInMeasure ν (fun k => X (χ (n k))) atTop Y :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hXa hYm.aestronglyMeasurable
      (hYlim.comp hn.tendsto_atTop)
  obtain ⟨k', hk', haeY⟩ := hmeas.exists_seq_tendsto_ae
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ,
      a = fun k => (∫ z, M z * χ (n k) z) - ∫ z, m z * ψ (n k) z := ⟨_, rfl⟩
  have hak : ∀ᵐ w ∂ν, Tendsto (fun i => a (k' i)) atTop (𝓝 (ℓ w - Y w)) := by
    filter_upwards [hae, haeY] with w h1 h2
    refine ((h1.comp hk'.tendsto_atTop).sub h2).congr fun i => ?_
    simp only [Function.comp_apply, hXdef, ha]
    ring
  have : (ae ν).NeBot := inferInstance
  obtain ⟨w₀, hw₀⟩ := hak.exists
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = ℓ w₀ - Y w₀ := ⟨_, rfl⟩
  have hℓY : ∀ᵐ w ∂ν, ℓ w = Y w + a₀ := by
    filter_upwards [hak] with w hw
    have := tendsto_nhds_unique hw hw₀
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q = ENNReal.ofReal (Real.exp (a₀ - c / 2 + c' / 2)) := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := by rw [hq]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hqt : q ≠ ⊤ := by rw [hq]; exact ENNReal.ofReal_ne_top
  obtain ⟨E, hE⟩ : ∃ E : Fld W → ℝ≥0∞,
      E = fun w => ENNReal.ofReal (Real.exp (Y w - c' / 2)) := ⟨_, rfl⟩
  have hEm : Measurable E := by
    rw [hE]; exact (Real.measurable_exp.comp (hYm.sub_const _)).ennreal_ofReal
  have hDE : (fun w => ENNReal.ofReal (Real.exp (ℓ w - c / 2))) =ᵐ[ν] q • E := by
    filter_upwards [hℓY] with w hw
    rw [Pi.smul_apply, smul_eq_mul, hq, hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hw]
    congr 2
    ring
  obtain ⟨Q, hQ⟩ : ∃ Q : Measure (Fld W), Q = ν.withDensity E := ⟨_, rfl⟩
  have hXm : Measurable fun ω (j : Test W) => X j ω := measurable_pi_iff.2 hX.measurable
  have hXm' : Measurable fun ω (j : Test W) => X j ω + m' j :=
    measurable_pi_iff.2 fun j => (hX.measurable j).add_const _
  have hlaw' : Q.map (fun ω (j : Test W) => X j ω) = ν.map (fun ω (j : Test W) => X j ω + m' j) := by
    rw [hQ, hE]; exact hlaw
  have hQ1 : Q univ = 1 := by
    have h1 := congrArg (fun μ : Measure (Test W → ℝ) => μ univ) hlaw'
    simp only [Measure.map_apply hXm MeasurableSet.univ, Measure.map_apply hXm' MeasurableSet.univ,
      preimage_univ, measure_univ] at h1
    exact h1
  have hEint : ∫⁻ w, E w ∂ν = 1 := by
    rw [← hQ1, hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hDint : ∫⁻ w, ENNReal.ofReal (Real.exp (ℓ w - c / 2)) ∂ν = q := by
    rw [lintegral_congr_ae hDE]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [lintegral_const_mul _ hEm, hEint, mul_one]
  have hDQ : ν.withDensity (fun w => ENNReal.ofReal (Real.exp (ℓ w - c / 2))) = q • Q := by
    rw [withDensity_congr_ae hDE, withDensity_smul _ hEm, hQ]
  -- the harmonic part
  have hfl : LocallyIntegrableOn f (points W) := hf.continuous.locallyIntegrable.locallyIntegrableOn _
  have hinner : ∀ j : Test W, m' j = ⟪(J (ambientVector W (asTest hWin j))).1, gradFeat hWin f⟫ :=
    fun j => by
      rw [hm'd, ← hv, ← Submodule.coe_inner, hGd]
      exact ContinuousLinearMap.adjoint_inner_right J _ v
  obtain ⟨F, hF, hFj0⟩ := exists_harmonic_part hW hWne hf hfc h0
  have hFj : ∀ j : Test W, ∫ z, F z * j z = (∫ z, f z * j z) - m' j := fun j => by
    rw [hFj0 j, hinner j, hJ]
    rfl
  have hFl : LocallyIntegrableOn F (points W) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hF z hz).1.continuousAt.continuousWithinAt)
      W.isOpen.measurableSet
  have hQlaw : Q = gffLaw W (fun z => M z + (f z - F z)) := by
    have hfF : LocallyIntegrableOn (fun z => f z - F z) (points W) := hfl.sub hFl
    set b : Test W → ℝ := fun j => ∫ z, M z * j z with hb
    have hTb : Measurable fun x : Test W → ℝ => x + b := measurable_id.add_const b
    have hΦ : Measurable fun (ω : Fld W) (j : Test W) => ω j :=
      measurable_pi_iff.2 fun j => measurable_distOn_apply j
    have e0 : Q.map (fun ω (j : Test W) => ω j)
        = (Q.map fun ω (j : Test W) => X j ω).map (fun x => x + b) := by
      rw [Measure.map_map hTb hXm]
      congr 1
      funext ω j
      simp [hXdef, hb]
    have hshift : ν.map (fun ω => ω + regular W (fun z => f z - F z))
        = gffLaw W (fun z => M z + (f z - F z)) := by
      refine Lib.N22_1Weight.gff_map_adm (m := fun z => M z + (f z - F z)) hWadm (hM.add hfF)
        ⟨hP, Lib.N25_2.measurable_add_fld _, ?_⟩
      have e : (fun (φ : Test W) (ω : Fld W) => (ω + regular W (fun z => f z - F z)) φ
            - ∫ z, (M z + (f z - F z)) * φ z) = fun φ ω => ω φ - ∫ z, M z * φ z := by
        funext φ ω
        have h1 : (ω + regular W (fun z => f z - F z)) φ
            = ω φ + regular W (fun z => f z - F z) φ := rfl
        have h2 : ∫ z, (M z + (f z - F z)) * φ z
            = (∫ z, M z * φ z) + ∫ z, (f z - F z) * φ z := by
          simp only [add_mul _ (f _ - F _)]
          exact integral_add (integrable_mul_win hM φ) (integrable_mul_win hfF φ)
        rw [h1, h2, Lib.N25_2.regular_apply (W := W) hfF]
        ring
      rw [e]
      exact hG.2.2
    have e1 : (gffLaw W fun z => M z + (f z - F z)).map (fun ω (j : Test W) => ω j)
        = (ν.map fun ω (j : Test W) => X j ω + m' j).map (fun x => x + b) := by
      rw [← hshift, Measure.map_map hΦ (Lib.N25_2.measurable_add_fld _), Measure.map_map hTb hXm']
      congr 1
      funext ω j
      have h1 : (ω + regular W (fun z => f z - F z)) j
          = ω j + regular W (fun z => f z - F z) j := rfl
      have h2 : ∫ z, (f z - F z) * j z = m' j := by
        simp only [sub_mul]
        rw [integral_sub (integrable_mul_win hfl j) (integrable_mul_win hFl j), hFj]
        ring
      simp only [Function.comp_apply, Pi.add_apply, hXdef, hb, h1,
        Lib.N25_2.regular_apply (W := W) hfF, h2]
      ring
    refine eq_of_eval_win ?_
    rw [e0, e1, hlaw']
  refine ⟨F, hF, fun j => ?_, ?_, ?_, ?_⟩
  · exact hFj0 j
  · rw [hDint]; exact hq0
  · rw [hDint]; exact hqt
  · rw [hDint, hDQ, smul_smul, ENNReal.inv_mul_cancel hq0 hqt, one_smul, hQlaw]

end IGBlueprint.PrintedIV.General
