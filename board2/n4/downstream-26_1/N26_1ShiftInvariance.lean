import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N25_2GffLaw
import LQGMetric.Papers.MQ.ZBCM

/-!
# Node 26.1, Stage 3: Cameron–Martin Plateau Shift and `J' = J`

Proves:
* `addIndex_extMean`, `addIndex_hasBanks_and_mean`, `addIndex_grounded`:
  applying `PlaneRay.addIndex j` shifts `e.mean p s` by `+ j * p.r` and shifts any grounded
  conditional mean `M` by `+ (j * p.r) • plateU U (e.trace s) g`.
* `plateY`, `plateDensity`: the Cameron–Martin plateau pairing and density
  `L t h = exp (t * (h - regular U m) (asTest U (negLap g)) - t^2 * energy U g / 2)`.
* `cond_zb_tilt_char`: for any `IsZBGFFExtOn A U id ν` shifted by `M`, tilting by `L t`
  has total mass `exp (t * plateB m g M - t^2 * plateQ U K g / 2)` and conditional
  characteristic functional shifted by `+ t • plateProj U K g`.
* `gff_tilt_shift_marginal`: tilting `gffLaw U m` by `L t` and subtracting `regular U (t • g)`
  preserves `gffLaw U m`.
* `exitPrescription_shift_tilt` & `shift_tilt_eq`:
  `J' := (J.withDensity (ofReal ∘ L p.r ∘ snd)).map (shiftEquiv p U g)` satisfies
  `ExitPrescription p m V J'`, hence `J' = J` by `ExitUniquePremise`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N25_2 N30_2AmbientCov
  QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin LQGMetric LQGMetric.MarkovZB
  LQGMetric.MarkovHarm InteractingSLE.GFF

/-! ### Effect of `PlaneRay.addIndex j` on `mean`, `hasBanks`, and `grounded` -/

theorem cis_add_int_fullTurn (x : ℝ) (j : ℤ) : cis (x + (j : ℝ) * fullTurn) = cis x := by
  rw [N21_2.cis_add]
  have h1 : cis ((j : ℝ) * fullTurn) = 1 := by
    unfold cis fullTurn
    rw [show ((j : ℝ) * (2 * π) : ℂ) * I = (j : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

theorem addIndex_extMean (e : PlaneRay) (p : Seed) (hp : p.good) (j : ℤ) (s : ℝ) (z : ℂ) :
    (e.addIndex j).extMean p s z = e.extMean p s z + (j : ℝ) * p.r := by
  have hj : (e.addIndex j).jCoord s = e.jCoord s := rfl
  have hchart : (e.addIndex j).chartTerm p s z = e.chartTerm p s z := rfl
  unfold PlaneRay.extMean
  rw [hj, hchart]
  suffices hharm : ((e.addIndex j).lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) =
      (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + (j : ℝ) * p.r by
    linarith
  unfold PlaneRay.lifted CircleWord.harmonic CircleWord.reciprocal PlaneRay.V PlaneRay.addIndex
  simp only [List.length_cons, List.length_nil, zero_add, Fin.sum_univ_one, Fin.val_zero,
    CircleWord.ρ, CircleWord.v, List.get_eq_getElem, List.getElem_cons_zero]
  have hcw : cis (-(-(e.U s + (j : ℝ) * fullTurn))) = cis (-(-e.U s)) := by
    simp only [neg_neg, cis_add_int_fullTurn]
  have hcv : cis (-(-(e.U s + (j : ℝ) * fullTurn + e.X s))) = cis (-(-(e.U s + e.X s))) := by
    simp only [neg_neg]
    rw [show e.U s + (j : ℝ) * fullTurn + e.X s = (e.U s + e.X s) + (j : ℝ) * fullTurn by ring,
      cis_add_int_fullTurn]
  rw [hcw, hcv]
  have hsq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  unfold Seed.r lam fullTurn
  field_simp [hsq]
  ring

theorem addIndex_hasBanks_and_mean {e : PlaneRay} {p : Seed} (hp : p.good) (j : ℤ) {s : ℝ}
    (hK : IsClosed (e.trace s)) (hb : e.hasBanks p s) :
    (e.addIndex j).hasBanks p s ∧
      ∀ z ∈ e.outside s, (e.addIndex j).mean p s z = e.mean p s z + (j : ℝ) * p.r := by
  have hext : (e.addIndex j).exterior s = e.exterior s := rfl
  have hout : (e.addIndex j).outside s = e.outside s := rfl
  have hloss : ∀ z, (e.addIndex j).loss z = e.loss z := fun _ => rfl
  have hlim : ∀ z ∈ e.outside s \ e.exterior s,
      Tendsto (fun t => (e.addIndex j).extMean p t z) (𝓝[<] ((e.addIndex j).loss z))
        (𝓝 (e.mean p s z + (j : ℝ) * p.r)) := by
    intro z hz
    rw [hloss z]
    have hfun : (fun t => (e.addIndex j).extMean p t z) =
        fun t => e.extMean p t z + (j : ℝ) * p.r := funext fun t => addIndex_extMean e p hp j t z
    rw [hfun]
    exact (hb.2 z hz).add tendsto_const_nhds
  have hmean : ∀ z ∈ e.outside s, (e.addIndex j).mean p s z = e.mean p s z + (j : ℝ) * p.r := by
    intro z hz
    unfold PlaneRay.mean
    rw [hext]
    by_cases hze : z ∈ e.exterior s
    · rw [if_pos hze, if_pos hze]
      exact addIndex_extMean e p hp j s z
    · rw [if_neg hze, if_neg hze]
      exact (hlim z ⟨hz, hze⟩).limUnder_eq
  refine ⟨⟨?_, ?_⟩, hmean⟩
  · rw [hout]
    intro z hz
    have hopen : IsOpen (e.outside s) := hK.isOpen_compl
    have hev : (e.addIndex j).mean p s =ᶠ[𝓝 z] fun w => e.mean p s w + (j : ℝ) * p.r :=
      (hopen.mem_nhds hz).mono fun w hw => hmean w hw
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).2
      ((hb.1 z hz).add (InnerProductSpace.harmonicAt_const ((j : ℝ) * p.r)))
  · rw [hout, hext]
    intro z hz
    rw [hmean z hz.1]
    exact hlim z hz

theorem ambientCov_smul_left {U A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U)
    (c : ℝ) (φ ψ : Test U) :
    greenCov (points A) (c • φ : Test U) ψ = c * greenCov (points A) φ ψ := by
  have he : ambientRiesz A (c • φ) = c • ambientRiesz A φ := by
    by_cases hp : ∃ g ∈ zeroSpace (points A), 0 < dirichletEnergyOn (points A) g
    · refine LQGMetric.eq_of_mem_gradClosure (ambientRiesz_mem A _)
        (Submodule.smul_mem _ _ (ambientRiesz_mem A φ)) (fun f hf => ?_)
      rw [inner_ambientRiesz_gradFeat hU hAU hp (c • φ) hf, real_inner_smul_left,
        inner_ambientRiesz_gradFeat hU hAU hp φ hf, ← integral_const_mul]
      congr 1; funext z
      change f z * (c * φ z) = c * (f z * φ z)
      ring
    · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace (A : Set ℂ)) hp (ambientRiesz_mem A _),
        eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace (A : Set ℂ)) hp (ambientRiesz_mem A _),
        smul_zero]
  change zeroGFFTestCov A ((c • φ : Test U) : ℂ → ℝ) ψ = c * zeroGFFTestCov A φ ψ
  rw [ambient_cov_eq_inner hU hAU, ambient_cov_eq_inner hU hAU, he, real_inner_smul_left]

/-- Shifting a ray by `addIndex j` shifts any grounded conditional mean `M` by
`+ (j * p.r) • plateU U (e.trace s) g`. -/
theorem addIndex_grounded {e : PlaneRay} {p : Seed} (hp : p.good) (j : ℤ)
    {U : Window} (hG : Greenian U) {m g : ℂ → ℝ} (hm : Harmonic (points U) m)
    {s : ℝ} (hK : IsClosed (e.trace s)) (hKU : e.trace s ⊆ points U)
    (hg : plateau (e.trace s) U g 1) {M : Fld U} (hM : e.grounded p m s M) :
    (e.addIndex j).grounded p m s (M + ((j : ℝ) * p.r) • plateU U (e.trace s) g) := by
  obtain ⟨hbanks, hmean⟩ := addIndex_hasBanks_and_mean hp j hK hM.1
  have htr : (e.addIndex j).trace s = e.trace s := rfl
  have hout : (e.addIndex j).outside s = e.outside s := rfl
  refine ⟨hbanks, fun ψ hψ φ hφ => ?_⟩
  rw [htr] at hψ hφ ⊢
  let A : Window := ⟨points U \ e.trace s, U.isOpen.sdiff hK⟩
  have hAU : A ≤ U := sdiff_subset
  -- Replace `g` by `ψ` in `plateU` using plateau independence (`plateProj_sub_of_zsSub`).
  rw [plateProj_sub_of_zsSub hG hK hg hψ]
  have hlocψ : LocallyIntegrableOn ψ (points U) :=
    hψ.1.continuous.locallyIntegrable.locallyIntegrableOn _
  change M φ + ((j : ℝ) * p.r) * (regular U ψ φ - plateProj U (e.trace s) ψ φ) = _
  rw [regular_apply hlocψ, plateProj_apply hG hK hψ φ, hM.2 ψ hψ φ hφ]
  -- Compare `against` terms.
  have hagainst : against (m + ψ * ((e.addIndex j).mean p s - m)) φ =
      against (m + ψ * (e.mean p s - m)) φ + ((j : ℝ) * p.r) * ∫ z, ψ z * φ z := by
    unfold against
    have hint1 : Integrable (fun z => (m z + ψ z * (e.mean p s z - m z)) * φ z) := by
      have hcont : ContinuousOn (fun z => m z + ψ z * (e.mean p s z - m z)) (points U \ e.trace s) :=
        (continuousOn_of_harmonic hm |>.mono sdiff_subset).add
          (hψ.1.continuous.continuousOn.mul
            ((continuousOn_of_harmonic hM.1.1 |>.mono fun _ hz => hz.2).sub
              (continuousOn_of_harmonic hm |>.mono sdiff_subset)))
      exact ((hcont.mul φ.continuous.continuousOn).integrableOn_compact
        φ.hasCompactSupport.isCompact |> fun hi =>
        by
          have hvan : ∀ z ∉ tsupport (φ : ℂ → ℝ), (m z + ψ z * (e.mean p s z - m z)) * φ z = 0 :=
            fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
          exact (integrableOn_iff_integrable_of_support_subset (fun z hz => by
            by_contra hnot; exact hz (hvan z hnot))).1
            ((hcont.mono hφ).mul φ.continuous.continuousOn |>.integrableOn_compact φ.hasCompactSupport.isCompact))
    have hint2 : Integrable (fun z => ((j : ℝ) * p.r) * (ψ z * φ z)) :=
      ((hψ.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left).const_mul _
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · have houtz : z ∈ e.outside s := (hφ hz).2
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hmean z houtz]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hz]
      ring
  -- Compare `sourceTerm` terms as genuine `Test U` functions.
  obtain ⟨S₀, hS₀, _⟩ := sourceTerm_test p s hm hM.1 hK hKU hψ
  obtain ⟨S₁, hS₁, _⟩ := sourceTerm_test p s hm hbanks hK hKU hψ
  let Nψ : Test U := cmTestOn (plateauZS hψ)
  have hNψ : (Nψ : ℂ → ℝ) = negLap ψ := cmTestOn_eq_negLap (plateauZS hψ)
  have hSdiff : S₁ = S₀ - ((j : ℝ) * p.r) • Nψ := by
    ext z
    change S₁ z = S₀ z - ((j : ℝ) * p.r) * Nψ z
    rw [congrFun hS₁ z, congrFun hS₀ z, congrFun hNψ z]
    unfold PlaneRay.sourceTerm
    rw [hout]
    by_cases hz : z ∈ e.outside s
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have hopen : IsOpen (e.outside s) := hK.isOpen_compl
      have hev : ψ * ((e.addIndex j).mean p s - m) =ᶠ[𝓝 z]
          fun w => (ψ * (e.mean p s - m)) w + ((j : ℝ) * p.r) * ψ w :=
        (hopen.mem_nhds hz).mono fun w hw => by
          simp only [Pi.mul_apply, Pi.sub_apply, hmean w hw]; ring
      have h1 : ContDiffAt ℝ 2 (ψ * (e.mean p s - m)) z := by
        by_cases hzU : z ∈ points U
        · exact (hψ.1.contDiffAt.mul
            ((_root_.HarmonicAt.analyticAt (hM.1.1 z hz)).contDiffAt.sub
              (_root_.HarmonicAt.analyticAt (hm z hzU)).contDiffAt)).of_le (by simp)
        · have hfar : ψ =ᶠ[𝓝 z] fun _ => 0 :=
            (isClosed_tsupport ψ).isOpen_compl.mem_nhds (fun h => hzU (hψ.2.2.1 h)) |>.mono
              fun w hw => image_eq_zero_of_notMem_tsupport hw
          exact contDiffAt_const.congr_of_eventuallyEq (hfar.mono fun w hw => by simp [hw])
      have h2 : ContDiffAt ℝ 2 (fun w => ((j : ℝ) * p.r) * ψ w) z :=
        (contDiffAt_const.mul hψ.1.contDiffAt).of_le (by simp)
      have hneg_eq : negLap (ψ * ((e.addIndex j).mean p s - m)) z =
          negLap (fun w => (ψ * (e.mean p s - m)) w + ((j : ℝ) * p.r) * ψ w) z := by
        have hD : ∀ v : ℂ, d2 (ψ * ((e.addIndex j).mean p s - m)) v z =
            d2 (fun w => (ψ * (e.mean p s - m)) w + ((j : ℝ) * p.r) * ψ w) v z := fun v => by
          unfold d2
          have hD' : (fun w => fderiv ℝ (ψ * ((e.addIndex j).mean p s - m)) w v) =ᶠ[𝓝 z]
              (fun w => fderiv ℝ (fun u => (ψ * (e.mean p s - m)) u + ((j : ℝ) * p.r) * ψ u) w v) :=
            (hev.fderiv (𝕜 := ℝ)).mono fun w hw => congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hw
          exact hD'.fderiv_eq
        unfold negLap
        rw [hD 1, hD Complex.I]
      rw [hneg_eq, N22_1.negLap_eq_at (h1.add h2), N22_1.negLap_eq_at h1,
        N22_1.negLap_eq_at (hψ.1.contDiffAt.of_le (by simp))]
      change -(-(2 * π)⁻¹ * Laplacian.laplacian ((ψ * (e.mean p s - m)) + ((j : ℝ) * p.r) • ψ) z) = _
      rw [h1.laplacian_add h2, InnerProductSpace.laplacian_smul ((j : ℝ) * p.r) (hψ.1.contDiffAt.of_le (by simp)),
        smul_eq_mul]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
      obtain ⟨V₀, hV₀, hKV₀, hzero⟩ := negLap_plateau_zero_near hψ
      have hzt : z ∈ e.trace s := not_not.mp hz
      rw [hzero z (hKV₀ hzt), mul_zero, sub_zero]
  have hcov : greenCov (points U \ e.trace s) ((e.addIndex j).sourceTerm p s m ψ) φ =
      greenCov (points U \ e.trace s) (e.sourceTerm p s m ψ) φ -
        ((j : ℝ) * p.r) * greenCov (points U \ e.trace s) (negLap ψ) φ := by
    change greenCov (points A) ((e.addIndex j).sourceTerm p s m ψ) φ =
      greenCov (points A) (e.sourceTerm p s m ψ) φ -
        ((j : ℝ) * p.r) * greenCov (points A) (negLap ψ) φ
    rw [← hS₁, ← hS₀, ← hNψ, hSdiff, ambientCov_sub hG.2 hAU S₀ (((j : ℝ) * p.r) • Nψ) φ,
      ambientCov_smul_left hG.2 hAU]
  rw [hagainst, hcov]
  ring

/-! ### Plateau Cameron–Martin density and conditional Gaussian tilt -/

/-- The plateau pairing `(h - regular U m) (-Δg / 2π)`. -/
def plateY {U : Window} (m g : ℂ → ℝ) (h : Fld U) : ℝ :=
  (h - regular U m) (asTest U (negLap g))

/-- The Cameron–Martin tilt density `exp (t * plateY m g h - t^2 * energy U g / 2)`. -/
def plateDensity {U : Window} (m g : ℂ → ℝ) (t : ℝ) (h : Fld U) : ℝ :=
  Real.exp (t * plateY m g h - t ^ 2 * energy (points U) g / 2)

theorem measurable_plateY {U : Window} (m g : ℂ → ℝ) :
    Measurable (plateY (U := U) m g) := by
  unfold plateY
  exact (measurable_distOn_apply (asTest U (negLap g))).comp (measurable_sub_fld (regular U m))

theorem measurable_plateDensity {U : Window} (m g : ℂ → ℝ) (t : ℝ) :
    Measurable (plateDensity (U := U) m g t) :=
  Real.continuous_exp.measurable.comp
    (((measurable_plateY m g).const_mul t).sub measurable_const)

theorem plateDensity_pos {U : Window} (m g : ℂ → ℝ) (t : ℝ) (h : Fld U) :
    0 < plateDensity m g t h := Real.exp_pos _

/-- **Conditional zero-boundary Gaussian tilt formula.**
For `ν` an `IsZBGFFExtOn A U id ν` (with `points A = points U \ K`) shifted by `M`,
tilting `ν.map (· + M)` by `plateDensity m g t` produces exact total mass
`exp (t * plateB m g M - t^2 * plateQ U K g / 2)` times `ν.map (· + (M + t • plateProj U K g))`. -/
theorem cond_zb_tilt_measure {U A : Window} (hG : Greenian U) (hAU : A ≤ U)
    {K : Set ℂ} (hK : IsClosed K) (hAK : points A = points U \ K)
    {m g : ℂ → ℝ} (hg : plateau K U g 1) (t : ℝ)
    {ν : Measure (Fld U)} [IsProbabilityMeasure ν] (hZ : IsZBGFFExtOn A U id ν) (M : Fld U) :
    (ν.map (fun h => h + M)).withDensity (fun h => ENNReal.ofReal (plateDensity m g t h)) =
      ENNReal.ofReal (Real.exp (t * plateB m g M - t ^ 2 * plateQ U K g / 2)) •
        ν.map (fun h => h + (M + t • plateProj U K g)) := by
  let ψ : Test U := asTest U (negLap g)
  have hψ_eq : (ψ : ℂ → ℝ) = negLap g := by
    rw [show ψ = asTest U (negLap g) from rfl, asTest_negLap_eq_cmTestOn (plateauZS hg)]
    exact cmTestOn_eq_negLap (plateauZS hg)
  let X : Test U → Fld U → ℝ := fun φ h => h φ
  let σ : Test U →₀ ℝ := Finsupp.single ψ t
  have hXm : ∀ φ : Test U, Measurable (X φ) := fun φ => measurable_distOn_apply φ
  -- Compute `comb`, `covShift`, `covNorm` for `σ = Finsupp.single ψ t`.
  have hcomb : ∀ h : Fld U, comb X σ h = t * h ψ := fun h => by
    unfold comb σ
    by_cases ht : t = 0
    · simp [ht]
    · simp [Finsupp.support_single_ne_zero _ ht, X]
  have hcovK : ∀ φ₁ φ₂ : Test U, covK X ν φ₁ φ₂ = greenCov (points U \ K) φ₁ φ₂ := fun φ₁ φ₂ => by
    unfold covK
    rw [hZ.covariance_eq', hAK]
  have hcovShift : ∀ φ : Test U, covShift X ν σ φ = t * plateProj U K g φ := fun φ => by
    unfold covShift σ
    by_cases ht : t = 0
    · simp [ht]
    · simp only [Finsupp.support_single_ne_zero _ ht, Finset.sum_singleton, Finsupp.single_eq_same]
      rw [hcovK, plateProj_apply hG hK hg φ, ← hψ_eq]
      -- Symmetry of `greenCov`: `greenCov A φ ψ = greenCov A ψ φ`.
      have hsymm : greenCov (points U \ K) φ ψ = greenCov (points U \ K) ψ φ := by
        rw [← hAK]
        change zeroGFFTestCov A φ ψ = zeroGFFTestCov A ψ φ
        rw [ambient_cov_eq_inner hG.2 hAU, ambient_cov_eq_inner hG.2 hAU, real_inner_comm]
      rw [hsymm]
  have hcovNorm : covNorm X ν σ = t ^ 2 * plateVar U K g := by
    unfold covNorm σ
    by_cases ht : t = 0
    · simp [ht]
    · simp only [Finsupp.support_single_ne_zero _ ht, Finset.sum_singleton, Finsupp.single_eq_same]
      rw [hcovShift ψ, plateProj_apply hG hK hg ψ, hψ_eq]
      unfold plateVar; ring
  -- Apply `QuantumZipper.CameronMartin.map_tiltMeasure_path` to `X` on `ν`.
  have hCM := map_tiltMeasure_path hZ.gaussian hXm hZ.centered σ
  have hCM_fld : tiltMeasure X ν σ = ν.map (fun h => h + t • plateProj U K g) := by
    -- Equality of finite measures on `Fld U` follows from equality of their `ev`-pushforwards.
    have hmap_ev : (tiltMeasure X ν σ).map ev = (ν.map (fun h => h + t • plateProj U K g)).map ev := by
      rw [Measure.map_map measurable_ev (measurable_add_fld _)]
      change (tiltMeasure X ν σ).map (fun h φ => X φ h) = _
      rw [hCM]
      congr 1; funext h φ
      show X φ h + covShift X ν σ φ = (h + t • plateProj U K g) φ
      rw [hcovShift φ]; rfl
    ext S hS
    rcases hS with ⟨B, hB, rfl⟩
    have h1 := Measure.map_apply measurable_ev hB (μ := tiltMeasure X ν σ)
    have h2 := Measure.map_apply measurable_ev hB (μ := ν.map (fun h => h + t • plateProj U K g))
    rw [← h1, hmap_ev, h2]
  -- Now factor `plateDensity m g t (h + M)` as `exp(t * plateB m g M - t^2 * plateQ U K g / 2) * tiltDensity`.
  let c : ℝ := Real.exp (t * plateB m g M - t ^ 2 * plateQ U K g / 2)
  have hdens : ∀ h : Fld U, plateDensity m g t (h + M) = c * tiltDensity X ν σ h := fun h => by
    unfold plateDensity plateY tiltDensity c plateB plateQ
    rw [hcomb h, hcovNorm, ← Real.exp_add]
    congr 1
    have hlin : ((h + M) - regular U m) ψ = h ψ + (M - regular U m) ψ := by
      change (h + M) ψ - regular U m ψ = h ψ + (M ψ - regular U m ψ)
      rw [ContinuousLinearMap.add_apply]; ring
    rw [show asTest U (negLap g) = ψ from rfl, hlin]
    ring
  -- Pull `withDensity` through `ν.map (· + M)` and apply `hCM_fld`.
  have haddM : Measurable (fun h : Fld U => h + M) := measurable_add_fld M
  have hdens_m : Measurable (fun h : Fld U => ENNReal.ofReal (plateDensity m g t h)) :=
    ENNReal.measurable_ofReal.comp (measurable_plateDensity m g t)
  have hwd : (ν.map (fun h => h + M)).withDensity (fun h => ENNReal.ofReal (plateDensity m g t h)) =
      (ν.withDensity (fun h => ENNReal.ofReal (plateDensity m g t (h + M)))).map (fun h => h + M) := by
    ext S hS
    rw [withDensity_apply _ hS, Measure.map_apply haddM hS, withDensity_apply _ (haddM hS),
      setLIntegral_map hS hdens_m haddM]
  rw [hwd]
  have hwd2 : ν.withDensity (fun h => ENNReal.ofReal (plateDensity m g t (h + M))) =
      ENNReal.ofReal c • tiltMeasure X ν σ := by
    unfold tiltMeasure
    have hfun : (fun h => ENNReal.ofReal (plateDensity m g t (h + M))) =
        fun h => ENNReal.ofReal c * ((tiltDensity X ν σ h).toNNReal : ℝ≥0∞) := by
      funext h
      rw [hdens h, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    rw [hfun]
    ext S hS
    rw [withDensity_apply _ hS, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hwd2, Measure.map_smul _ haddM.aemeasurable, hCM_fld,
    Measure.map_map haddM (measurable_add_fld _)]
  congr 2; funext h; abel

/-- Integral of `plateDensity m g t` against a shifted zero-boundary GFF `ν.map (· + M)`. -/
theorem integral_plateDensity_cond {U A : Window} (hG : Greenian U) (hAU : A ≤ U)
    {K : Set ℂ} (hK : IsClosed K) (hAK : points A = points U \ K)
    {m g : ℂ → ℝ} (hg : plateau K U g 1) (t : ℝ)
    {ν : Measure (Fld U)} [IsProbabilityMeasure ν] (hZ : IsZBGFFExtOn A U id ν) (M : Fld U) :
    ∫⁻ h, ENNReal.ofReal (plateDensity m g t h) ∂(ν.map (fun h => h + M)) =
      ENNReal.ofReal (Real.exp (t * plateB m g M - t ^ 2 * plateQ U K g / 2)) := by
  have h := congrArg (fun μ : Measure (Fld U) => μ univ)
    (cond_zb_tilt_measure hG hAU hK hAK hg t hZ M)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
    smul_eq_mul, Measure.map_apply (measurable_add_fld _) MeasurableSet.univ, preimage_univ,
    measure_univ, mul_one] at h
  exact h

/-- Tilted conditional characteristic functional of `ν.map (· + M)`. -/
theorem integral_plateDensity_mul_cis_cond {U A : Window} (hG : Greenian U) (hAU : A ≤ U)
    {K : Set ℂ} (hK : IsClosed K) (hAK : points A = points U \ K)
    {m g : ℂ → ℝ} (hg : plateau K U g 1) (t : ℝ)
    {ν : Measure (Fld U)} [IsProbabilityMeasure ν] (hZ : IsZBGFFExtOn A U id ν) (M : Fld U)
    (φ : Test U) :
    ∫ h, (plateDensity m g t h : ℂ) * cis (h φ) ∂(ν.map (fun h => h + M)) =
      (Real.exp (t * plateB m g M - t ^ 2 * plateQ U K g / 2) : ℂ) *
        charGaussian (M φ + t * plateProj U K g φ) (greenCov (points U \ K) φ φ) := by
  let c : ℝ := Real.exp (t * plateB m g M - t ^ 2 * plateQ U K g / 2)
  have hc : 0 < c := Real.exp_pos _
  let μ := ν.map (fun h => h + M)
  let μ_tilt := μ.withDensity (fun h => ENNReal.ofReal (plateDensity m g t h))
  have hEq := cond_zb_tilt_measure hG hAU hK hAK hg t hZ M
  -- Express the LHS as `∫ cis (h φ) ∂μ_tilt`.
  have hL : ∫ h, (plateDensity m g t h : ℂ) * cis (h φ) ∂μ = ∫ h, cis (h φ) ∂μ_tilt := by
    have hsm : (fun h : Fld U => (plateDensity m g t h : ℂ) * cis (h φ)) =
        fun h => (ENNReal.ofReal (plateDensity m g t h)).toReal • cis (h φ) := by
      funext h
      rw [ENNReal.toReal_ofReal (plateDensity_pos m g t h).le, Complex.real_smul]
    rw [hsm]
    exact (integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (measurable_plateDensity m g t))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _).symm
  rw [hL, hEq, integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]
  congr 1
  -- Evaluate `∫ cis (h φ) ∂(ν.map (· + (M + t • plateProj U K g)))`.
  have hν_char : ∀ ψ : Test U, (∫ T, cis (T ψ) ∂ν) = charGaussian 0 (greenCov (points A) ψ ψ) := by
    intro ψ
    have hψ := hZ.gaussian.hasGaussianLaw_eval ψ
    have hi := integral_exp_I_mul_of_hasGaussianLaw hψ (hZ.centered ψ)
    rw [← covariance_self hψ.aemeasurable, hZ.covariance_eq'] at hi
    have he : (fun T : Fld U => cis (T ψ)) = fun T => cexp (I * (T ψ : ℂ)) := by
      funext T; unfold cis; rw [mul_comm]
    change (∫ T : Fld U, cexp (I * (T ψ : ℂ)) ∂ν) = _ at hi
    rw [he, hi]; unfold charGaussian; rw [Complex.ofReal_exp]; congr 1; push_cast; dsimp [points]; ring
  rw [ambient_shift_char hν_char (M + t • plateProj U K g) φ, hAK]
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]

/-! ### Marginal Cameron–Martin invariance of `gffLaw U m` -/

theorem gff_tilt_shift_marginal {U : Window} (hG : Greenian U)
    {m g : ℂ → ℝ} (hm : Harmonic (points U) m) (hg : g ∈ zeroSpace (points U)) (t : ℝ) :
    let P₀ := gffLaw U m
    ((P₀.withDensity (fun h => ENNReal.ofReal (plateDensity m g t h))).map
      (fun h => h - regular U (t • g))) = P₀ := by
  intro P₀
  have hml : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  haveI : IsProbabilityMeasure P₀ := isProbabilityMeasure_gffLaw hG.2 hml
  have hGFF : GFF P₀ id m := gff_gffLaw hG.2 hml
  let X : Test U → Fld U → ℝ := fun φ h => h φ - ∫ z, m z * φ z
  have hX : IsZBGFFProcess U X P₀ := hGFF.2.2
  let gzs : zsSub U := ⟨g, hg⟩
  let f : zsSub U := t • gzs
  have hcm_smul : cmTestOn f = t • cmTestOn gzs := by
    ext z
    rw [congrFun (cmTestOn_eq_negLap f) z]
    change negLap (fun w => t * g w) z = t * cmTestOn gzs z
    rw [congrFun (cmTestOn_eq_negLap gzs) z]
    have ha : ContDiffAt ℝ 2 g z := (hg.1.of_le (by simp)).contDiffAt
    rw [N22_1.negLap_eq_at (contDiffAt_const.mul ha), N22_1.negLap_eq_at ha]
    change -(2 * π)⁻¹ * Laplacian.laplacian (t • g) z = _
    rw [InnerProductSpace.laplacian_smul t ha, smul_eq_mul]; ring
  have hcomb : ∀ h : Fld U, comb X (LQGMetric.MQ.cmSigma f) h = t * plateY m g h := fun h => by
    simp only [comb, LQGMetric.MQ.cmSigma, Finsupp.support_single_ne_zero _ one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, one_mul, hcm_smul]
    unfold X plateY
    rw [asTest_negLap_eq_cmTestOn gzs, regular_apply hml]
    change (h (t • cmTestOn gzs) - ∫ z, m z * (t * cmTestOn gzs z)) =
      t * (h (cmTestOn gzs) - ∫ z, m z * cmTestOn gzs z)
    rw [map_smul, smul_eq_mul]
    have hint : ∫ z, m z * (t * cmTestOn gzs z) = t * ∫ z, m z * cmTestOn gzs z := by
      rw [← integral_const_mul]; congr 1; funext z; ring
    rw [hint]; ring
  have hnorm : covNorm X P₀ (LQGMetric.MQ.cmSigma f) = t ^ 2 * energy (points U) g := by
    rw [LQGMetric.MQ.covNorm_cmSigma hG.2 hX f]
    change energy (points U) (t • g) = t ^ 2 * energy (points U) g
    rw [N39_1.energy_eq, N39_1.energy_eq]
    have hfderiv : ∀ z, ‖fderiv ℝ (t • g) z‖ ^ 2 = t ^ 2 * ‖fderiv ℝ g z‖ ^ 2 := fun z => by
      rw [fderiv_const_smul (hg.1.differentiable (by simp) z), norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    simp_rw [hfderiv, integral_const_mul]; ring
  have htilt_eq : P₀.withDensity (fun h => ENNReal.ofReal (plateDensity m g t h)) =
      tiltMeasure X P₀ (LQGMetric.MQ.cmSigma f) := by
    unfold tiltMeasure
    congr 1; funext h
    unfold plateDensity tiltDensity
    rw [hcomb h, hnorm]; rfl
  have hCM := LQGMetric.MQ.map_tiltMeasure_cmSigma hG.2 hG.1 hX f
  have hsub : Measurable (fun h : Fld U => h - regular U (t • g)) := measurable_sub_fld _
  have hloc_tg : LocallyIntegrableOn (t • g) (points U) :=
    (continuous_const.mul hg.1.continuous).locallyIntegrable.locallyIntegrableOn _
  -- Check equality on the cylinder `ev` pushforward.
  have hmap_ev : ((P₀.withDensity (fun h => ENNReal.ofReal (plateDensity m g t h))).map
      (fun h => h - regular U (t • g))).map ev = P₀.map ev := by
    rw [htilt_eq, Measure.map_map measurable_ev hsub]
    let shiftX : (Test U → ℝ) → (Test U → ℝ) := fun F φ => F φ + ∫ z, m z * φ z - ∫ z, (t • g) z * φ z
    have hshiftX : Measurable shiftX :=
      measurable_pi_lambda _ fun φ =>
        ((measurable_pi_apply φ).add_const _).sub_const _
    have hcomp1 : ev ∘ (fun h : Fld U => h - regular U (t • g)) =
        shiftX ∘ (fun h φ => X φ h) := by
      funext h φ
      show (h - regular U (t • g)) φ = (h φ - ∫ z, m z * φ z) + ∫ z, m z * φ z - ∫ z, (t • g) z * φ z
      change h φ - regular U (t • g) φ = _
      rw [regular_apply hloc_tg]; ring
    have hcomp2 : shiftX ∘ (fun h φ => X φ h + ∫ z, f.1 z * φ z) = ev := by
      funext h φ
      show ((h φ - ∫ z, m z * φ z) + ∫ z, (t • g) z * φ z) + ∫ z, m z * φ z - ∫ z, (t • g) z * φ z = h φ
      ring
    have hXpath : Measurable (fun h : Fld U => fun φ : Test U => X φ h) :=
      measurable_pi_lambda _ fun φ => (measurable_distOn_apply φ).sub_const _
    have hXpath2 : Measurable (fun h : Fld U => fun φ : Test U => X φ h + ∫ z, f.1 z * φ z) :=
      measurable_pi_lambda _ fun φ => ((measurable_distOn_apply φ).sub_const _).add_const _
    rw [hcomp1, ← Measure.map_map hshiftX hXpath, hCM, Measure.map_map hshiftX hXpath2, hcomp2]
  ext S hS
  rcases hS with ⟨B, hB, rfl⟩
  have h1 := Measure.map_apply measurable_ev hB
    (μ := (P₀.withDensity (fun h => ENNReal.ofReal (plateDensity m g t h))).map (fun h => h - regular U (t • g)))
  have h2 := Measure.map_apply measurable_ev hB (μ := P₀)
  rw [← h1, hmap_ev, h2]

/-! ### The shift-tilt involution and `J' = J` -/

/-- The Borel involution `(e, h) ↦ (e.addIndex (-1), h - regular U (p.r • g))`. -/
def shiftEquiv (p : Seed) (U : Window) (g : ℂ → ℝ) : ExitPair U ≃ᵐ ExitPair U where
  toFun x := (x.1.addIndex (-1), x.2 - regular U (p.r • g))
  invFun x := (x.1.addIndex 1, x.2 + regular U (p.r • g))
  left_inv x := by
    refine Prod.ext ?_ (sub_add_cancel _ _)
    unfold PlaneRay.addIndex
    congr 1; funext s; push_cast; ring
  right_inv x := by
    refine Prod.ext ?_ (add_sub_cancel_right _ _)
    unfold PlaneRay.addIndex
    congr 1; funext s; push_cast; ring
  measurable_toFun :=
    (measurable_addIndex.comp (measurable_fst.prodMk measurable_const)).prodMk
      ((measurable_sub_fld (regular U (p.r • g))).comp measurable_snd)
  measurable_invFun :=
    (measurable_addIndex.comp (measurable_fst.prodMk measurable_const)).prodMk
      ((measurable_add_fld (regular U (p.r • g))).comp measurable_snd)

theorem addIndex_exitTime (e : PlaneRay) (j : ℤ) (V : Window) :
    (e.addIndex j).exitTime V = e.exitTime V := rfl

theorem addIndex_absolute (e : PlaneRay) (j : ℤ) (s : ℝ) :
    (e.addIndex j).absolute s = (e.absolute s).addIndex j := by
  unfold PlaneRay.absolute PlaneRay.addIndex
  rfl

theorem addIndex_stoppedAt {e : PlaneRay} {V : Window} (h : e.stoppedAt V) (j : ℤ) :
    (e.addIndex j).stoppedAt V := by
  refine ⟨h.1, h.2.1, ?_⟩
  unfold PlaneRay.exitRay
  rw [addIndex_exitTime, addIndex_absolute, h.2.2]

theorem addIndex_admissibleTo {e : PlaneRay} {T : ℝ} (h : e.admissibleTo T) (j : ℤ) :
    (e.addIndex j).admissibleTo T :=
  ⟨geometricTo_addIndex h.1 j,
    fun s t hst ht x y ho => h.2 s t hst ht x y ((oldPoint_addIndex e j s t x y).1 ho)⟩

/-- **Main Stage 3 theorem (invariance of `ExitPrescription` under Cameron–Martin shift-tilt).** -/
theorem exitPrescription_shift_tilt {p : Seed} (hp : p.good) {U V O : Window} {m g : ℂ → ℝ}
    (hu : properData U m) (hV : exitWindow V U) (hVO : insideCompactly V O)
    (hg : plateau (closure (points O)) U g 1)
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    let J_tilt := J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2))
    let J' := J_tilt.map (shiftEquiv p U g)
    ExitPrescription p m V J' := by
  intro J_tilt J'
  haveI := hJ.1.1
  have hml : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hu.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  have hGFF_J : J.map Prod.snd = gffLaw U m := by
    have hP0 : GFF (gffLaw U m) id m := Classical.epsilon_spec (exists_gff_law hu.1.2 hml)
    have h1 := ((gff_iff hml).1 hJ.1).2.2
    have h2 := ((gff_iff hml).1 hP0).2.2
    -- Both `J.map Prod.snd` and `gffLaw U m` are centered ZB-GFF after subtracting `regular U m`.
    have hsub : (J.map Prod.snd).map (fun h => h - regular U m) =
        (gffLaw U m).map (fun h => h - regular U m) := by
      rw [Measure.map_map (measurable_sub_fld _) measurable_snd]
      exact InteractingSLE.WangWu.isZeroBoundaryGFF_unique h1 h2
    have hadd_inv : ∀ μ : Measure (Fld U),
        (μ.map (fun h => h - regular U m)).map (fun h => h + regular U m) = μ := fun μ => by
      rw [Measure.map_map (measurable_add_fld _) (measurable_sub_fld _)]
      simp [sub_add_cancel]
    rw [← hadd_inv (J.map Prod.snd), hsub, hadd_inv]
  -- 1. Marginal GFF law of `J'`.
  have hJ'_snd : J'.map Prod.snd = gffLaw U m := by
    have heq_map : J'.map Prod.snd =
        ((J.map Prod.snd).withDensity (fun h => ENNReal.ofReal (plateDensity m g p.r h))).map
          (fun h => h - regular U (p.r • g)) := by
      rw [show J' = J_tilt.map (shiftEquiv p U g) from rfl,
        Measure.map_map measurable_snd (shiftEquiv p U g).measurable]
      change J_tilt.map ((fun h => h - regular U (p.r • g)) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_sub_fld _) measurable_snd]
      congr 1
      exact map_withDensity_read measurable_snd
        (ENNReal.measurable_ofReal.comp (measurable_plateDensity m g p.r))
    rw [heq_map, hGFF_J]
    exact gff_tilt_shift_marginal hu.1 hu.2.2.2.2 (plateau_mem_zeroSpace hg) p.r
  haveI hProb_P0 : IsProbabilityMeasure (gffLaw U m) := isProbabilityMeasure_gffLaw hu.1.2 hml
  haveI hProb_J' : IsProbabilityMeasure J' :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).1 (hJ'_snd.symm ▸ hProb_P0)
  haveI hProb_Jtilt : IsProbabilityMeasure J_tilt :=
    (Measure.isProbabilityMeasure_map_iff (shiftEquiv p U g).measurable.aemeasurable).1 hProb_J'
  have hGFF_J' : GFF J' Prod.snd m := by
    apply (gff_iff hml).2
    refine ⟨hProb_J', measurable_snd, ?_⟩
    apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq (isZeroBoundaryGFF_gffLaw hu.1.2 hml)
      ((measurable_sub_fld _).comp measurable_snd)
    rw [← Measure.map_map (measurable_sub_fld _) measurable_snd, hJ'_snd]
  -- Equivalence `J_tilt ≪ J` and `J ≪ J_tilt`.
  have hAC_tj : J_tilt ≪ J := withDensity_absolutelyContinuous _ _
  have hAC_jt : J ≪ J_tilt :=
    withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp ((measurable_plateDensity m g p.r).comp measurable_snd)).aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (plateDensity_pos m g p.r x.2)).ne')
theorem ae_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (e : α ≃ᵐ β) {P : β → Prop} (h : ∀ᵐ x ∂μ, P (e x)) :
    ∀ᵐ y ∂μ.map e, P y := by
  obtain ⟨S, hSP, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine measure_mono_null (t := e.symm ⁻¹' S) (fun y hy => ?_) ?_
  · exact hSP (by simpa [e.apply_symm_apply] using hy)
  · rw [Measure.map_apply e.measurable (e.symm.measurable hSm)]
    have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext x; simp
    rw [hpre]; exact hS0

theorem regular_smul {U : Window} {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points U)) (t : ℝ) :
    regular U (t • g) = t • regular U g := by
  ext φ
  have htg : LocallyIntegrableOn (t • g) (points U) := hg.const_smul t
  change regular U (t • g) φ = t * regular U g φ
  rw [regular_apply htg, regular_apply hg, ← integral_const_mul]
  congr 1; funext z; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **Main Stage 3 theorem (invariance of `ExitPrescription` under Cameron–Martin shift-tilt).** -/
theorem exitPrescription_shift_tilt {p : Seed} (hp : p.good) {U V O : Window} {m g : ℂ → ℝ}
    (hu : properData U m) (hV : exitWindow V U) (hVO : insideCompactly V O)
    (hg : plateau (closure (points O)) U g 1)
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    let J_tilt := J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2))
    let J' := J_tilt.map (shiftEquiv p U g)
    ExitPrescription p m V J' := by
  intro J_tilt J'
  haveI := hJ.1.1
  have hml : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hu.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  have hloc_g : LocallyIntegrableOn g (points U) :=
    hg.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hGFF_J : J.map Prod.snd = gffLaw U m := by
    have hP0 : GFF (gffLaw U m) id m := gff_gffLaw hu.1.2 hml
    have h1 := ((gff_iff hml).1 hJ.1).2.2
    have h2 := ((gff_iff hml).1 hP0).2.2
    have hsub : (J.map Prod.snd).map (fun h => h - regular U m) =
        (gffLaw U m).map (fun h => h - regular U m) := by
      rw [Measure.map_map (measurable_sub_fld _) measurable_snd]
      exact h1.map_eq h2
    have hadd_inv : ∀ μ : Measure (Fld U),
        (μ.map (fun h => h - regular U m)).map (fun h => h + regular U m) = μ := fun μ => by
      rw [Measure.map_map (measurable_add_fld _) (measurable_sub_fld _)]
      simp [sub_add_cancel]
    rw [← hadd_inv (J.map Prod.snd), hsub, hadd_inv]
  -- 1. Marginal GFF law of `J'`.
  have hJ'_snd : J'.map Prod.snd = gffLaw U m := by
    have heq_map : J'.map Prod.snd =
        ((J.map Prod.snd).withDensity (fun h => ENNReal.ofReal (plateDensity m g p.r h))).map
          (fun h => h - regular U (p.r • g)) := by
      rw [show J' = J_tilt.map (shiftEquiv p U g) from rfl,
        Measure.map_map measurable_snd (shiftEquiv p U g).measurable]
      change J_tilt.map ((fun h => h - regular U (p.r • g)) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_sub_fld _) measurable_snd]
      congr 1
      exact map_withDensity_read measurable_snd
        (ENNReal.measurable_ofReal.comp (measurable_plateDensity m g p.r))
    rw [heq_map, hGFF_J]
    exact gff_tilt_shift_marginal hu.1 hu.2.2.2.2 (plateau_mem_zeroSpace hg) p.r
  haveI hProb_P0 : IsProbabilityMeasure (gffLaw U m) := isProbabilityMeasure_gffLaw hu.1.2 hml
  haveI hProb_J' : IsProbabilityMeasure J' :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).1 (hJ'_snd.symm ▸ hProb_P0)
  haveI hProb_Jtilt : IsProbabilityMeasure J_tilt :=
    (Measure.isProbabilityMeasure_map_iff (shiftEquiv p U g).measurable.aemeasurable).1 hProb_J'
  have hGFF_J' : GFF J' Prod.snd m := by
    apply (gff_iff hml).2
    refine ⟨hProb_J', measurable_snd, ?_⟩
    apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq (isZeroBoundaryGFF_gffLaw hu.1.2 hml)
      ((measurable_sub_fld _).comp measurable_snd)
    rw [← Measure.map_map (measurable_sub_fld _) measurable_snd, hJ'_snd]
  -- Equivalence `J_tilt ≪ J` and `J ≪ J_tilt`.
  have hAC_tj : J_tilt ≪ J := withDensity_absolutelyContinuous _ _
  have hAC_jt : J ≪ J_tilt :=
    withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp ((measurable_plateDensity m g p.r).comp measurable_snd)).aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (plateDensity_pos m g p.r x.2)).ne')
  -- 2. Path properties `J'`-a.e.
  have hPath_J' : ∀ᵐ x ∂J', let t := x.1.exitTime V
      x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t) := by
    refine ae_map_equiv (shiftEquiv p U g) ?_
    filter_upwards [hAC_tj.ae_le hJ.2.1] with x hx
    refine ⟨addIndex_stoppedAt hx.1 (-1), ?_, fun hρ => ?_⟩
    · change (x.1.addIndex (-1)).admissibleTo ((x.1.addIndex (-1)).exitTime V)
      rw [addIndex_exitTime]
      exact addIndex_admissibleTo hx.2.1 (-1)
    · change (x.1.addIndex (-1)).passiveTo ((x.1.addIndex (-1)).exitTime V)
      rw [addIndex_exitTime]
      exact passiveTo_addIndex (hx.2.2 hρ) (-1)
  refine ⟨hGFF_J', hPath_J', ?_⟩
  -- 3. Conditional `GreenGiven` for every `exitStop V J' τ`.
  intro τ hτ
  let addNeg : PlaneRay ≃ᵐ PlaneRay :=
    { toFun := fun e => e.addIndex (-1)
      invFun := fun e => e.addIndex 1
      left_inv := fun e => by unfold PlaneRay.addIndex; congr 1; funext s; push_cast; ring
      right_inv := fun e => by unfold PlaneRay.addIndex; congr 1; funext s; push_cast; ring
      measurable_toFun := measurable_addIndex.comp (measurable_id.prodMk measurable_const)
      measurable_invFun := measurable_addIndex.comp (measurable_id.prodMk measurable_const) }
  let τ₀ : PlaneRay → ℝ := fun e => τ (addNeg e)
  -- Pull `exitStop V J' τ` back to `exitStop V J τ₀`.
  have hJ'_fst : J'.map Prod.fst = (J_tilt.map Prod.fst).map addNeg := by
    rw [show J' = J_tilt.map (shiftEquiv p U g) from rfl,
      Measure.map_map measurable_fst (shiftEquiv p U g).measurable,
      Measure.map_map addNeg.measurable measurable_fst]
    rfl
  have hτ₀_stop : exitStop V J τ₀ := by
    have hτ_aem : AEMeasurable τ₀ (J.map Prod.fst) :=
      ((hτ.1.1.comp_measurable addNeg.measurable).congr (by rfl)).mono_ac
        (by
          have : (J_tilt.map Prod.fst).map addNeg ≪ J'.map Prod.fst := hJ'_fst ▸ Measure.AbsolutelyContinuous.rfl
          have h1 : J.map Prod.fst ≪ J_tilt.map Prod.fst := hAC_jt.map measurable_fst
          exact h1)
    -- Direct proof of `AEMeasurable τ₀ (J.map Prod.fst)`:
    have hτ₀_aem : AEMeasurable τ₀ (J.map Prod.fst) := by
      have h1 : AEMeasurable (τ ∘ addNeg) (J_tilt.map Prod.fst) :=
        (hJ'_fst ▸ hτ.1.1).comp_measurable addNeg.measurable
      exact h1.mono_ac (hAC_jt.map measurable_fst)
    refine ⟨⟨hτ₀_aem, fun s => ?_⟩, ?_⟩
    · obtain ⟨B, hB, hBE⟩ := hτ.1.2 s
      obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
      refine ⟨(fun e => e.absolute s) ⁻¹' (addNeg ⁻¹' C),
        MeasurableSpace.measurableSet_comap.2 ⟨_, addNeg.measurable hC, rfl⟩, ?_⟩
      have hBE' : ∀ᵐ e ∂(J_tilt.map Prod.fst).map addNeg, τ e ≤ s ↔ e.absolute s ∈ C :=
        hJ'_fst ▸ hBE
      have hBE_t : ∀ᵐ e ∂J_tilt.map Prod.fst, τ (addNeg e) ≤ s ↔ (addNeg e).absolute s ∈ C :=
        ae_of_ae_map addNeg.measurable.aemeasurable hBE'
      filter_upwards [(hAC_jt.map measurable_fst).ae_le hBE_t] with e he
      simpa [τ₀, addNeg, addIndex_absolute] using he
    · have hb_t : ∀ᵐ x ∂J_tilt, τ (shiftEquiv p U g x).1 ≤ (shiftEquiv p U g x).1.exitTime V :=
        ae_of_ae_map (shiftEquiv p U g).measurable.aemeasurable hτ.2
      filter_upwards [hAC_jt.ae_le hb_t] with x hx
      simpa [τ₀, addNeg, shiftEquiv, addIndex_exitTime] using hx
  -- Obtain `M₀` from `hJ.2.2 τ₀ hτ₀_stop`.
  obtain ⟨M₀, hM₀_gnd, hM₀_gg⟩ := hJ.2.2 τ₀ hτ₀_stop
  let H₀ : ExitPair U → ℝ × PlaneRay := fun x => (τ₀ x.1, x.1.absolute (τ₀ x.1))
  let H₁ : ExitPair U → ℝ × PlaneRay := fun x => (τ x.1, x.1.absolute (τ x.1))
  have hcJ := exit_continuous hJ
  have hτ₀_m : AEMeasurable (fun x : ExitPair U => τ₀ x.1) J :=
    hτ₀_stop.1.1.comp_measurable measurable_fst
  have hH₀_aem : AEMeasurable H₀ J :=
    hτ₀_m.prodMk (aemeasurable_absolute measurable_fst hcJ hτ₀_m)
  let H₀m : ExitPair U → ℝ × PlaneRay := hH₀_aem.mk H₀
  have hH₀m : Measurable H₀m := hH₀_aem.measurable_mk
  have hH₀_ae : H₀ =ᵐ[J] H₀m := hH₀_aem.ae_eq_mk
  -- Express `M₀` as a Borel function `b₀ ∘ H₀m` and characterize `condDistrib Prod.snd H₀m J`.
  have hM₀_gg' : GreenGiven J (readSigma J H₀m) Prod.snd M₀ (fun x => points U \ x.1.trace (τ₀ x.1)) := by
    rwa [← N21_1Pair.disk_readSigma_congr hH₀_ae]
  have hA₀_open : ∀ᵐ x ∂J, IsOpen (points U \ x.1.trace (τ₀ x.1)) ∧
      points U \ x.1.trace (τ₀ x.1) ⊆ points U := by
    filter_upwards [hJ.2.1, hτ₀_stop.2] with x hx hle
    have hgeo := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hle
    exact ⟨U.isOpen.sdiff (isClosed_trace x.1 _ hgeo.1 hgeo.2.2.1), sdiff_subset⟩
  have hCond := greenGiven_condDistrib_full hu.1.2 measurable_snd.aemeasurable hH₀m hA₀_open hM₀_gg'
  -- Define the tilted mean `M_tilt x := M₀ x + p.r • plateProj U (x.1.trace (τ₀ x.1)) g`
  -- and the shifted mean `M₁ y := M_tilt ((shiftEquiv p U g).symm y) - regular U (p.r • g)`.
  -- First show `M₀` and `x ↦ plateProj U (x.1.trace (τ₀ x.1)) g` are `H₀m`-measurable a.e.
  let M_tilt : ExitPair U → Fld U := fun x => M₀ x + p.r • plateProj U (x.1.trace (τ₀ x.1)) g
  -- Step 3a: Identify `K_t := condDistrib Prod.snd H₀m J_tilt` via `cond_zb_tilt_measure`.
  let K_J : Kernel (ℝ × PlaneRay) (Fld U) := condDistrib Prod.snd H₀m J
  let K_t : Kernel (ℝ × PlaneRay) (Fld U) := condDistrib Prod.snd H₀m J_tilt
  have hGiven_J : Given J H₀m Prod.snd K_J := given_condDistrib hH₀m.aemeasurable measurable_snd.aemeasurable
  have hGiven_t : Given J_tilt H₀m Prod.snd K_t := given_condDistrib hH₀m.aemeasurable measurable_snd.aemeasurable
  have hDens_m : Measurable (fun h : Fld U => ENNReal.ofReal (plateDensity m g p.r h)) :=
    ENNReal.measurable_ofReal.comp (measurable_plateDensity m g p.r)
  -- For `J`-a.e. `x`, `x.1.trace (τ₀ x.1) ⊆ closure (points O)` and `IsClosed (x.1.trace (τ₀ x.1))`.
  have hTrace_sub : ∀ᵐ x ∂J, IsClosed (x.1.trace (τ₀ x.1)) ∧
      x.1.trace (τ₀ x.1) ⊆ closure (points O) ∧
      x.1.trace (τ₀ x.1) ⊆ points U ∧
      plateau (x.1.trace (τ₀ x.1)) U g 1 := by
    filter_upwards [hJ.2.1, hτ₀_stop.2] with x hx hle
    have hgeo := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hle
    have hcl := isClosed_trace x.1 _ hgeo.1 hgeo.2.2.1
    have hsubV : x.1.trace (τ₀ x.1) ⊆ closure (points V) := by
      rintro z (rfl | ⟨u, hu, rfl⟩)
      · exact subset_closure hV.1
      · by_cases hlt : u < x.1.exitTime V
        · exact subset_closure (hx.1.2.1 u hlt)
        · have heq : u = x.1.exitTime V := le_antisymm (hu.trans hle) (le_of_not_gt hlt)
          subst heq
          -- `η (exitTime V)` is a left limit of `η u ∈ points V` (`u < exitTime V`), hence in `closure (points V)`.
          have hlim : Tendsto x.1.η (𝓝[<] (x.1.exitTime V)) (𝓝 (x.1.η (x.1.exitTime V))) :=
            (hx.2.1.1.2.2.1 (x.1.exitTime V) le_rfl).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
          have hmem : ∀ᶠ u in 𝓝[<] (x.1.exitTime V), x.1.η u ∈ points V :=
            eventually_nhdsWithin_of_forall fun u hu => hx.1.2.1 u hu
          exact mem_closure_of_tendsto hlim hmem
    have hsubO : x.1.trace (τ₀ x.1) ⊆ closure (points O) :=
      hsubV.trans (hVO.2.trans subset_closure)
    have hsubU : x.1.trace (τ₀ x.1) ⊆ points U :=
      hsubV.trans hV.2.2.2
    have hplat : plateau (x.1.trace (τ₀ x.1)) U g 1 :=
      ⟨hg.1, hg.2.1, hg.2.2.1, by obtain ⟨W₀, hW₀, hOW₀, hone⟩ := hg.2.2.2; exact ⟨W₀, hW₀, hsubO.trans hOW₀, hone⟩⟩
    exact ⟨hcl, hsubO, hsubU, hplat⟩
  -- For `J`-a.e. `x`, the tilted `K_J (H₀m x)` equals `c(x) • (ν_x.map (· + M_tilt x))`.
  -- Check that the Radon–Nikodym kernel `L(z) := normalize ((K_J z).withDensity (ofReal ∘ plateDensity))`
  -- satisfies `Given J_tilt H₀m Prod.snd L` on rectangles, hence `K_t (H₀m x) = L (H₀m x)` a.e.!
  let L_raw : (ℝ × PlaneRay) → Measure (Fld U) :=
    fun z => (K_J z).withDensity (fun h => ENNReal.ofReal (plateDensity m g p.r h))
  let L : (ℝ × PlaneRay) → Measure (Fld U) := fun z => normalize (L_raw z)
  have hL_raw_mass : ∀ᵐ x ∂J, L_raw (H₀m x) univ ≠ 0 ∧ L_raw (H₀m x) univ ≠ ∞ ∧
      ∃ ν : Measure (Fld U), IsProbabilityMeasure ν ∧
        IsZBGFFExtOn (win (points U \ x.1.trace (τ₀ x.1))) U id ν ∧
        L (H₀m x) = ν.map (fun h => h + M_tilt x) := by
    filter_upwards [hCond, hTrace_sub] with x ⟨ν, hν, hZ, hKeq⟩ ⟨hKcl, _, _, hplat⟩
    letI := hν
    let A : Window := win (points U \ x.1.trace (τ₀ x.1))
    have hA_pts : points A = points U \ x.1.trace (τ₀ x.1) := (U.isOpen.sdiff hKcl).interior_eq
    have hAU : A ≤ U := fun _ hz => (hA_pts ▸ hz).1
    have htilt := cond_zb_tilt_measure hu.1 hAU hKcl hA_pts hplat p.r hZ (M₀ x)
    have hLraw_eq : L_raw (H₀m x) =
        ENNReal.ofReal (Real.exp (p.r * plateB m g (M₀ x) -
          p.r ^ 2 * plateQ U (x.1.trace (τ₀ x.1)) g / 2)) •
        ν.map (fun h => h + M_tilt x) := by
      dsimp only [L_raw]
      rw [hKeq]
      exact htilt
    set c : ℝ := Real.exp (p.r * plateB m g (M₀ x) - p.r ^ 2 * plateQ U (x.1.trace (τ₀ x.1)) g / 2)
    have hc_pos : 0 < c := Real.exp_pos _
    have hmass : L_raw (H₀m x) univ = ENNReal.ofReal c := by
      rw [hLraw_eq, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_add_fld _) MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
    refine ⟨by rw [hmass]; exact (ENNReal.ofReal_pos.2 hc_pos).ne',
      by rw [hmass]; exact ENNReal.ofReal_ne_top, ν, hν, hZ, ?_⟩
    unfold L normalize
    rw [hmass, hLraw_eq, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  -- Verify `J_tilt {x | H₀m x ∈ S ∧ x.2 ∈ B} = ∫⁻ x in H₀m ⁻¹' S, L (H₀m x) B ∂J_tilt` for all measurable `S, B`.
  have hL_meas : ∀ B : Set (Fld U), MeasurableSet B → Measurable (fun z => L z B) := by
    intro B hB
    have hraw : ∀ C : Set (Fld U), MeasurableSet C → Measurable (fun z => L_raw z C) := fun C hC => by
      have heq : (fun z => L_raw z C) = fun z => ∫⁻ h, C.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) h ∂K_J z := by
        funext z
        rw [show L_raw z = (K_J z).withDensity (fun h => ENNReal.ofReal (plateDensity m g p.r h)) from rfl,
          withDensity_apply _ hC, lintegral_indicator hC]
      rw [heq]
      exact (hDens_m.indicator hC).comp measurable_snd |>.lintegral_kernel_prod_right'
    unfold L normalize
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (hraw univ MeasurableSet.univ).inv.mul (hraw B hB)
  have hTilt_rect : ∀ (S : Set (ℝ × PlaneRay)) (B : Set (Fld U)),
      MeasurableSet S → MeasurableSet B →
      J_tilt {x | H₀m x ∈ S ∧ x.2 ∈ B} = ∫⁻ x in H₀m ⁻¹' S, L (H₀m x) B ∂J_tilt := by
    intro S B hS hB
    -- Helper: for any measurable `f : Fld U → ℝ≥0∞`, `∫⁻ x in H₀m ⁻¹' S, f x.2 ∂J = ∫⁻ x in H₀m ⁻¹' S, (∫⁻ h, f h ∂K_J (H₀m x)) ∂J`.
    have hdis : ∀ (f : Fld U → ℝ≥0∞), Measurable f →
        ∫⁻ x in H₀m ⁻¹' S, f x.2 ∂J = ∫⁻ x in H₀m ⁻¹' S, (∫⁻ h, f h ∂K_J (H₀m x)) ∂J := by
      intro f hf
      have hcomp := compProd_map_condDistrib hH₀m.aemeasurable measurable_snd.aemeasurable (μ := J)
      have h1 : ∫⁻ x in H₀m ⁻¹' S, f x.2 ∂J =
          ∫⁻ y in S ×ˢ (univ : Set (Fld U)), f y.2 ∂(J.map (fun x => (H₀m x, x.2))) := by
        rw [setLIntegral_map (hS.prod MeasurableSet.univ) (hf.comp measurable_snd)
          (hH₀m.prodMk measurable_snd)]
        rfl
      rw [h1, ← hcomp, Measure.setLIntegral_compProd (hS.prod MeasurableSet.univ) (hf.comp measurable_snd)]
      have h2 : ∫⁻ z in S, ∫⁻ h, f h ∂K_J z ∂(J.map H₀m) =
          ∫⁻ x in H₀m ⁻¹' S, (∫⁻ h, f h ∂K_J (H₀m x)) ∂J := by
        rw [setLIntegral_map hS ((hf.comp measurable_snd).lintegral_kernel_prod_right') hH₀m]
      rw [← h2]
      refine setLIntegral_congr_fun hS fun z hz => ?_
      simp [hz]
    have hLHS : J_tilt {x | H₀m x ∈ S ∧ x.2 ∈ B} =
        ∫⁻ x in H₀m ⁻¹' S, L_raw (H₀m x) B ∂J := by
      have hset : {x : ExitPair U | H₀m x ∈ S ∧ x.2 ∈ B} = (H₀m ⁻¹' S) ∩ (Prod.snd ⁻¹' B) := rfl
      rw [show J_tilt = J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2)) from rfl,
        withDensity_apply _ ((hH₀m hS).inter (measurable_snd hB)),
        ← lintegral_indicator ((hH₀m hS).inter (measurable_snd hB))]
      have hind : ((H₀m ⁻¹' S) ∩ (Prod.snd ⁻¹' B)).indicator
          (fun x : ExitPair U => ENNReal.ofReal (plateDensity m g p.r x.2)) =
          (H₀m ⁻¹' S).indicator (fun x => B.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) x.2) := by
        funext x; by_cases hx : x ∈ H₀m ⁻¹' S <;> by_cases hb : x.2 ∈ B <;> simp [hx, hb]
      rw [hind, lintegral_indicator (hH₀m hS), hdis _ (hDens_m.indicator hB)]
      refine setLIntegral_congr_fun (hH₀m hS) fun x _ => ?_
      rw [show L_raw (H₀m x) = (K_J (H₀m x)).withDensity (fun h => ENNReal.ofReal (plateDensity m g p.r h)) from rfl,
        withDensity_apply _ hB, lintegral_indicator hB]
    have hRHS : ∫⁻ x in H₀m ⁻¹' S, L (H₀m x) B ∂J_tilt =
        ∫⁻ x in H₀m ⁻¹' S, L_raw (H₀m x) B ∂J := by
      rw [show J_tilt = J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2)) from rfl,
        setLIntegral_withDensity_eq_setLIntegral_mul _
          (hDens_m.comp measurable_snd) ((hL_meas B hB).comp hH₀m) (hH₀m hS)]
      -- Pull `L (H₀m x) B` (measurable in `H₀m x`) out of the inner disintegration over `K_J`.
      have hcomp := compProd_map_condDistrib hH₀m.aemeasurable measurable_snd.aemeasurable (μ := J)
      have hmul_dis : ∫⁻ x in H₀m ⁻¹' S, ENNReal.ofReal (plateDensity m g p.r x.2) * L (H₀m x) B ∂J =
          ∫⁻ x in H₀m ⁻¹' S, L_raw (H₀m x) univ * L (H₀m x) B ∂J := by
        have h1 : ∫⁻ x in H₀m ⁻¹' S, ENNReal.ofReal (plateDensity m g p.r x.2) * L (H₀m x) B ∂J =
            ∫⁻ y in S ×ˢ (univ : Set (Fld U)), ENNReal.ofReal (plateDensity m g p.r y.2) * L y.1 B
              ∂(J.map (fun x => (H₀m x, x.2))) := by
          rw [setLIntegral_map (hS.prod MeasurableSet.univ)
            ((hDens_m.comp measurable_snd).mul ((hL_meas B hB).comp measurable_fst))
            (hH₀m.prodMk measurable_snd)]
          rfl
        rw [h1, ← hcomp, Measure.setLIntegral_compProd (hS.prod MeasurableSet.univ)
          ((hDens_m.comp measurable_snd).mul ((hL_meas B hB).comp measurable_fst))]
        have h2 : ∫⁻ z in S, ∫⁻ h, ENNReal.ofReal (plateDensity m g p.r h) * L z B ∂K_J z ∂(J.map H₀m) =
            ∫⁻ z in S, L_raw z univ * L z B ∂(J.map H₀m) := by
          refine setLIntegral_congr_fun hS fun z _ => ?_
          rw [lintegral_mul_const _ hDens_m,
            show L_raw z univ = ∫⁻ h, ENNReal.ofReal (plateDensity m g p.r h) ∂K_J z from by
              rw [show L_raw z = (K_J z).withDensity (fun h => ENNReal.ofReal (plateDensity m g p.r h)) from rfl,
                withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]]
        rw [h2, setLIntegral_map hS
          (((hDens_m.comp measurable_snd).lintegral_kernel_prod_right' |>.congr fun z => by
            rw [show L_raw z = (K_J z).withDensity (fun h => ENNReal.ofReal (plateDensity m g p.r h)) from rfl,
              withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]).mul (hL_meas B hB)) hH₀m]
      rw [hmul_dis]
      refine setLIntegral_congr_ae (hH₀m hS) ?_
      filter_upwards [hL_raw_mass] with x hx _
      unfold L normalize
      rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hx.1 hx.2.1, one_mul]
    rw [hLHS, hRHS]
  -- Deduce `K_t (H₀m x) = L (H₀m x)` for `J_tilt`-a.e. `x` by countable generating π-system on `Fld U`.
  have hKt_eq_L : ∀ᵐ x ∂J_tilt, K_t (H₀m x) = L (H₀m x) := by
    have hK_rect_eq : ∀ (B : Set (Fld U)), MeasurableSet B →
        ∀ᵐ x ∂J_tilt, K_t (H₀m x) B = L (H₀m x) B := by
      intro B hB
      have h1 : ∀ S : Set (ℝ × PlaneRay), MeasurableSet S →
          ∫⁻ z in S, K_t z B ∂(J_tilt.map H₀m) = ∫⁻ z in S, L z B ∂(J_tilt.map H₀m) := by
        intro S hS
        rw [setLIntegral_map hS (Kernel.measurable_coe K_t hB) hH₀m,
          setLIntegral_map hS (hL_meas B hB) hH₀m, ← hGiven_t.2.2.2.2 S B hS hB,
          hTilt_rect S B hS hB]
      have hae_map := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (Kernel.measurable_coe K_t hB) (hL_meas B hB) (fun S hS _ => h1 S hS)
      exact ae_of_ae_map hH₀m.aemeasurable hae_map
    -- On Standard Borel `Fld U`, countable generating sets (`measurableEquivReal` / `distGen`) identify measures!
    -- Even simpler: check equality via `fld_measure_eq_of_comb_char` (same `cis (T (comb U c))` integral)!
    have hchar_eq : ∀ c : CoordJ, ∀ᵐ x ∂J_tilt,
        (∫ T, cis (T (LQGMetric.comb U c)) ∂K_t (H₀m x)) = ∫ T, cis (T (LQGMetric.comb U c)) ∂L (H₀m x) := by
      intro c
      have hcond_Kt := condExp_readSigma_given_ae hGiven_t
        (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply (LQGMetric.comb U c)))
        (fun _ => (norm_cis _).le)
      -- Both `K_t z` and `L z` agree on all measurable sets `B` of the form `(· (LQGMetric.comb U c)) ⁻¹' I`
      -- for rational intervals `I` (countably many!), so their `· (LQGMetric.comb U c)` pushforwards agree a.e.!
      have hq_eq : ∀ q : ℚ, ∀ᵐ x ∂J_tilt,
          K_t (H₀m x) ((fun T : Fld U => T (LQGMetric.comb U c)) ⁻¹' Iic (q : ℝ)) =
            L (H₀m x) ((fun T : Fld U => T (LQGMetric.comb U c)) ⁻¹' Iic (q : ℝ)) :=
        fun q => hK_rect_eq _ (measurableSet_Iic.preimage (measurable_distOn_apply (LQGMetric.comb U c)))
      filter_upwards [ae_all_iff.2 hq_eq, hAC_tj.ae_le hL_raw_mass] with x hx ⟨_, _, ν, hν, _, hLeq⟩
      letI := hν
      have hprobL : IsProbabilityMeasure (L (H₀m x)) := hLeq ▸ inferInstance
      have hmap_eq : (K_t (H₀m x)).map (fun T : Fld U => T (LQGMetric.comb U c)) =
          (L (H₀m x)).map (fun T : Fld U => T (LQGMetric.comb U c)) := by
        refine Measure.ext_of_Iic _ _ fun a => ?_
        -- Approximate `Iic a` from above by `Iic (q_n : ℝ)` with rationals `q_n ↓ a`.
        have hq_ex : ∀ n : ℕ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < a + 1 / ((n : ℝ) + 1) := fun n =>
          exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        choose qseq hq_gt hq_lt using hq_ex
        let rseq : ℕ → ℚ := fun n => Nat.rec (qseq 0) (fun k rk => min rk (qseq (k + 1))) n
        have hr_anti : Antitone (fun n => (rseq n : ℝ)) :=
          antitone_nat_of_succ_le fun n => by exact_mod_cast min_le_left (rseq n) (qseq (n + 1))
        have hr_gt : ∀ n, a < (rseq n : ℝ) := fun n => by
          induction n with
          | zero => exact hq_gt 0
          | succ k ih => exact lt_min ih (hq_gt (k + 1))
        have hr_le : ∀ n, (rseq n : ℝ) ≤ qseq n := fun n => by
          cases n with
          | zero => exact le_rfl
          | succ k => exact_mod_cast min_le_right (rseq k) (qseq (k + 1))
        have hIic_eq : Iic a = ⋂ n : ℕ, Iic (rseq n : ℝ) := by
          ext t; simp only [mem_Iic, mem_iInter]
          constructor
          · intro ht n; exact ht.trans (hr_gt n).le
          · intro ht
            by_contra! hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
            have h1 := ht n
            have h2 := (hr_le n).trans_lt (hq_lt n)
            linarith
        have hlim : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
            Tendsto (fun n => μ (Iic (rseq n : ℝ))) atTop (𝓝 (μ (Iic a))) := fun μ _ => by
          rw [hIic_eq]
          exact tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
            (fun i j hij => Iic_subset_Iic.2 (hr_anti hij)) ⟨0, measure_ne_top μ _⟩
        have hEq_n : ∀ n, (K_t (H₀m x)).map (fun T : Fld U => T (LQGMetric.comb U c)) (Iic (rseq n : ℝ)) =
            (L (H₀m x)).map (fun T : Fld U => T (LQGMetric.comb U c)) (Iic (rseq n : ℝ)) := fun n => by
          rw [Measure.map_apply (measurable_distOn_apply _) measurableSet_Iic,
            Measure.map_apply (measurable_distOn_apply _) measurableSet_Iic]
          exact hx (rseq n)
        exact tendsto_nhds_unique (hlim _) ((hlim _).congr (fun n => (hEq_n n).symm))
      have hf : AEStronglyMeasurable (fun y : ℝ => cis y)
          ((K_t (H₀m x)).map (fun T : Fld U => T (LQGMetric.comb U c))) :=
        N21_2.continuous_cis.aestronglyMeasurable
      have hf' : AEStronglyMeasurable (fun y : ℝ => cis y)
          ((L (H₀m x)).map (fun T : Fld U => T (LQGMetric.comb U c))) :=
        N21_2.continuous_cis.aestronglyMeasurable
      rw [← integral_map (measurable_distOn_apply _).aemeasurable hf,
        ← integral_map (measurable_distOn_apply _).aemeasurable hf', hmap_eq]
    filter_upwards [ae_all_iff.2 hchar_eq, hAC_tj.ae_le hL_raw_mass] with x hx ⟨_, _, ν, hν, _, hLeq⟩
    letI := hν
    haveI : IsProbabilityMeasure (L (H₀m x)) := hLeq ▸ inferInstance
    exact fld_measure_eq_of_comb_char hx
  -- Step 3b: Show `kernelMean U K_t (H₀m x) = M_tilt x` for `J_tilt`-a.e. `x`.
  let M_t_meas : ExitPair U → Fld U := fun x => kernelMean U K_t (H₀m x)
  have hMt_m : Measurable M_t_meas := (measurable_kernelMean U K_t).comp hH₀m
  have hMt_eq : M_t_meas =ᵐ[J_tilt] M_tilt := by
    filter_upwards [hKt_eq_L, hAC_tj.ae_le hL_raw_mass] with x hKeq ⟨_, _, ν, hν, hZ, hLeq⟩
    letI := hν
    have hK_ν : K_t (H₀m x) = ν.map (fun h => h + M_tilt x) := hKeq.trans hLeq
    have hcoord : ∀ c : CoordJ, (∫ g, g (LQGMetric.comb U c) ∂K_t (H₀m x)) = pairJ U (M_tilt x) c := by
      intro c
      rw [hK_ν, integral_map (measurable_add_fld _).aemeasurable
        (measurable_distOn_apply _).aestronglyMeasurable]
      have hψ := hZ.gaussian.hasGaussianLaw_eval (LQGMetric.comb U c)
      have hint : Integrable (fun h : Fld U => h (LQGMetric.comb U c)) ν :=
        (hψ.memLp_two.integrable one_le_two)
      change ∫ h, (h + M_tilt x) (LQGMetric.comb U c) ∂ν = M_tilt x (LQGMetric.comb U c)
      simp_rw [ContinuousLinearMap.add_apply]
      rw [integral_add hint (integrable_const _), hZ.centered (LQGMetric.comb U c), zero_add,
        integral_const, probReal_univ, one_smul]
    change pairJInv U (fun c => ∫ g, g (LQGMetric.comb U c) ∂K_t (H₀m x)) = M_tilt x
    rw [show (fun c => ∫ g, g (LQGMetric.comb U c) ∂K_t (H₀m x)) = pairJ U (M_tilt x) from funext hcoord,
      pairJInv_pairJ]
  -- Step 3c: Push `M_t_meas - regular U (p.r • g)` across `shiftEquiv p U g` to get `M₁` on `J'`.
  let M₁ : ExitPair U → Fld U := fun y => M_t_meas ((shiftEquiv p U g).symm y) - regular U (p.r • g)
  have hM₁_m : Measurable M₁ :=
    (measurable_sub_fld _).comp (hMt_m.comp (shiftEquiv p U g).symm.measurable)
  -- Check `M₁` satisfies `grounded` `J'`-a.e.
  have hM₁_gnd : ∀ᵐ y ∂J', y.1.grounded p m (τ y.1) (M₁ y) := by
    refine ae_map_equiv (shiftEquiv p U g) ?_
    filter_upwards [hMt_eq, hAC_tj.ae_le hM₀_gnd, hAC_tj.ae_le hTrace_sub] with x hMx hGnd ⟨hKcl, _, hKU, hplat⟩
    change (x.1.addIndex (-1)).grounded p m (τ (x.1.addIndex (-1)))
      (M_t_meas ((shiftEquiv p U g).symm (shiftEquiv p U g x)) - regular U (p.r • g))
    rw [(shiftEquiv p U g).symm_apply_apply, hMx]
    have hEq_M : M_tilt x - regular U (p.r • g) =
        M₀ x + (((-1 : ℤ) : ℝ) * p.r) • plateU U (x.1.trace (τ₀ x.1)) g := by
      dsimp only [M_tilt]
      rw [regular_smul hloc_g p.r]
      unfold plateU
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul, smul_sub]
      abel
    rw [hEq_M]
    exact addIndex_grounded hp (-1) hu.1 hu.2.2.2.2 hKcl hKU hplat hGnd
  -- Check `GreenGiven J' (readSigma J' H₁) Prod.snd M₁ (fun y => points U \ y.1.trace (τ y.1))`.
  let pairAddNeg : ℝ × PlaneRay ≃ᵐ ℝ × PlaneRay :=
    { toFun := fun z => (z.1, addNeg z.2)
      invFun := fun z => (z.1, addNeg.symm z.2)
      left_inv := fun z => Prod.ext rfl (addNeg.symm_apply_apply z.2)
      right_inv := fun z => Prod.ext rfl (addNeg.apply_symm_apply z.2)
      measurable_toFun := measurable_fst.prodMk (addNeg.measurable.comp measurable_snd)
      measurable_invFun := measurable_fst.prodMk (addNeg.symm.measurable.comp measurable_snd) }
  have hH₁_pair : ∀ᵐ x ∂J_tilt, H₁ (shiftEquiv p U g x) = pairAddNeg (H₀m x) := by
    filter_upwards [hAC_tj.ae_le hH₀_ae] with x hx
    change (τ (addNeg x.1), (addNeg x.1).absolute (τ (addNeg x.1))) = (H₀m x |>.1, addNeg (H₀m x).2)
    rw [← hx]
    change (τ (addNeg x.1), (addNeg x.1).absolute (τ (addNeg x.1))) = (τ₀ x.1, addNeg (x.1.absolute (τ₀ x.1)))
    rw [addIndex_absolute]
  have hH₁_aem : AEMeasurable H₁ J' := by
    refine (pairAddNeg.measurable.comp (hH₀m.comp (shiftEquiv p U g).symm.measurable)).aemeasurable.congr ?_
    refine ae_map_equiv (shiftEquiv p U g) ?_
    filter_upwards [hH₁_pair] with x hx
    rw [(shiftEquiv p U g).symm_apply_apply]
    exact hx.symm
  let fB : ℝ × PlaneRay → Fld U := fun z => kernelMean U K_t (pairAddNeg.symm z) - regular U (p.r • g)
  have hfB : Measurable fB :=
    (measurable_sub_fld _).comp ((measurable_kernelMean U K_t).comp pairAddNeg.symm.measurable)
  have hM₁_eq_fB : ∀ᵐ y ∂J', M₁ y = fB (H₁ y) := by
    refine ae_map_equiv (shiftEquiv p U g) ?_
    filter_upwards [hH₁_pair] with x hx
    dsimp only [M₁, M_t_meas, fB]
    rw [(shiftEquiv p U g).symm_apply_apply, hx, pairAddNeg.symm_apply_apply]
  have hM₁_known : ∀ B : Set (Fld U), MeasurableSet B → Known J' (readSigma J' H₁) (M₁ ⁻¹' B) := by
    intro B hB
    refine ⟨M₁ ⁻¹' B, MeasurableSpace.measurableSet_generateFrom ⟨hM₁_m hB,
      H₁ ⁻¹' (fB ⁻¹' B), MeasurableSpace.measurableSet_comap.2 ⟨_, hfB hB, rfl⟩, ?_⟩,
      ae_of_all _ fun _ => Iff.rfl⟩
    filter_upwards [hM₁_eq_fB] with y hy
    change M₁ y ∈ B ↔ fB (H₁ y) ∈ B
    rw [hy]
  -- Push the Markov kernel `K_t` along `pairAddNeg` and `· - regular U (p.r • g)`.
  let K₁ : Kernel (ℝ × PlaneRay) (Fld U) :=
    (K_t.comap pairAddNeg.symm pairAddNeg.symm.measurable).map (fun h => h - regular U (p.r • g))
  haveI : IsMarkovKernel K₁ := inferInstance
  have hGiven_1 : Given J' H₁ Prod.snd K₁ := by
    refine ⟨hH₁_aem, measurable_snd.aemeasurable, K₁.measurable.aemeasurable,
      ae_of_all _ fun _ => inferInstance, fun S B hS hB => ?_⟩
    have hpreS : ∀ᵐ x ∂J_tilt, H₁ (shiftEquiv p U g x) ∈ S ↔ H₀m x ∈ pairAddNeg ⁻¹' S :=
      hH₁_pair.mono fun x hx => by rw [hx]; rfl
    have hLHS : J' {y | H₁ y ∈ S ∧ y.2 ∈ B} =
        J_tilt {x | H₀m x ∈ pairAddNeg ⁻¹' S ∧ x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B} := by
      have hmeas_evt : MeasurableSet {x : ExitPair U | H₀m x ∈ pairAddNeg ⁻¹' S ∧
          x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B} :=
        (hH₀m (pairAddNeg.measurable hS)).inter (measurable_snd (measurable_sub_fld _ hB))
      have hmap_eq : J' = J_tilt.map (shiftEquiv p U g) := rfl
      -- Use `measure_congr` after rewriting `H₁` via `hH₁_aem`!
      have hcongr : ({y : ExitPair U | H₁ y ∈ S ∧ y.2 ∈ B} : Set (ExitPair U)) =ᵐ[J']
          (shiftEquiv p U g).symm ⁻¹' {x : ExitPair U | H₀m x ∈ pairAddNeg ⁻¹' S ∧
            x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B} := by
        refine ae_map_equiv (shiftEquiv p U g) ?_
        filter_upwards [hpreS] with x hx
        simp only [mem_setOf_eq, mem_preimage, (shiftEquiv p U g).symm_apply_apply]
        change (H₁ (shiftEquiv p U g x) ∈ S ∧ x.2 - regular U (p.r • g) ∈ B) ↔
          (H₀m x ∈ pairAddNeg ⁻¹' S ∧ x.2 - regular U (p.r • g) ∈ B)
        rw [hx]
      rw [measure_congr hcongr, hmap_eq, Measure.map_apply (shiftEquiv p U g).measurable
        ((shiftEquiv p U g).symm.measurable hmeas_evt)]
      have hpre : (shiftEquiv p U g) ⁻¹' ((shiftEquiv p U g).symm ⁻¹'
          {x : ExitPair U | H₀m x ∈ pairAddNeg ⁻¹' S ∧ x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B}) =
          {x : ExitPair U | H₀m x ∈ pairAddNeg ⁻¹' S ∧ x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B} := by
        ext x; simp
      rw [hpre]
    rw [hLHS, hGiven_t.2.2.2.2 (pairAddNeg ⁻¹' S) ((fun h => h - regular U (p.r • g)) ⁻¹' B)
      (pairAddNeg.measurable hS) (measurable_sub_fld _ hB)]
    -- Rewrite RHS by changing variables along `shiftEquiv p U g`.
    have hRHS_congr : (H₁ ⁻¹' S : Set (ExitPair U)) =ᵐ[J']
        (shiftEquiv p U g).symm ⁻¹' (H₀m ⁻¹' (pairAddNeg ⁻¹' S)) := by
      refine ae_map_equiv (shiftEquiv p U g) ?_
      filter_upwards [hpreS] with x hx
      simp only [mem_preimage, (shiftEquiv p U g).symm_apply_apply]
      exact hx
    rw [setLIntegral_congr hRHS_congr]
    have hf_ae : (fun y : ExitPair U => K₁ (H₁ y) B) =ᵐ[J']
        fun y => K₁ (pairAddNeg (H₀m ((shiftEquiv p U g).symm y))) B := by
      refine ae_map_equiv (shiftEquiv p U g) ?_
      filter_upwards [hH₁_pair] with x hx
      rw [(shiftEquiv p U g).symm_apply_apply, hx]
    rw [setLIntegral_congr_fun_ae ((shiftEquiv p U g).symm.measurable (hH₀m (pairAddNeg.measurable hS)))
      (hf_ae.mono fun y hy _ => hy)]
    rw [show J' = J_tilt.map (shiftEquiv p U g) from rfl,
      setLIntegral_map ((shiftEquiv p U g).symm.measurable (hH₀m (pairAddNeg.measurable hS)))
        ((Kernel.measurable_coe K₁ hB).comp (pairAddNeg.measurable.comp (hH₀m.comp (shiftEquiv p U g).symm.measurable)))
        (shiftEquiv p U g).measurable]
    have hpreS' : (shiftEquiv p U g) ⁻¹' ((shiftEquiv p U g).symm ⁻¹' (H₀m ⁻¹' (pairAddNeg ⁻¹' S))) =
        H₀m ⁻¹' (pairAddNeg ⁻¹' S) := by ext x; simp
    rw [hpreS']
    refine setLIntegral_congr_fun (hH₀m (pairAddNeg.measurable hS)) fun x _ => ?_
    simp only [K₁, (shiftEquiv p U g).symm_apply_apply, Kernel.map_apply _ (measurable_sub_fld _),
      Kernel.comap_apply, pairAddNeg.symm_apply_apply, Measure.map_apply (measurable_sub_fld _) hB]
  refine ⟨M₁, hM₁_gnd, hM₁_m.aemeasurable, hM₁_known, fun φ => ?_⟩
  have hce := condExp_readSigma_given_ae hGiven_1
    (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ))
    (fun _ => (norm_cis _).le)
  refine hce.trans ?_
  refine ae_map_equiv (shiftEquiv p U g) ?_
  filter_upwards [hH₁_pair, hKt_eq_L, hAC_tj.ae_le hL_raw_mass, hMt_eq,
    hAC_tj.ae_le hTrace_sub] with x hx hKeq ⟨_, _, ν, hν, hZ, hLeq⟩ hMt ⟨hKcl, _, _, _⟩
  letI := hν
  change (∫ h, cis (h φ) ∂K₁ (H₁ (shiftEquiv p U g x))) =
    charGaussian (M₁ (shiftEquiv p U g x) φ) (greenCov (points U \ (x.1.addIndex (-1)).trace (τ (x.1.addIndex (-1)))) φ φ)
  rw [hx]
  have hK1_eq : K₁ (pairAddNeg (H₀m x)) = ν.map (fun h => h + M₁ (shiftEquiv p U g x)) := by
    simp only [K₁, Kernel.map_apply _ (measurable_sub_fld _), Kernel.comap_apply,
      pairAddNeg.symm_apply_apply, hKeq, hLeq, Measure.map_map (measurable_sub_fld _) (measurable_add_fld _)]
    congr 1; funext h
    dsimp only [M₁, M_t_meas]
    rw [(shiftEquiv p U g).symm_apply_apply, hMt]
    abel
  rw [hK1_eq]
  have hν_char : ∀ ψ : Test U, (∫ T, cis (T ψ) ∂ν) =
      charGaussian 0 (greenCov (points (win (points U \ x.1.trace (τ₀ x.1)))) ψ ψ) := by
    intro ψ
    have hψ := hZ.gaussian.hasGaussianLaw_eval ψ
    have hi := integral_exp_I_mul_of_hasGaussianLaw hψ (hZ.centered ψ)
    rw [← covariance_self hψ.aemeasurable, hZ.covariance_eq'] at hi
    have he : (fun T : Fld U => cis (T ψ)) = fun T => cexp (I * (T ψ : ℂ)) := by
      funext T; unfold cis; rw [mul_comm]
    change (∫ T : Fld U, cexp (I * (T ψ : ℂ)) ∂ν) = _ at hi
    rw [he, hi]; unfold charGaussian; rw [Complex.ofReal_exp]; congr 1; push_cast; dsimp [points]; ring
  rw [ambient_shift_char hν_char (M₁ (shiftEquiv p U g x)) φ,
    show points (win (points U \ x.1.trace (τ₀ x.1))) = points U \ x.1.trace (τ₀ x.1) from
      (U.isOpen.sdiff hKcl).interior_eq]
  rfl

/-- **Cameron–Martin shift-tilt invariance (`J' = J`).**
Under `ExitUniquePremise`, tilting `J = exitJoint p m V U` by `plateDensity m g p.r` and
applying `(e, h) ↦ (e.addIndex (-1), h - regular U (p.r • g))` leaves `J` strictly invariant. -/
theorem shift_tilt_eq {p : Seed} (hp : p.good) {U V O : Window} {m g : ℂ → ℝ}
    (hu : properData U m) (hV : exitWindow V U) (hVO : insideCompactly V O)
    (hg : plateau (closure (points O)) U g 1) (hUniq : ExitUniquePremise p U m) :
    let J := exitJoint p m V U
    ((J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2))).map
      (shiftEquiv p U g)) = J :=
  exitJoint_unique_of_premise hUniq hV
    (exitPrescription_shift_tilt hp hu hV hVO hg (exitJoint_spec_of_premise hUniq hV))

end IGBlueprint.Lib.N26_1
