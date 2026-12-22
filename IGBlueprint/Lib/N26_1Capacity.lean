import IGBlueprint.Capacity
import IGBlueprint.Lib.N22_1AmbientLaplacian
import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N39_1
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N21_2KernelMean
import LQGMetric.Papers.MQ.ZBCM

/-!
# Node 26.1, Stage 1: Plateau Projections, `plateQ = capacity`, and Positivity

Pure Dirichlet Hilbert-space and capacity layer (no `n22_1` premise):
* `plateProj_apply`: `plateProj U K g φ = greenCov (points U \ K) (negLap g) φ`
* `plateU_indep_plateau`: `plateU U K g` depends only on `K`, not on the choice of plateau `g`
* `plateU_negLap_eq_plateQ`: `plateU U K g (asTest U (negLap g)) = plateQ U K g`
* `plateQ_eq_capacity`: `plateQ U K g = capacity U K` via orthogonal projection in
  `gradClosure U (zeroSpace U)` onto `range (inclEnergy hAU)`
* `capacity_mono`: monotonicity of `capacity U K` in `K`
* `capacity_pos_of_geometricTo`: `0 < capacity U (e.trace s)` for any `e.geometricTo s`
  contained in a Greenian window `U` with `0 ∈ points U`
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Set Filter Topology MeasureTheory Metric TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace Classical ContDiff

namespace IGBlueprint.Lib.N26_1

open IGBlueprint IGBlueprint.Lib N22_1 N25_2 N30_2AmbientCov N30_2EnergyDistribution
  N30_2LocalEnergySpace QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
  LQGMetric.MarkovHarm

/-! ### Smooth plateaux and their Laplacian test functions -/

theorem tsupport_sub_union (f g : ℂ → ℝ) :
    tsupport (fun z => f z - g z) ⊆ tsupport f ∪ tsupport g :=
  (closure_mono (Function.support_sub f g)).trans closure_union.subset

theorem plateau_mem_zeroSpace {K : Set ℂ} {U : Window} {g : ℂ → ℝ} (hg : plateau K U g 1) :
    g ∈ zeroSpace (points U) :=
  ⟨hg.1, hg.2.1, hg.2.2.1⟩

/-- A smooth plateau viewed as an element of `zsSub U`. -/
def plateauZS {K : Set ℂ} {U : Window} {g : ℂ → ℝ} (hg : plateau K U g 1) : zsSub U :=
  ⟨g, plateau_mem_zeroSpace hg⟩

theorem cmTestOn_eq_negLap {U : Window} (f : zsSub U) :
    (cmTestOn f : ℂ → ℝ) = negLap f.1 := by
  funext z
  rw [cmTestOn_apply, cmTest_apply, N2_2Integrand.negLap_eq (f.2.1.of_le (by simp))]
  rfl

theorem asTest_negLap_eq_cmTestOn {U : Window} (f : zsSub U) :
    asTest U (negLap f.1) = cmTestOn f := by
  have hex : ∃ φ : Test U, ∀ z, φ z = negLap f.1 z :=
    ⟨cmTestOn f, fun z => congrFun (cmTestOn_eq_negLap f) z⟩
  have hspec : ∀ z, asTest U (negLap f.1) z = negLap f.1 z :=
    Classical.epsilon_spec hex
  ext z
  rw [hspec, ← cmTestOn_eq_negLap f]

theorem negLap_plateau_zero_near {K : Set ℂ} {U : Window} {g : ℂ → ℝ} (hg : plateau K U g 1) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, negLap g z = 0 := by
  obtain ⟨_, _, _, V, hV, hKV, hone⟩ := hg
  refine ⟨V, hV, hKV, fun z hz => ?_⟩
  have hEq : g =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (hV.mem_nhds hz) fun w hw => hone hw
  have hh : InnerProductSpace.HarmonicAt g z :=
    (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (InnerProductSpace.harmonicAt_const 1)
  rw [N22_1.negLap_eq_at hh.1, hh.2.eq_of_nhds]
  simp

theorem tsupport_negLap_plateau_subset {K : Set ℂ} {U : Window} {g : ℂ → ℝ}
    (hg : plateau K U g 1) :
    tsupport (negLap g) ⊆ points U \ K := by
  obtain ⟨V, hV, hKV, hzero⟩ := negLap_plateau_zero_near hg
  have hcm : tsupport (negLap g) ⊆ points U := by
    have h := (cmTestOn (plateauZS hg)).tsupport_subset
    rw [cmTestOn_eq_negLap (plateauZS hg)] at h
    exact h
  intro z hz
  refine ⟨hcm hz, fun hzK => ?_⟩
  obtain ⟨w, hwV, hwS⟩ := mem_closure_iff_nhds.1 hz V (hV.mem_nhds (hKV hzK))
  exact hwS (hzero w hwV)

/-! ### Green's identity in `gradClosure U (zeroSpace U)` -/

theorem inner_gradLin_eq_integral_negLap {U : Window} (hUne : (points U).Nonempty)
    (hU : ZBAdmissible U) (f g : zsSub U) :
    ⟪gradLin U g, gradLin U f⟫ = ∫ z, f.1 z * negLap g.1 z := by
  have hpos := exists_pos_energy_zeroSpace_m7d U.isOpen hUne
  change ⟪gradFeat U g.1, gradFeat U f.1⟫ = _
  rw [← LQGMetric.MQ.zbRiesz_cmTestOn_mq hU g, inner_zbRiesz_gradFeat hU hpos (cmTestOn g) f.2,
    cmTestOn_eq_negLap g]

theorem integral_mul_negLap_self {U : Window} (hUne : (points U).Nonempty)
    (hU : ZBAdmissible U) (g : zsSub U) :
    ∫ z, g.1 z * negLap g.1 z = energy (points U) g.1 := by
  rw [← inner_gradLin_eq_integral_negLap hUne hU g g, real_inner_self_eq_norm_sq, norm_gradLin_sq]
  rfl

/-! ### Exact formula for `plateProj` and `plateU` -/

theorem plateProj_apply {U : Window} (hG : Greenian U) {K : Set ℂ} (hK : IsClosed K)
    {g : ℂ → ℝ} (hg : plateau K U g 1) (φ : Test U) :
    plateProj U K g φ = greenCov (points U \ K) (negLap g) φ := by
  let A : Window := ⟨points U \ K, U.isOpen.sdiff hK⟩
  have hAU : A ≤ U := sdiff_subset
  let ψ : Test U := cmTestOn (plateauZS hg)
  have hψ : (ψ : ℂ → ℝ) = negLap g := cmTestOn_eq_negLap (plateauZS hg)
  have hex : ∃ v : Fld U, ∀ χ : Test U, v χ = greenCov (points U \ K) (negLap g) χ := by
    refine ⟨ambientCovDist hG.1 hG.2 hAU ψ, fun χ => ?_⟩
    rw [ambientCovDist_apply hG.1 hG.2 hAU ψ χ, hψ]
    rfl
  exact Classical.epsilon_spec hex φ

theorem plateProj_sub_of_zsSub {U : Window} (hG : Greenian U) {K : Set ℂ} (hK : IsClosed K)
    {g₁ g₂ : ℂ → ℝ} (hg₁ : plateau K U g₁ 1) (hg₂ : plateau K U g₂ 1) :
    plateU U K g₁ = plateU U K g₂ := by
  let A : Window := ⟨points U \ K, U.isOpen.sdiff hK⟩
  have hAU : A ≤ U := sdiff_subset
  have hg₁' := hg₁
  have hg₂' := hg₂
  obtain ⟨h₁s, h₁c, h₁U, V₁, hV₁, hKV₁, hone₁⟩ := hg₁'
  obtain ⟨h₂s, h₂c, h₂U, V₂, hV₂, hKV₂, hone₂⟩ := hg₂'
  have hdiff_zs : (fun z => g₁ z - g₂ z) ∈ zeroSpace (points A) := by
    refine ⟨h₁s.sub h₂s, h₁c.sub h₂c, ?_⟩
    intro z hz
    refine ⟨((tsupport_sub_union _ _).trans (union_subset h₁U h₂U)) hz, fun hzK => ?_⟩
    obtain ⟨w, hw, hws⟩ := mem_closure_iff_nhds.1 hz (V₁ ∩ V₂)
      ((hV₁.inter hV₂).mem_nhds ⟨hKV₁ hzK, hKV₂ hzK⟩)
    exact hws (by simp only [hone₁ hw.1, hone₂ hw.2, sub_self])
  let f : zsSub A := ⟨fun z => g₁ z - g₂ z, hdiff_zs⟩
  have hloc₁ : LocallyIntegrableOn g₁ (points U) :=
    h₁s.continuous.locallyIntegrable.locallyIntegrableOn _
  have hloc₂ : LocallyIntegrableOn g₂ (points U) :=
    h₂s.continuous.locallyIntegrable.locallyIntegrableOn _
  have hneg : ((cmTestOn (plateauZS hg₁) - cmTestOn (plateauZS hg₂) : Test U) : ℂ → ℝ) =
      negLap f.1 := by
    funext z
    change cmTestOn (plateauZS hg₁) z - cmTestOn (plateauZS hg₂) z = negLap f.1 z
    rw [congrFun (cmTestOn_eq_negLap (plateauZS hg₁)) z,
      congrFun (cmTestOn_eq_negLap (plateauZS hg₂)) z]
    have ha₁ : ContDiffAt ℝ 2 g₁ z := (h₁s.of_le (by simp)).contDiffAt
    have ha₂ : ContDiffAt ℝ 2 g₂ z := (h₂s.of_le (by simp)).contDiffAt
    change negLap g₁ z - negLap g₂ z = negLap (fun w => g₁ w - g₂ w) z
    rw [N22_1.negLap_eq_at ha₁, N22_1.negLap_eq_at ha₂, N22_1.negLap_eq_at (ha₁.sub ha₂)]
    change -(2 * π)⁻¹ * Laplacian.laplacian g₁ z - -(2 * π)⁻¹ * Laplacian.laplacian g₂ z =
      -(2 * π)⁻¹ * Laplacian.laplacian (g₁ - g₂) z
    rw [ha₁.laplacian_sub ha₂]
    ring
  ext φ
  show regular U g₁ φ - plateProj U K g₁ φ = regular U g₂ φ - plateProj U K g₂ φ
  rw [regular_apply hloc₁, regular_apply hloc₂,
    plateProj_apply hG hK hg₁ φ, plateProj_apply hG hK hg₂ φ]
  have hcov : greenCov (points A) (negLap g₁) φ - greenCov (points A) (negLap g₂) φ =
      ∫ z, f.1 z * φ z := by
    have hc1 := ambientCov_sub hG.2 hAU (cmTestOn (plateauZS hg₁)) (cmTestOn (plateauZS hg₂)) φ
    rw [cmTestOn_eq_negLap (plateauZS hg₁), cmTestOn_eq_negLap (plateauZS hg₂)] at hc1
    change greenCov (points A) (negLap g₁ - negLap g₂) φ =
      greenCov (points A) (negLap g₁) φ - greenCov (points A) (negLap g₂) φ at hc1
    have e : negLap g₁ - negLap g₂ = negLap f.1 := by
      rw [← hneg]
      show _ = fun z => cmTestOn (plateauZS hg₁) z - cmTestOn (plateauZS hg₂) z
      rw [cmTestOn_eq_negLap, cmTestOn_eq_negLap]
      rfl
    rw [← hc1, e, ambient_green_laplacian hG.2 hAU f φ]
  have hint : (∫ z, g₁ z * φ z) - (∫ z, g₂ z * φ z) = ∫ z, f.1 z * φ z := by
    have i1 : Integrable (fun z => g₁ z * φ z) :=
      (h₁s.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have i2 : Integrable (fun z => g₂ z * φ z) :=
      (h₂s.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    rw [← integral_sub i1 i2]
    congr 1; funext z; dsimp [f]; ring
  change (∫ z, g₁ z * φ z) - greenCov (points A) (negLap g₁) φ =
    (∫ z, g₂ z * φ z) - greenCov (points A) (negLap g₂) φ
  linarith

theorem plateU_negLap_eq_plateQ {U : Window} (hG : Greenian U) {K : Set ℂ} (hK : IsClosed K)
    {g : ℂ → ℝ} (hg : plateau K U g 1) :
    plateU U K g (asTest U (negLap g)) = plateQ U K g := by
  have hloc : LocallyIntegrableOn g (points U) :=
    hg.1.continuous.locallyIntegrable.locallyIntegrableOn _
  change regular U g (asTest U (negLap g)) - plateProj U K g (asTest U (negLap g)) =
    energy (points U) g - plateVar U K g
  have h1 : asTest U (negLap g) = cmTestOn (plateauZS hg) :=
    asTest_negLap_eq_cmTestOn (plateauZS hg)
  have h2 : (cmTestOn (plateauZS hg) : ℂ → ℝ) = negLap g := cmTestOn_eq_negLap (plateauZS hg)
  have h3 : ∫ z, g z * negLap g z = energy (points U) g :=
    integral_mul_negLap_self hG.1 hG.2 (plateauZS hg)
  rw [regular_apply hloc, plateProj_apply hG hK hg, h1, h2, h3]
  rfl

/-! ### Orthogonal projection in `gradClosure` and `plateQ = capacity` -/

/-- The orthogonal projection characterization: `plateQ U K g = capacity U K`. -/
theorem plateQ_eq_capacity {U : Window} (hG : Greenian U) {K : Set ℂ} (hK : IsClosed K)
    {g : ℂ → ℝ} (hg : plateau K U g 1) :
    plateQ U K g = capacity U K := by
  let A : Window := ⟨points U \ K, U.isOpen.sdiff hK⟩
  have hAU : A ≤ U := sdiff_subset
  let gzs : zsSub U := plateauZS hg
  let ψ : Test U := cmTestOn gzs
  have hψ : (ψ : ℂ → ℝ) = negLap g := cmTestOn_eq_negLap gzs
  let x : gradClosure U (zeroSpace U) := gradLin U gzs
  let v : gradClosure A (zeroSpace A) := ⟨ambientRiesz A ψ, ambientRiesz_mem A ψ⟩
  let w : gradClosure U (zeroSpace U) := inclEnergy hAU v
  -- Step 1: `x - w` is orthogonal to `range (inclEnergy hAU)`.
  have horth : ∀ u : gradClosure A (zeroSpace A), ⟪x - w, inclEnergy hAU u⟫ = 0 := by
    intro u
    refine (denseRange_gradLin A).induction_on u ?_ (fun f => ?_)
    · exact isClosed_eq (continuous_const.inner (inclEnergy hAU).continuous) continuous_const
    · rw [inner_sub_left]
      have h1 : ⟪w, inclEnergy hAU (gradLin A f)⟫ = ⟪v, gradLin A f⟫ :=
        (inclEnergy hAU).inner_map_map v (gradLin A f)
      have h2 : ⟪v, gradLin A f⟫ = ∫ z, f.1 z * negLap g z := by
        by_cases hp : ∃ h ∈ zeroSpace (points A), 0 < dirichletEnergyOn (points A) h
        · change ⟪ambientRiesz A ψ, gradFeat A f.1⟫ = _
          rw [inner_ambientRiesz_gradFeat hG.2 hAU hp ψ f.2, hψ]
        · have hf0 : f.1 = 0 := by
            have hv0 : gradLin A f = 0 :=
              Subtype.ext (eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp (gradLin A f).2)
            have hEn : dirichletEnergyOn (points A) f.1 = 0 := by
              have h := norm_gradLin_sq f
              rw [hv0, norm_zero, zero_pow (by norm_num)] at h
              exact h.symm
            funext z
            by_cases hz : z ∈ (A : Set ℂ)
            · exact zeroSpace_eq_zero_of_energy_zero A.isOpen f.2.1 f.2.2.1 f.2.2.2 hEn z hz
            · exact image_eq_zero_of_notMem_tsupport (fun h => hz (f.2.2.2 h))
          change ⟪(v.1 : GradSpace A), gradFeat A f.1⟫ = _
          rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp v.2]
          rw [inner_zero_left, hf0]; simp
      have h3 : ⟪x, inclEnergy hAU (gradLin A f)⟫ = ∫ z, f.1 z * negLap g z := by
        rw [inclEnergy_gradLin]
        exact inner_gradLin_eq_integral_negLap hG.1 hG.2 (inclEnergyTest hAU f) gzs
      rw [h1, h2, h3, sub_self]
  -- Step 2: `‖x - w‖^2 = plateQ U K g`.
  have hnorm_w : ‖w‖ ^ 2 = plateVar U K g := by
    rw [show w = inclEnergy hAU v from rfl, (inclEnergy hAU).norm_map, ← real_inner_self_eq_norm_sq]
    change ⟪ambientRiesz A ψ, ambientRiesz A ψ⟫ = zeroGFFTestCov (points A) (negLap g) (negLap g)
    rw [← ambient_cov_eq_inner hG.2 hAU ψ ψ, hψ]
    rfl
  have hnorm_x : ‖x‖ ^ 2 = energy (points U) g := norm_gradLin_sq gzs
  have hpyth_w : ‖x - w‖ ^ 2 = plateQ U K g := by
    have h1 : ‖x‖ ^ 2 = ‖x - w‖ ^ 2 + ‖w‖ ^ 2 := by
      have hsplit : x = (x - w) + w := (sub_add_cancel x w).symm
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth v, mul_zero, add_zero]
    unfold plateQ
    linarith
  -- Step 3: `plateQ U K g ≤ capacity U K`.
  have hle : plateQ U K g ≤ capacity U K := by
    refine le_csInf ⟨energy (points U) g, g, hg, rfl⟩ ?_
    rintro c ⟨f, hf, rfl⟩
    obtain ⟨hgs, hgc, hgU, Vg, hVg, hKVg, hgone⟩ := hg
    have hf' := hf
    obtain ⟨hfs, hfc, hfU, Vf, hVf, hKVf, hfone⟩ := hf'
    have hsub_zs : (fun z => g z - f z) ∈ zeroSpace (points A) := by
      refine ⟨hgs.sub hfs, hgc.sub hfc, ?_⟩
      intro z hz
      refine ⟨((tsupport_sub_union _ _).trans (union_subset hgU hfU)) hz, fun hzK => ?_⟩
      obtain ⟨w', hw', hws⟩ := mem_closure_iff_nhds.1 hz (Vg ∩ Vf)
        ((hVg.inter hVf).mem_nhds ⟨hKVg hzK, hKVf hzK⟩)
      exact hws (by simp only [hgone hw'.1, hfone hw'.2, sub_self])
    let hzs : zsSub A := ⟨fun z => g z - f z, hsub_zs⟩
    have hf_eq : gradLin U (plateauZS hf) = x - inclEnergy hAU (gradLin A hzs) := by
      rw [inclEnergy_gradLin, ← map_sub]
      congr 1
      ext z
      change f z = g z - (g z - f z)
      ring
    have hsplit : x - inclEnergy hAU (gradLin A hzs) =
        (x - w) + inclEnergy hAU (v - gradLin A hzs) := by
      rw [map_sub]; abel
    have hE : energy (points U) f = ‖x - w‖ ^ 2 + ‖inclEnergy hAU (v - gradLin A hzs)‖ ^ 2 := by
      change dirichletEnergyOn (↑U : Set ℂ) (plateauZS hf).1 = _
      rw [← norm_gradLin_sq (plateauZS hf), hf_eq, hsplit, norm_add_sq_real,
        horth (v - gradLin A hzs), mul_zero, add_zero]
    rw [hE, hpyth_w]
    linarith [sq_nonneg ‖inclEnergy hAU (v - gradLin A hzs)‖]
  -- Step 4: `capacity U K ≤ plateQ U K g`.
  have hge : capacity U K ≤ plateQ U K g := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨h, hh⟩ := Metric.mem_closure_iff.1 ((denseRange_gradLin A) v) (Real.sqrt ε)
      (Real.sqrt_pos.2 hε)
    obtain ⟨hzs, rfl⟩ := hh.1
    have hdist : ‖v - gradLin A hzs‖ < Real.sqrt ε := by
      simpa only [dist_eq_norm] using hh.2
    let f : ℂ → ℝ := fun z => g z - hzs.1 z
    obtain ⟨hgs, hgc, hgU, Vg, hVg, hKVg, hgone⟩ := hg
    have hf_plat : plateau K U f 1 := by
      refine ⟨hgs.sub hzs.2.1, hgc.sub hzs.2.2.1, ?_, ?_⟩
      · exact (tsupport_sub_union _ _).trans (union_subset hgU (hzs.2.2.2.trans hAU))
      · refine ⟨Vg ∩ (tsupport hzs.1)ᶜ, hVg.inter (isClosed_tsupport hzs.1).isOpen_compl, ?_, ?_⟩
        · intro z hzK
          exact ⟨hKVg hzK, fun hz => (hzs.2.2.2 hz).2 hzK⟩
        · intro z hz
          show g z - hzs.1 z = 1
          rw [hgone hz.1, image_eq_zero_of_notMem_tsupport hz.2, sub_zero]
    have hf_eq : gradLin U (plateauZS hf_plat) = x - inclEnergy hAU (gradLin A hzs) := by
      rw [inclEnergy_gradLin, ← map_sub]
      congr 1
    have hsplit : x - inclEnergy hAU (gradLin A hzs) =
        (x - w) + inclEnergy hAU (v - gradLin A hzs) := by
      rw [map_sub]; abel
    have hE : energy (points U) f = plateQ U K g + ‖v - gradLin A hzs‖ ^ 2 := by
      change dirichletEnergyOn (↑U : Set ℂ) (plateauZS hf_plat).1 = _
      rw [← norm_gradLin_sq (plateauZS hf_plat), hf_eq, hsplit, norm_add_sq_real,
        horth (v - gradLin A hzs), mul_zero, add_zero, hpyth_w, (inclEnergy hAU).norm_map]
    have hcap : capacity U K ≤ energy (points U) f :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact N39_1.energy_nonneg _ _⟩ ⟨f, hf_plat, rfl⟩
    have hsq : ‖v - gradLin A hzs‖ ^ 2 ≤ ε := by
      have := pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
      rwa [Real.sq_sqrt hε.le] at this
    linarith
  exact le_antisymm hle hge

/-! ### Monotonicity and strict positivity of capacity -/

theorem capacity_mono {U : Window} {K₁ K₂ : Set ℂ} (h12 : K₁ ⊆ K₂)
    (hnonempty : ∃ g, plateau K₂ U g 1) :
    capacity U K₁ ≤ capacity U K₂ := by
  refine le_csInf ?_ ?_
  · obtain ⟨g, hg⟩ := hnonempty
    exact ⟨energy (points U) g, g, hg, rfl⟩
  · rintro c ⟨g, hg, rfl⟩
    have hg₁ : plateau K₁ U g 1 :=
      ⟨hg.1, hg.2.1, hg.2.2.1, by obtain ⟨V, hV, hKV, hone⟩ := hg.2.2.2; exact ⟨V, hV, h12.trans hKV, hone⟩⟩
    exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact N39_1.energy_nonneg _ _⟩ ⟨g, hg₁, rfl⟩

/-- Any nontrivial continuum in a Greenian window containing `0` that crosses every circle
`‖z‖ = ρ` for `ρ ∈ (r₀, 2r₀)` inside `U` and admits a plateau has strictly positive capacity. -/
theorem capacity_pos_of_annulus_crossing {U : Window} (hG : Greenian U) {K : Set ℂ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : closedBall (0 : ℂ) (2 * r₀) ⊆ points U)
    (hcross : ∀ ρ ∈ Ioo r₀ (2 * r₀), ∃ z ∈ K, ‖z‖ = ρ)
    (hnonempty : ∃ g, plateau K U g 1) :
    0 < capacity U K := by
  -- Construct a smooth nonnegative bump `φ : Test U` supported inside the annulus `Ioo r₀ (2r₀)`
  -- with strictly positive integral.
  let c₀ : ℂ := ((3 * r₀ / 2 : ℝ) : ℂ)
  let δ : ℝ := r₀ / 4
  have hδ : 0 < δ := by positivity
  let b : ContDiffBump c₀ := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hb_ann : tsupport (b : ℂ → ℝ) ⊆ {z : ℂ | ‖z - 0‖ ∈ Ioo r₀ (2 * r₀)} := by
    intro z hz
    have hmem : z ∈ closedBall c₀ δ := by
      rw [b.tsupport_eq] at hz; exact hz
    rw [mem_closedBall, dist_eq_norm] at hmem
    have hc0 : ‖c₀‖ = 3 * r₀ / 2 := by
      simp only [c₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * r₀ / 2)]
    simp only [sub_zero, mem_setOf_eq, mem_Ioo]
    have hlo : ‖c₀‖ - ‖z - c₀‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le c₀ z
      rw [norm_sub_rev] at this
      linarith
    have hhi : ‖z‖ ≤ ‖c₀‖ + ‖z - c₀‖ := by
      calc ‖z‖ = ‖c₀ + (z - c₀)‖ := by ring_nf
        _ ≤ ‖c₀‖ + ‖z - c₀‖ := norm_add_le _ _
    have hδr : δ = r₀ / 4 := rfl
    constructor <;> linarith
  have hb_U : tsupport (b : ℂ → ℝ) ⊆ points U :=
    hb_ann.trans fun z hz => hball (by simpa [mem_closedBall, dist_zero_right] using hz.2.le)
  let φ : Test U := ⟨b, b.contDiff, b.hasCompactSupport, hb_U⟩
  have hφ_nonneg : ∀ z, 0 ≤ φ z := fun z => b.nonneg
  have hφ_pos : 0 < ∫ z, φ z := by
    have hint : Integrable (φ : ℂ → ℝ) :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hball_pos : 0 < ∫ z in ball c₀ (δ / 2), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨isOpen_ball.measure_pos volume (nonempty_ball.2 (by positivity)), measure_ball_lt_top⟩
    refine hball_pos.trans_le ?_
    calc ∫ z in ball c₀ (δ / 2), (1 : ℝ)
        = ∫ z in ball c₀ (δ / 2), φ z :=
          setIntegral_congr_fun measurableSet_ball fun z hz =>
            (b.one_of_mem_closedBall (ball_subset_closedBall hz)).symm
      _ ≤ ∫ z, φ z :=
          setIntegral_le_integral hint (Eventually.of_forall hφ_nonneg)
  let I : ℝ := ∫ z, φ z
  let S : Set ℂ := {z : ℂ | ‖z - 0‖ ∈ Ioo r₀ (2 * r₀)}
  have hS_U : S ⊆ points U := fun z hz =>
    hball (by simpa [mem_closedBall, dist_zero_right] using hz.2.le)
  let Mφ : ℝ := ∫ z in S, (φ z) ^ 2
  have hMφ_nonneg : 0 ≤ Mφ := integral_nonneg fun _ => sq_nonneg _
  let C_cov : ℝ := greenCov (points U) φ φ
  have hC_cov_nonneg : 0 ≤ C_cov := by
    change 0 ≤ zeroGFFTestCov U φ φ
    rw [zeroGFFTestCov_eq_inner hG.2]
    exact real_inner_self_nonneg
  let C_poinc : ℝ := 8 * π ^ 3 * (2 * r₀) ^ 2
  have hC_poinc_pos : 0 < C_poinc := by positivity
  let C_tot : ℝ := 2 * C_cov + 2 * Mφ * C_poinc + 1
  have hC_tot_pos : 0 < C_tot := by positivity
  -- Uniform lower bound `I^2 / C_tot ≤ energy (points U) g` for every plateau competitor `g`.
  have hlower : ∀ g, plateau K U g 1 → I ^ 2 / C_tot ≤ energy (points U) g := by
    intro g hg
    have hE_nonneg : 0 ≤ energy (points U) g := N39_1.energy_nonneg _ _
    -- Bound `(∫ g * φ)^2 ≤ C_cov * energy U g` via `zbRiesz`.
    have h1 : (∫ z, g z * φ z) ^ 2 ≤ C_cov * energy (points U) g := by
      have hpos := exists_pos_energy_zeroSpace_m7d U.isOpen hG.1
      have hinner : ⟪zbRiesz U φ, gradFeat U g⟫ = ∫ z, g z * φ z :=
        inner_zbRiesz_gradFeat hG.2 hpos φ (plateau_mem_zeroSpace hg)
      have hcs' : |⟪zbRiesz U φ, gradFeat U g⟫| ≤ ‖zbRiesz U φ‖ * ‖gradFeat U g‖ :=
        abs_real_inner_le_norm _ _
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs' 2
      rw [sq_abs, hinner, mul_pow, ← real_inner_self_eq_norm_sq, ← zeroGFFTestCov_eq_inner hG.2,
        norm_gradFeat_sq ((isDNSpace_zeroSpace U).smooth _ (plateau_mem_zeroSpace hg))
          ((isDNSpace_zeroSpace U).energy _ (plateau_mem_zeroSpace hg))] at hsq
      exact hsq
    -- Bound `∫_S (1 - g)^2 ≤ C_poinc * energy U g` via `N39_1.annulus_poincare`.
    have hintS : ∀ f : ℂ → ℝ, Continuous f → IntegrableOn f S := fun f hf =>
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * r₀))).mono_set
        fun z hz => by simpa [mem_closedBall, dist_zero_right] using hz.2.le
    have h2 : ∫ z in S, (1 - g z) ^ 2 ≤ C_poinc * energy (points U) g := by
      have hg' := hg
      obtain ⟨hgs, _, _, V₀, _, hKV₀, hone⟩ := hg'
      have hzero : ∀ ρ ∈ Ioo r₀ (2 * r₀), ∃ z, ‖z - 0‖ = ρ ∧ (fun w => 1 - g w) z = 0 := by
        intro ρ hρ
        obtain ⟨z, hzK, hzρ⟩ := hcross ρ hρ
        exact ⟨z, by simpa using hzρ, by simp [hone (hKV₀ hzK)]⟩
      have hp := N39_1.annulus_poincare (contDiff_const.sub hgs) 0 hr₀.le hzero
      have hderiv : ∀ z, ‖fderiv ℝ (fun w => 1 - g w) z‖ = ‖fderiv ℝ g z‖ := fun z => by
        rw [fderiv_const_sub, norm_neg]
      simp only [hderiv] at hp
      have hc1 : ENNReal.ofReal (∫ z in S, (1 - g z) ^ 2) =
          ∫⁻ z in S, ENNReal.ofReal ((1 - g z) ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal (hintS _ ((continuous_const.sub hgs.continuous).pow 2))
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hc2 : ENNReal.ofReal (∫ z in S, ‖fderiv ℝ g z‖ ^ 2) =
          ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ g z‖ ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal
          (hintS _ ((hgs.continuous_fderiv (by simp)).norm.pow 2))
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hle_S : ∫ z in S, (1 - g z) ^ 2 ≤
          4 * π ^ 2 * (2 * r₀) ^ 2 * ∫ z in S, ‖fderiv ℝ g z‖ ^ 2 := by
        rw [← hc1, ← hc2, ← ENNReal.ofReal_mul (by positivity)] at hp
        exact (ENNReal.ofReal_le_ofReal_iff (by
          exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))).1 hp
      have hS_energy : ∫ z in S, ‖fderiv ℝ g z‖ ^ 2 ≤ 2 * π * energy (points U) g := by
        rw [N39_1.energy_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul]
        have hintU : IntegrableOn (fun z => ‖fderiv ℝ g z‖ ^ 2) (points U) := by
          have hcomp : HasCompactSupport (fun z => ‖fderiv ℝ g z‖ ^ 2) := by
            exact (hg.2.1.fderiv ℝ).comp_left
              (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
          exact ((hg.1.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
            hcomp |>.integrableOn
        exact setIntegral_mono_set hintU (Eventually.of_forall fun _ => sq_nonneg _)
          hS_U.eventuallyLE
      calc ∫ z in S, (1 - g z) ^ 2
          ≤ 4 * π ^ 2 * (2 * r₀) ^ 2 * ∫ z in S, ‖fderiv ℝ g z‖ ^ 2 := hle_S
        _ ≤ 4 * π ^ 2 * (2 * r₀) ^ 2 * (2 * π * energy (points U) g) :=
            mul_le_mul_of_nonneg_left hS_energy (by positivity)
        _ = C_poinc * energy (points U) g := by dsimp [C_poinc]; ring
    -- Elementary Cauchy–Schwarz via nonnegative quadratic discriminant on `S`.
    have h3 : (∫ z, (1 - g z) * φ z) ^ 2 ≤ Mφ * ∫ z in S, (1 - g z) ^ 2 := by
      have hvan : ∀ z ∉ S, (1 - g z) * φ z = 0 := fun z hz => by
        have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hb_ann h)
        simp [hφ0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
      set A := ∫ z in S, (φ z) ^ 2
      set B := ∫ z in S, (1 - g z) * φ z
      set C := ∫ z in S, (1 - g z) ^ 2
      have hA_int : IntegrableOn (fun z => (φ z) ^ 2) S := hintS _ (φ.continuous.pow 2)
      have hB_int : IntegrableOn (fun z => (1 - g z) * φ z) S :=
        hintS _ ((continuous_const.sub hg.1.continuous).mul φ.continuous)
      have hC_int : IntegrableOn (fun z => (1 - g z) ^ 2) S :=
        hintS _ ((continuous_const.sub hg.1.continuous).pow 2)
      have hquad_t : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
        intro t
        have h0 : 0 ≤ ∫ z in S, (t * φ z - (1 - g z)) ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun z => (t * φ z - (1 - g z)) ^ 2) =
            fun z => t ^ 2 * (φ z) ^ 2 - 2 * t * ((1 - g z) * φ z) + (1 - g z) ^ 2 := by
          funext z; ring
        have hAB : IntegrableOn
            (fun z => t ^ 2 * (φ z) ^ 2 - 2 * t * ((1 - g z) * φ z)) S :=
          (hA_int.const_mul (t ^ 2)).sub (hB_int.const_mul (2 * t))
        rw [hexp, integral_add hAB hC_int,
          integral_sub (hA_int.const_mul (t ^ 2)) (hB_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
        exact h0
      have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
      rcases eq_or_lt_of_le hA0 with hAe | hAp
      · have hB0 : B = 0 := by
          by_contra hBn
          have := hquad_t ((C + 1) / (2 * B))
          rw [← hAe, mul_zero, zero_sub] at this
          have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
          linarith
        rw [hB0, zero_pow two_ne_zero]; exact mul_nonneg hMφ_nonneg (integral_nonneg fun _ => sq_nonneg _)
      · have := hquad_t (B / A)
        have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
          field_simp; ring
        rw [hcalc] at this
        have hnum : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.1 this).resolve_right
          (fun h => not_lt_of_ge h.2 hAp) |>.1
        linarith
    -- Combine: `I = ∫ g * φ + ∫ (1 - g) * φ`, so `I^2 ≤ 2 (∫ g * φ)^2 + 2 (∫ (1 - g) * φ)^2`.
    have hsplit : I = (∫ z, g z * φ z) + ∫ z, (1 - g z) * φ z := by
      have hi1 : Integrable (fun z => g z * φ z) :=
        (hg.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
      have hi2 : Integrable (fun z => (1 - g z) * φ z) :=
        ((continuous_const.sub hg.1.continuous).mul φ.continuous).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_left
      rw [← integral_add hi1 hi2]
      show (∫ z, φ z) = _
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    have hquad : I ^ 2 ≤ 2 * (∫ z, g z * φ z) ^ 2 + 2 * (∫ z, (1 - g z) * φ z) ^ 2 := by
      rw [hsplit]
      nlinarith [sq_nonneg ((∫ z, g z * φ z) - ∫ z, (1 - g z) * φ z)]
    have hcomb : I ^ 2 ≤ C_tot * energy (points U) g := by
      have h3' : (∫ z, (1 - g z) * φ z) ^ 2 ≤ Mφ * (C_poinc * energy (points U) g) :=
        h3.trans (mul_le_mul_of_nonneg_left h2 hMφ_nonneg)
      dsimp [C_tot]
      nlinarith
    exact (div_le_iff₀ hC_tot_pos).2 (by linarith)
  have hpos : 0 < I ^ 2 / C_tot := div_pos (sq_pos_of_pos hφ_pos) hC_tot_pos
  refine hpos.trans_le (le_csInf ?_ ?_)
  · obtain ⟨g, hg⟩ := hnonempty
    exact ⟨energy (points U) g, g, hg, rfl⟩
  · rintro c ⟨g, hg, rfl⟩
    exact hlower g hg

/-- Any generated trace `e.trace s` lying inside a Greenian window `U` with `0 ∈ points U`
and admitting a plateau has strictly positive capacity. -/
theorem capacity_pos_of_geometricTo {U : Window} (hG : Greenian U) (h0U : (0 : ℂ) ∈ points U)
    {e : PlaneRay} {s : ℝ} (hg : e.geometricTo s) (hnonempty : ∃ g, plateau (e.trace s) U g 1) :
    0 < capacity U (e.trace s) := by
  -- Step 1: `e.trace s` cannot lie in `closedBall 0 (exp (s - 1))` by `capacity_le_log_radius`.
  have hnot_sub : ¬ e.trace s ⊆ closedBall (0 : ℂ) (Real.exp (s - 1)) := by
    intro hsub
    have hle := N22_1.capacity_le_log_radius (Real.exp_pos (s - 1)) hsub (hg.2.2.2 s le_rfl).2.1.1
    rw [Real.log_exp] at hle
    linarith
  obtain ⟨w, hw_mem, hw_far⟩ := Set.not_subset.1 hnot_sub
  have hw_norm : Real.exp (s - 1) < ‖w‖ := by
    simpa [mem_closedBall, dist_zero_right] using hw_far
  have hw_ne : w ≠ 0 := by
    intro h0; subst h0; simp at hw_norm; linarith [Real.exp_pos (s - 1)]
  obtain ⟨u₁, hu₁_le, rfl⟩ : ∃ u₁ ≤ s, e.η u₁ = w := by
    rcases hw_mem with rfl | ⟨u₁, hu₁, rfl⟩
    · exact absurd rfl hw_ne
    · exact ⟨u₁, hu₁, rfl⟩
  -- Step 2: Pick `r₀ > 0` with `closedBall 0 (2 * r₀) ⊆ points U` and `2 * r₀ < Real.exp (s - 1)`.
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 U.isOpen 0 h0U
  let r₀ : ℝ := min (δ / 3) (Real.exp (s - 1) / 3)
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hball : closedBall (0 : ℂ) (2 * r₀) ⊆ points U := fun z hz => by
    refine hδU (mem_ball.2 ?_)
    have hle : 2 * r₀ < δ := by linarith [min_le_left (δ / 3) (Real.exp (s - 1) / 3)]
    exact (mem_closedBall.1 hz).trans_lt hle
  have hr₀_far : 2 * r₀ < ‖e.η u₁‖ := by
    have : 2 * r₀ < Real.exp (s - 1) := by
      linarith [min_le_right (δ / 3) (Real.exp (s - 1) / 3), Real.exp_pos (s - 1)]
    exact this.trans hw_norm
  -- Step 3: Intermediate value theorem along `u ↦ ‖e.η u‖` for `u ≤ u₁ ≤ s`.
  have hcross : ∀ ρ ∈ Ioo r₀ (2 * r₀), ∃ z ∈ e.trace s, ‖z‖ = ρ := by
    intro ρ hρ
    obtain ⟨u₀, hu₀⟩ := eventually_atBot.1
      ((Metric.tendsto_nhds.1 hg.1) r₀ hr₀)
    let a : ℝ := min u₀ u₁
    have ha_le : a ≤ u₁ := min_le_right _ _
    have ha_norm : ‖e.η a‖ < r₀ := by
      have := hu₀ a (min_le_left _ _)
      rwa [dist_zero_right] at this
    have hcont : ContinuousOn (fun u => ‖e.η u‖) (Icc a u₁) :=
      continuous_norm.comp_continuousOn (hg.2.2.1.mono fun u hu => hu.2.trans hu₁_le)
    have hmem : ρ ∈ Icc ‖e.η a‖ ‖e.η u₁‖ := ⟨ha_norm.le.trans hρ.1.le, hρ.2.le.trans hr₀_far.le⟩
    obtain ⟨u, hu, huρ⟩ := intermediate_value_Icc ha_le hcont hmem
    exact ⟨e.η u, Or.inr ⟨u, hu.2.trans hu₁_le, rfl⟩, huρ⟩
  exact capacity_pos_of_annulus_crossing hG hr₀ hball hcross hnonempty

/-! ### Lower semicontinuity & Borel measurability on `Curve` -/

theorem energy_eq_of_tsupport_subset {U : Set ℂ} {f : ℂ → ℝ} (hsub : tsupport f ⊆ U) :
    energy U f = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  rw [N39_1.energy_eq]
  congr 1
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have hnot : z ∉ tsupport (fderiv ℝ f) := fun h => hz (hsub (tsupport_fderiv_subset ℝ h))
  rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero, zero_pow two_ne_zero]

theorem isClosed_finiteTrace (z : Curve) : IsClosed z.finiteTrace := by
  have htr : z.trace = range z.rep := by
    exact (congrArg Curve.trace (N17_2Chart.ofRaw_rep z)).symm.trans
        (N15_3G1Cut.trace_ofRaw z.rep)
  have hcl : IsClosed z.trace := htr ▸ (isCompact_range z.rep.continuous).isClosed
  exact hcl.preimage OnePoint.continuous_coe

/-- For any fixed `φ : Test U`, `z ↦ greenCov (points U \ z.finiteTrace) φ φ` is lower
semicontinuous on `Curve` (in the Fréchet metric topology), hence Borel measurable. -/
theorem lowerSemicontinuous_greenCov_self {U : Window} (hG : Greenian U) (φ : Test U) :
    LowerSemicontinuous (fun z : Curve => greenCov (points U \ z.finiteTrace) φ φ) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  intro z₀ a ha
  -- If `a < 0`, every `z` satisfies `a < greenCov ...` since `0 ≤ greenCov ...`.
  by_cases ha0 : a < 0
  · refine Filter.Eventually.of_forall fun z => ha0.trans_le ?_
    let A : Window := ⟨points U \ z.finiteTrace, U.isOpen.sdiff (isClosed_finiteTrace z)⟩
    have hAU : A ≤ U := sdiff_subset
    exact (ambient_cov_bounds hG.2 hAU φ).1
  push_neg at ha0
  let A₀ : Window := ⟨points U \ z₀.finiteTrace, U.isOpen.sdiff (isClosed_finiteTrace z₀)⟩
  have hA₀U : A₀ ≤ U := sdiff_subset
  have hcov₀ : greenCov (points A₀) φ φ = ‖ambientRiesz A₀ φ‖ ^ 2 := by
    change zeroGFFTestCov A₀ φ φ = _
    rw [ambient_cov_eq_inner hG.2 hA₀U, real_inner_self_eq_norm_sq]
  have hpos_norm : 0 < ‖ambientRiesz A₀ φ‖ := by
    have hsq : 0 < ‖ambientRiesz A₀ φ‖ ^ 2 := by
      have : a < ‖ambientRiesz A₀ φ‖ ^ 2 := hcov₀ ▸ ha
      linarith
    exact (sq_pos_iff.1 hsq) |> fun h => lt_of_le_of_ne (norm_nonneg _) h.symm
  have hp₀ : ∃ g ∈ zeroSpace (points A₀), 0 < dirichletEnergyOn (points A₀) g := by
    by_contra hno
    have h0 := eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A₀) hno (ambientRiesz_mem A₀ φ)
    rw [h0, norm_zero] at hpos_norm
    exact lt_irrefl 0 hpos_norm
  -- Pick `f : zsSub A₀` with `0 < ‖gradLin A₀ f‖` and `a < (∫ f * φ)^2 / energy U f`.
  let v₀ : gradClosure A₀ (zeroSpace A₀) := ⟨ambientRiesz A₀ φ, ambientRiesz_mem A₀ φ⟩
  have hv₀_sq : a < ‖v₀‖ ^ 2 := hcov₀ ▸ ha
  have hcont_rat : ContinuousAt (fun w : gradClosure A₀ (zeroSpace A₀) =>
      (⟪v₀, w⟫ / ‖w‖) ^ 2) v₀ := by
    have hne : ‖v₀‖ ≠ 0 := hpos_norm.ne'
    exact ((continuous_const.inner continuous_id).continuousAt.div
      continuous_norm.continuousAt hne).pow 2
  have hval_v₀ : (⟪v₀, v₀⟫ / ‖v₀‖) ^ 2 = ‖v₀‖ ^ 2 := by
    have hv₀0 : ‖v₀‖ ≠ 0 := hpos_norm.ne'
    rw [real_inner_self_eq_norm_sq]
    field_simp
  have hmem_nhds : {w : gradClosure A₀ (zeroSpace A₀) | 0 < ‖w‖ ∧ a < (⟪v₀, w⟫ / ‖w‖) ^ 2} ∈ 𝓝 v₀ := by
    refine Filter.inter_mem (continuous_norm.continuousAt.eventually (Ioi_mem_nhds hpos_norm)) ?_
    refine hcont_rat.eventually (Ioi_mem_nhds ?_)
    show a < (⟪v₀, v₀⟫ / ‖v₀‖) ^ 2
    rw [hval_v₀]; exact hv₀_sq
  obtain ⟨W, hWsub, hWopen, hv₀W⟩ := _root_.mem_nhds_iff.1 hmem_nhds
  obtain ⟨f, hfW⟩ := (denseRange_gradLin A₀).exists_mem_open hWopen ⟨v₀, hv₀W⟩
  obtain ⟨hf_pos, hf_gt⟩ := hWsub hfW
  have hE₀ : dirichletEnergyOn (↑A₀ : Set ℂ) f.1 = energy (points U) f.1 :=
    (energy_eq_of_tsupport_subset f.2.2.2).trans
      (energy_eq_of_tsupport_subset (f.2.2.2.trans hA₀U)).symm
  have hf_val : (⟪v₀, gradLin A₀ f⟫ / ‖gradLin A₀ f‖) ^ 2 =
      (∫ w, f.1 w * φ w) ^ 2 / energy (points U) f.1 := by
    rw [div_pow, norm_gradLin_sq, hE₀]
    congr 2
    exact inner_ambientRiesz_gradFeat hG.2 hA₀U hp₀ φ f.2
  rw [hf_val] at hf_gt
  have hfE_pos : 0 < energy (points U) f.1 := by
    have h1 : 0 < ‖gradLin A₀ f‖ ^ 2 := sq_pos_of_pos hf_pos
    rw [norm_gradLin_sq, hE₀] at h1
    exact h1
  -- Disjoint compact sets `z₀.trace` and `pt '' tsupport f.1` in `Sph` have positive separation `δ > 0`.
  have hK₁ : IsCompact z₀.trace := by
    rw [← N17_2Chart.ofRaw_rep z₀, N15_3G1Cut.trace_ofRaw]
    exact isCompact_range z₀.rep.continuous
  have hK₂ : IsCompact (pt '' tsupport f.1) :=
    f.2.2.1.isCompact.image OnePoint.continuous_coe
  have hDisj : Disjoint z₀.trace (pt '' tsupport f.1) := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨w, hw, rfl⟩
    exact (f.2.2.2 hw).2 hp
  -- Obtain `δ > 0` such that `sdist p q ≥ δ` for all `p ∈ z₀.trace`, `q ∈ pt '' tsupport f.1`.
  have hsep : ∃ δ > 0, ∀ p ∈ z₀.trace, ∀ q ∈ pt '' tsupport f.1, δ ≤ sdist p q := by
    by_cases hne : (z₀.trace ×ˢ (pt '' tsupport f.1)).Nonempty
    · obtain ⟨⟨p₀, q₀⟩, hpq₀, hmin⟩ :=
        (hK₁.prod hK₂).exists_isMinOn hne CurveRepMeasurable.continuous_sdist.continuousOn
      have hne_pq : p₀ ≠ q₀ := fun h => Set.disjoint_left.1 hDisj hpq₀.1 (h ▸ hpq₀.2)
      have hpos_d : 0 < sdist p₀ q₀ := by
        have hdp : 0 < dist p₀ q₀ := dist_pos.2 hne_pq
        exact hdp.trans_le (CurveBorel.dist_le_sdist p₀ q₀)
      exact ⟨sdist p₀ q₀, hpos_d, fun p hp q hq => isMinOn_iff.1 hmin (p, q) ⟨hp, hq⟩⟩
    · refine ⟨1, zero_lt_one, fun p hp q hq => absurd ⟨(p, q), ⟨hp, hq⟩⟩ hne⟩
  obtain ⟨δ, hδ, hδ_sep⟩ := hsep
  -- Whenever `dist z z₀ < δ / 2`, `tsupport f.1 ⊆ points U \ z.finiteTrace`, giving `a < greenCov ...`.
  filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hδ)] with z hz
  have hmc : matchCost z.rep z₀.rep < δ / 2 := by
    have h1 : dist z z₀ < δ / 2 := Metric.mem_ball.1 hz
    rw [← N17_2Chart.ofRaw_rep z, ← N17_2Chart.ofRaw_rep z₀, CurveBorel.dist_ofRaw] at h1
    exact h1
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hmc
  have hf_disj_z : tsupport f.1 ⊆ points U \ z.finiteTrace := by
    intro w hw
    refine ⟨(f.2.2.2 hw).1, fun hwz => ?_⟩
    have htr : z.trace = range z.rep := by
      exact (congrArg Curve.trace (N17_2Chart.ofRaw_rep z)).symm.trans
        (N15_3G1Cut.trace_ofRaw z.rep)
    obtain ⟨u, hu⟩ : pt w ∈ range z.rep := htr ▸ hwz
    have htr₀ : z₀.trace = range z₀.rep := by
      exact (congrArg Curve.trace (N17_2Chart.ofRaw_rep z₀)).symm.trans
        (N15_3G1Cut.trace_ofRaw z₀.rep)
    have hdist_u : sdist (z.rep u) (z₀.rep (e u)) < δ / 2 :=
      (CurveBorel.le_mc z.rep z₀.rep e u).trans_lt he
    rw [hu] at hdist_u
    have hsep_u := hδ_sep (z₀.rep (e u)) (htr₀ ▸ mem_range_self (e u)) (pt w) (mem_image_of_mem pt hw)
    rw [CurveBorel.sdist_comm] at hsep_u
    linarith
  let A : Window := ⟨points U \ z.finiteTrace, U.isOpen.sdiff (isClosed_finiteTrace z)⟩
  have hAU : A ≤ U := sdiff_subset
  have hfA : f.1 ∈ zeroSpace (points A) := ⟨f.2.1, f.2.2.1, hf_disj_z⟩
  have hfA_E : dirichletEnergyOn (↑A : Set ℂ) f.1 = energy (points U) f.1 :=
    (energy_eq_of_tsupport_subset hf_disj_z).trans
      (energy_eq_of_tsupport_subset (f.2.2.2.trans hA₀U)).symm
  have hpA : ∃ g ∈ zeroSpace (points A), 0 < dirichletEnergyOn (points A) g :=
    ⟨f.1, hfA, hfA_E.symm ▸ hfE_pos⟩
  have hcs : |⟪ambientRiesz A φ, gradFeat A f.1⟫| ≤ ‖ambientRiesz A φ‖ * ‖gradFeat A f.1‖ :=
    abs_real_inner_le_norm _ _
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, inner_ambientRiesz_gradFeat hG.2 hAU hpA φ hfA, mul_pow,
    ← real_inner_self_eq_norm_sq, ← ambient_cov_eq_inner hG.2 hAU,
    norm_gradFeat_sq ((isDNSpace_zeroSpace A).smooth _ hfA) ((isDNSpace_zeroSpace A).energy _ hfA),
    hfA_E] at hsq
  have hdiv : (∫ w, f.1 w * φ w) ^ 2 / energy (points U) f.1 ≤ greenCov (points A) φ φ :=
    (div_le_iff₀ hfE_pos).2 hsq
  exact hf_gt.trans_le hdiv

theorem measurable_greenCov_self_curve {U : Window} (hG : Greenian U) (φ : Test U) :
    Measurable (fun z : Curve => greenCov (points U \ z.finiteTrace) φ φ) :=
  (lowerSemicontinuous_greenCov_self hG φ).measurable

theorem measurable_greenCov_curve {U : Window} (hG : Greenian U) (φ ψ : Test U) :
    Measurable (fun z : Curve => greenCov (points U \ z.finiteTrace) φ ψ) := by
  have hpol : ∀ z : Curve, greenCov (points U \ z.finiteTrace) φ ψ =
      (greenCov (points U \ z.finiteTrace) (φ + ψ : Test U) (φ + ψ : Test U) -
        greenCov (points U \ z.finiteTrace) φ φ - greenCov (points U \ z.finiteTrace) ψ ψ) / 2 := by
    intro z
    let A : Window := ⟨points U \ z.finiteTrace, U.isOpen.sdiff (isClosed_finiteTrace z)⟩
    have hAU : A ≤ U := sdiff_subset
    change zeroGFFTestCov A φ ψ = (zeroGFFTestCov A (φ + ψ : Test U) (φ + ψ : Test U) -
      zeroGFFTestCov A φ φ - zeroGFFTestCov A ψ ψ) / 2
    rw [ambient_cov_eq_inner hG.2 hAU, ambient_cov_eq_inner hG.2 hAU,
      ambient_cov_eq_inner hG.2 hAU, ambient_cov_eq_inner hG.2 hAU]
    have hadd : ambientRiesz A (φ + ψ) = ambientRiesz A φ + ambientRiesz A ψ := by
      have hsub := ambientRiesz_sub hG.2 hAU (φ + ψ) ψ
      simp only [add_sub_cancel_right] at hsub
      exact eq_add_of_sub_eq hsub.symm
    rw [hadd, inner_add_left, inner_add_right, inner_add_right, real_inner_comm (ambientRiesz A ψ)]
    ring
  simp_rw [hpol]
  exact (((measurable_greenCov_self_curve hG (φ + ψ)).sub
    (measurable_greenCov_self_curve hG φ)).sub (measurable_greenCov_self_curve hG ψ)).div_const 2

theorem measurable_plateVar_curve {U : Window} (hG : Greenian U) {K₀ : Set ℂ}
    {g : ℂ → ℝ} (hg : plateau K₀ U g 1) :
    Measurable (fun z : Curve => plateVar U z.finiteTrace g) := by
  let ψ : Test U := cmTestOn (plateauZS hg)
  have hψ : (ψ : ℂ → ℝ) = negLap g := cmTestOn_eq_negLap (plateauZS hg)
  have heq : (fun z : Curve => plateVar U z.finiteTrace g) =
      fun z => greenCov (points U \ z.finiteTrace) ψ ψ := by
    funext z; unfold plateVar; rw [hψ]
  rw [heq]
  exact measurable_greenCov_self_curve hG ψ

theorem measurable_plateQ_curve {U : Window} (hG : Greenian U) {K₀ : Set ℂ}
    {g : ℂ → ℝ} (hg : plateau K₀ U g 1) :
    Measurable (fun z : Curve => plateQ U z.finiteTrace g) :=
  measurable_const.sub (measurable_plateVar_curve hG hg)

/-- Borel measurability of `z ↦ plateU U z.finiteTrace g` on curves whose finite trace
lies inside `K₀` (where `g` is a plateau of `K₀`). -/
theorem measurable_plateU_curve_on {U : Window} (hG : Greenian U) {K₀ : Set ℂ}
    {g : ℂ → ℝ} (hg : plateau K₀ U g 1) :
    ∃ F : Curve → Fld U, Measurable F ∧
      ∀ z : Curve, z.finiteTrace ⊆ K₀ → F z = plateU U z.finiteTrace g := by
  let ψ : Test U := cmTestOn (plateauZS hg)
  have hψ : (ψ : ℂ → ℝ) = negLap g := cmTestOn_eq_negLap (plateauZS hg)
  let F : Curve → Fld U := fun z =>
    regular U g - LQGMetric.pairJInv U (fun c => greenCov (points U \ z.finiteTrace) ψ (LQGMetric.comb U c))
  have hF : Measurable fun z : Curve =>
      LQGMetric.pairJInv U (fun c => greenCov (points U \ z.finiteTrace) ψ (LQGMetric.comb U c)) :=
    (LQGMetric.measurable_pairJInv U).comp
      (measurable_pi_iff.2 fun c => measurable_greenCov_curve hG ψ (LQGMetric.comb U c))
  refine ⟨F, measurable_distOn_iff.2 fun χ =>
    measurable_const.sub ((measurable_distOn_apply χ).comp hF), ?_⟩
  intro z hz
  have hg_z : plateau z.finiteTrace U g 1 :=
    ⟨hg.1, hg.2.1, hg.2.2.1, by obtain ⟨V, hV, hKV, hone⟩ := hg.2.2.2; exact ⟨V, hV, hz.trans hKV, hone⟩⟩
  have hcoord : (fun c => greenCov (points U \ z.finiteTrace) ψ (LQGMetric.comb U c)) =
      LQGMetric.pairJ U (plateProj U z.finiteTrace g) := by
    funext c
    rw [hψ, ← plateProj_apply hG (isClosed_finiteTrace z) hg_z (LQGMetric.comb U c)]
    rfl
  dsimp only [F]
  rw [hcoord, LQGMetric.pairJInv_pairJ]
  rfl

/-- The Borel set of curves starting at `0`, lying in `closure (points O)`, and nontrivial. -/
def GoodCurve (O : Window) : Set Curve :=
  {z : Curve | z.rep 0 = pt 0 ∧ z.trace ⊆ pt '' closure (points O) ∧
    ∃ q : ℚ, ∃ hq : (q : ℝ) ∈ unitInterval, z.rep ⟨q, hq⟩ ≠ pt 0}

theorem measurableSet_goodCurve {O : Window} (hO : IsCompact (closure (points O))) :
    MeasurableSet (GoodCurve O) := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  have hrep : Measurable Curve.rep := CurveRepMeasurable.measurable_rep
  have hev : ∀ u : unitInterval, Measurable (fun z : Curve => z.rep u) := fun u =>
    (continuous_eval_const u).measurable.comp hrep
  have hcl : IsClosed (pt '' closure (points O)) :=
    (hO.image OnePoint.continuous_coe).isClosed
  have hsub_iff : ∀ z : Curve, z.trace ⊆ pt '' closure (points O) ↔
      ∀ q : ℚ, ∀ hq : (q : ℝ) ∈ unitInterval, z.rep ⟨q, hq⟩ ∈ pt '' closure (points O) := by
    intro z
    have htr : z.trace = range z.rep := by
      exact (congrArg Curve.trace (N17_2Chart.ofRaw_rep z)).symm.trans
        (N15_3G1Cut.trace_ofRaw z.rep)
    rw [htr]
    constructor
    · intro h q hq; exact h (mem_range_self _)
    · rintro h _ ⟨u, rfl⟩
      -- Density of rational points in `unitInterval` and continuity of `z.rep`.
      have hdense : u ∈ closure {v : unitInterval | ∃ q : ℚ, (v : ℝ) = q} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hu0 : (0 : ℝ) ≤ u := u.2.1
        have hu1 : (u : ℝ) ≤ 1 := u.2.2
        have hlt : max 0 ((u : ℝ) - ε / 2) < min 1 ((u : ℝ) + ε / 2) := by
          simp only [lt_min_iff, max_lt_iff]
          exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        have hqI : (q : ℝ) ∈ unitInterval :=
          ⟨(le_max_left 0 _).trans hq1.le, hq2.le.trans (min_le_left 1 _)⟩
        refine ⟨⟨q, hqI⟩, ⟨q, rfl⟩, ?_⟩
        change |(u : ℝ) - q| < ε
        rw [abs_lt]
        have h1 := (le_max_right 0 ((u : ℝ) - ε / 2)).trans_lt hq1
        have h2 := hq2.trans_le (min_le_right 1 ((u : ℝ) + ε / 2))
        constructor <;> linarith
      have hmem : z.rep u ∈ closure (pt '' closure (points O)) := by
        refine (continuous_iff_isClosed.1 z.rep.continuous _ hcl |> fun _ => ?_)
        have hpre : z.rep ⁻¹' (pt '' closure (points O)) ⊇ {v : unitInterval | ∃ q : ℚ, (v : ℝ) = q} := by
          rintro v ⟨q, hqv⟩
          have hqI : (q : ℝ) ∈ unitInterval := hqv ▸ v.2
          have hv_eq : v = ⟨q, hqI⟩ := Subtype.ext hqv
          rw [hv_eq]; exact h q hqI
        exact subset_closure (by
          have := closure_minimal hpre (hcl.preimage z.rep.continuous) hdense
          exact this)
      rwa [hcl.closure_eq] at hmem
  have heq : GoodCurve O =
      {z : Curve | z.rep 0 = pt 0} ∩
      (⋂ q : ℚ, ⋂ hq : (q : ℝ) ∈ unitInterval, {z : Curve | z.rep ⟨q, hq⟩ ∈ pt '' closure (points O)}) ∩
      (⋃ q : ℚ, ⋃ hq : (q : ℝ) ∈ unitInterval, {z : Curve | z.rep ⟨q, hq⟩ ≠ pt 0}) := by
    ext z
    simp only [GoodCurve, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion, hsub_iff]
    tauto
  rw [heq]
  refine (((hev 0) (measurableSet_singleton (pt 0))).inter
    (MeasurableSet.iInter fun q : ℚ => MeasurableSet.iInter fun hq : (q : ℝ) ∈ unitInterval =>
      hcl.measurableSet.preimage (hev ⟨(q : ℝ), hq⟩))).inter
    (MeasurableSet.iUnion fun q : ℚ => MeasurableSet.iUnion fun hq : (q : ℝ) ∈ unitInterval =>
      ((hev ⟨(q : ℝ), hq⟩) (measurableSet_singleton (pt 0))).compl)

/-- Every curve `z ∈ GoodCurve O` (with `insideCompactly O U` and `0 ∈ points U`) has
strictly positive capacity `0 < capacity U z.finiteTrace`, `plateQ = capacity`, and
`plateU (negLap g) = capacity`. -/
theorem goodCurve_capacity_props {U O : Window} (hG : Greenian U) (h0U : (0 : ℂ) ∈ points U)
    {g : ℂ → ℝ} (hg : plateau (closure (points O)) U g 1)
    {z : Curve} (hz : z ∈ GoodCurve O) :
    z.finiteTrace ⊆ closure (points O) ∧
    plateau z.finiteTrace U g 1 ∧
    0 < capacity U z.finiteTrace ∧
    plateQ U z.finiteTrace g = capacity U z.finiteTrace ∧
    plateU U z.finiteTrace g (asTest U (negLap g)) = capacity U z.finiteTrace := by
  obtain ⟨hstart, hsub, q, hqI, hqne⟩ := hz
  have hfin : z.finiteTrace ⊆ closure (points O) := fun w hw =>
    OnePoint.coe_injective.mem_set_image.1 (hsub hw)
  have hplat : plateau z.finiteTrace U g 1 :=
    ⟨hg.1, hg.2.1, hg.2.2.1, by obtain ⟨V, hV, hKV, hone⟩ := hg.2.2.2; exact ⟨V, hV, hfin.trans hKV, hone⟩⟩
  have hcl : IsClosed z.finiteTrace := isClosed_finiteTrace z
  have hQ : plateQ U z.finiteTrace g = capacity U z.finiteTrace := plateQ_eq_capacity hG hcl hplat
  have hU : plateU U z.finiteTrace g (asTest U (negLap g)) = capacity U z.finiteTrace :=
    (plateU_negLap_eq_plateQ hG hcl hplat).trans hQ
  -- Show `0 < capacity U z.finiteTrace` via IVT on `u ↦ ‖value (z.rep u)‖` and `capacity_pos_of_annulus_crossing`.
  have htr : z.trace = range z.rep := by
    exact (congrArg Curve.trace (N17_2Chart.ofRaw_rep z)).symm.trans
        (N15_3G1Cut.trace_ofRaw z.rep)
  have hpt_all : ∀ u : unitInterval, ∃ w : ℂ, z.rep u = pt w := fun u => by
    obtain ⟨w, _, hw⟩ := hsub (htr ▸ mem_range_self u)
    exact ⟨w, hw.symm⟩
  obtain ⟨w₁, hw₁⟩ := hpt_all ⟨q, hqI⟩
  have hw₁_ne : w₁ ≠ 0 := fun h0 => hqne (by rw [hw₁, h0])
  have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.2 hw₁_ne
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 U.isOpen 0 h0U
  let r₀ : ℝ := min (δ / 3) (‖w₁‖ / 3)
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hball : closedBall (0 : ℂ) (2 * r₀) ⊆ points U := fun w hw => by
    refine hδU (mem_ball.2 ?_)
    have hle : 2 * r₀ < δ := by linarith [min_le_left (δ / 3) (‖w₁‖ / 3)]
    exact (mem_closedBall.1 hw).trans_lt hle
  have hcross : ∀ ρ ∈ Ioo r₀ (2 * r₀), ∃ w ∈ z.finiteTrace, ‖w‖ = ρ := by
    intro ρ hρ
    let f_norm : ℝ → ℝ := fun t =>
      if h : t ∈ unitInterval then ‖value (z.rep ⟨t, h⟩)‖ else 0
    have hf_cont : ContinuousOn f_norm (Icc 0 (q : ℝ)) := by
      have hsubI : Icc (0 : ℝ) (q : ℝ) ⊆ unitInterval := fun t ht => ⟨ht.1, ht.2.trans hqI.2⟩
      have hcont_val : ContinuousOn (fun p : Sph => ‖value p‖) (pt '' closure (points O)) := by
        intro p hp
        obtain ⟨w, _, rfl⟩ := hp
        have hopen_pt : IsOpen (range (pt : ℂ → Sph)) := OnePoint.isOpen_range_coe
        have hcont_at : ContinuousAt (fun x : Sph => ‖value x‖) (pt w) := by
          have heq : (fun x : Sph => ‖value x‖) ∘ pt = fun c : ℂ => ‖c‖ := rfl
          have h1 : ContinuousAt (fun x : Sph => ‖value x‖) (pt w) ↔
              ContinuousAt ((fun x : Sph => ‖value x‖) ∘ pt) w :=
            (OnePoint.isOpenEmbedding_coe.continuousAt_iff).symm
          rw [h1, heq]
          exact continuous_norm.continuousAt
        exact hcont_at.continuousWithinAt
      have hcont_comp : ContinuousOn (fun t : ℝ => ‖value (z.rep (Set.projIcc 0 1 zero_le_one t))‖) (Icc 0 (q : ℝ)) :=
        hcont_val.comp (z.rep.continuous.comp continuous_projIcc).continuousOn
          (fun t _ => hsub (htr ▸ mem_range_self _))
      refine hcont_comp.congr fun t ht => ?_
      have htI : t ∈ unitInterval := hsubI ht
      simp only [f_norm, dif_pos htI]
      rw [Set.projIcc_of_mem zero_le_one htI]
    have hf0 : f_norm 0 = 0 := by
      simp [f_norm, hstart, value, pt]
    have hfq : f_norm (q : ℝ) = ‖w₁‖ := by
      simp only [f_norm, dif_pos hqI, hw₁]
      simp [value, pt]
    have hr₀_lt : 2 * r₀ < ‖w₁‖ := by linarith [min_le_right (δ / 3) (‖w₁‖ / 3)]
    have hmem : ρ ∈ Icc (f_norm 0) (f_norm (q : ℝ)) := by
      rw [hf0, hfq]; exact ⟨hr₀.le.trans hρ.1.le, hρ.2.le.trans hr₀_lt.le⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hqI.1 hf_cont hmem
    have htI : t ∈ unitInterval := ⟨ht.1, ht.2.trans hqI.2⟩
    obtain ⟨w, hw⟩ := hpt_all ⟨t, htI⟩
    refine ⟨w, ?_, ?_⟩
    · show pt w ∈ z.trace
      rw [htr, ← hw]; exact mem_range_self _
    · simp only [f_norm, dif_pos htI, hw] at hft
      simpa [value, pt] using hft
  exact ⟨hfin, hplat, capacity_pos_of_annulus_crossing hG hr₀ hball hcross ⟨g, hplat⟩, hQ, hU⟩

end IGBlueprint.Lib.N26_1
