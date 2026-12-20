import IGBlueprint.Lib.N37_3Strip
import IGBlueprint.Lib.N37_3KerA
import IGBlueprint.Lib.N37_3Pull

/-!
# Node 37.3, the observation of the Cameron–Martin coordinate: the collar tests

For a cut-off shift `G` (smooth, compactly supported in `ℂ`, zero on `ℝ`):

* `collarT G n = −lift_n ΔG / 2π ∈ C_c^∞(H)`: where `G` is harmonic (inside the cap) these tests
  vanish, so they live in the collar where `ΔG ≠ 0`;
* `stripT G n = cmTestOn (cutH G n) − collarT G n`, the strip test, with
  `‖zbRiesz stripT‖ ≤ K' √(1/(n+1))` (`norm_zbRiesz_stripT_le`, from the strip estimate of N37_3Strip);
* `exists_density_shift_L2`: the Cameron–Martin density of N37_3KerA together with the `L²`
  convergence of the coordinates of `cutH G n` to `Y`;
* **`tendsto_collarT`**: under the zero-boundary law the pairings with the collar tests `collarT G n`
  converge in `L²` to the Cameron–Martin coordinate `Y` of `G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Laplacian
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N37_3Ob

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 MarkovZB MarkovHarm

/-- `G` as a test on `ℂ`. -/
def gTest {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G) :
    TestC where
  toFun := G
  contDiff' := hG
  hasCompactSupport' := hGc
  tsupport_subset' := subset_univ _

theorem contDiff_laplacian {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Δ G) :=
  contDiff_laplacian_testC (gTest hG hGc)

theorem tsupport_lift_mul_subset (n : ℕ) (g : ℂ → ℝ) :
    tsupport (fun z => N37_3.lift n z * g z) ⊆ (points hWin) := by
  refine (tsupport_mul_subset_left (f := N37_3.lift n) (g := g)).trans ?_
  have hcl : IsClosed {z : ℂ | 0 ≤ ((n : ℝ) + 1) * z.im - 1} :=
    isClosed_le continuous_const (by fun_prop)
  refine (closure_minimal (fun z hz => ?_) hcl).trans fun z hz => ?_
  · by_contra h
    exact hz (N37_3.lift_eq_zero (le_of_lt (lt_of_not_ge h)))
  · show 0 < z.im
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 1 ≤ ((n : ℝ) + 1) * z.im := by simpa [sub_nonneg] using hz
    by_contra h
    have : ((n : ℝ) + 1) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 h)
    linarith

/-- The collar test `−lift_n ΔG / 2π`. -/
def collarT {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (n : ℕ) : HTest where
  toFun := fun z => -(2 * Real.pi)⁻¹ * (N37_3.lift n z * Δ G z)
  contDiff' := contDiff_const.mul ((N37_3.contDiff_lift n).mul (contDiff_laplacian hG hGc))
  hasCompactSupport' := ((QuantumZipper.K3.hasCompactSupport_laplacian_K3 hGc).mul_left).mul_left
  tsupport_subset' := by
    refine (tsupport_mul_subset_right (f := fun _ => -(2 * Real.pi)⁻¹)
      (g := fun z => N37_3.lift n z * Δ G z)).trans ?_
    exact tsupport_lift_mul_subset n _

theorem collarT_apply {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (n : ℕ) (z : ℂ) :
    collarT hG hGc n z = -(2 * Real.pi)⁻¹ * (N37_3.lift n z * Δ G z) := rfl

/-- The cut-off approximant as an element of the zero space. -/
def cutZ {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (n : ℕ) : zsSub (hWin : Set ℂ) :=
  ⟨N37_3.cutH G n, N37_3.mem_zeroSpace_cutH hG hGc n⟩

/-- The strip test. -/
def stripT {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (n : ℕ) : HTest :=
  cmTestOn (cutZ hG hGc n) - collarT hG hGc n

theorem stripT_apply {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (n : ℕ) (z : ℂ) :
    stripT hG hGc n z = N37_3St.sfun G n z := by
  show cmTestOn (cutZ hG hGc n) z - collarT hG hGc n z = _
  rw [cmTestOn_apply, cmTest_apply, collarT_apply, N37_3St.sfun]
  have e : (⇑(zsTest (cutZ hG hGc n).2) : ℂ → ℝ) = N37_3.cutH G n := rfl
  rw [e]
  ring

/-- **The strip tests are small in the dual norm.** -/
theorem norm_zbRiesz_stripT_le {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (hG0 : ∀ x : ℝ, G x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖zbRiesz hWin (stripT hG hGc n)‖ ≤ K * Real.sqrt (1 / ((n : ℝ) + 1)) := by
  obtain ⟨K, hK0, hK⟩ := N37_3St.abs_integral_sfun_le hG hGc hG0
  refine ⟨K * Real.sqrt (2 * Real.pi), by positivity, fun n => ?_⟩
  refine N37_3St.norm_zbRiesz_le_of_bound N37_3.hWin_adm N37_3A.hpos_H _ (by positivity)
    fun f hf => ?_
  have hD : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have hf0 : ∀ x : ℝ, f x = 0 := fun x => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hf.2.2 h
    have h' : (0 : ℝ) < (x : ℂ).im := this
    simp at h'
  have e1 : ∫ z, f z * stripT hG hGc n z = ∫ z, f z * N37_3St.sfun G n z := by
    simp only [stripT_apply]
  have hV := isDNSpace_zeroSpace (points hWin)
  have hE : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * Real.pi * ‖gradFeat (points hWin) f‖ ^ 2 := by
    rw [norm_gradFeat_sq (hV.smooth f hf) (hV.energy f hf), dirichletEnergyOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · field_simp
    · intro z hz
      have : z ∉ tsupport f := fun h => hz (hf.2.2 h)
      have h0 : fderiv ℝ f z = 0 := by
        by_contra h
        exact this (support_fderiv_subset ℝ h)
      rw [h0, norm_zero]
      norm_num
  have h := hK n f hf.1 hf.2.1 hf0
  rw [← e1, hE, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
  refine h.trans (le_of_eq ?_)
  ring_nf
  rfl

/-! ### `L²` norms of the coordinates of the zero-boundary law -/

open QuantumZipper.CameronMartin in
/-- **The Cameron–Martin density with the `L²` limit of the coordinates.** As
`N37_3Kr.exists_density_shift`, keeping the convergence of the coordinates of `cutH G n`. -/
theorem exists_density_shift_L2 {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (hG0 : ∀ x : ℝ, G x = 0) :
    ∃ (Y : HField → ℝ) (c : ℝ), Measurable Y ∧
      (gffLaw hWin fun _ => 0).withDensity (fun T => ENNReal.ofReal (Real.exp (Y T - c / 2))) =
        (gffLaw hWin fun _ => 0).map (· + regular hWin G) ∧
      Tendsto (fun n => eLpNorm (fun T : HField => T (cmTestOn (cutZ hG hGc n)) - Y T) 2
        (gffLaw hWin fun _ => 0)) atTop (𝓝 0) := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  haveI : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm locallyIntegrableOn_zero
  have hh := N25_2.isZeroBoundaryGFF_gffLaw_zero N37_3.hWin_adm
  obtain ⟨v, hv⟩ := N37_3.exists_tendsto_gradFeat_cutH hG hGc hG0
  set f : ℕ → zsSub (hWin : Set ℂ) := fun n => cutZ hG hGc n with hf
  set X : HTest → HField → ℝ := fun φ T => id T φ with hXdef
  have hX : IsZBGFFProcess hWin X ν := hh.process
  set σ : ℕ → HTest →₀ ℝ := fun n => MQ.cmSigma (f n) with hσ
  have hc : Tendsto (fun p : ℕ × ℕ => cov[CameronMartin.comb X (σ p.1),
      CameronMartin.comb X (σ p.2); ν]) atTop (𝓝 ⟪v, v⟫) := by
    have e : ∀ p : ℕ × ℕ, cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); ν] =
        ⟪gradFeat (hWin : Set ℂ) (f p.1).1, gradFeat (hWin : Set ℂ) (f p.2).1⟫ := by
      intro p
      rw [hσ, N37_3.comb_cmSigma, N37_3.comb_cmSigma, hX.covariance_eq,
        zeroGFFTestCov_eq_inner N37_3.hWin_adm, MQ.zbRiesz_cmTestOn_mq N37_3.hWin_adm,
        MQ.zbRiesz_cmTestOn_mq N37_3.hWin_adm]
    simp only [e]
    rw [← prod_atTop_atTop_eq]
    exact (hv.comp tendsto_fst).inner (hv.comp tendsto_snd)
  have hm : ∀ φ : HTest, Tendsto (fun n => covShift X ν (σ n) φ) atTop
      (𝓝 (∫ z, G z * φ z)) := by
    intro φ
    have e : ∀ n, covShift X ν (σ n) φ = ∫ z, (f n).1 z * φ z := fun n =>
      MQ.covShift_cmSigma N37_3.hWin_adm N37_3.hWin_nonempty hX (f n) φ
    simp only [e]
    exact N37_3.tendsto_integral_cutH hG.continuous φ
  obtain ⟨Y, hYm, -, hL2, hY⟩ :=
    GaussCM.exists_coordinate hX.gaussian hX.measurable hX.centered σ _ _ hc hm
  refine ⟨Y, ⟪v, v⟫, hYm, N37_3Kr.measure_ext_ev ?_, ?_⟩
  · have hGl : LocallyIntegrableOn G (points hWin) :=
      hG.continuous.locallyIntegrable.locallyIntegrableOn _
    have hadd := N25_2.measurable_add_fld (regular hWin G)
    have L1 : (ν.map (· + regular hWin G)).map N25_2.ev =
        ν.map (fun ω j => X j ω + ∫ x, G x * j x) := by
      rw [Measure.map_map N25_2.measurable_ev hadd]
      congr 1
      funext ω j
      show (ω + regular hWin G) j = ω j + ∫ x, G x * j x
      rw [show (ω + regular hWin G) j = ω j + regular hWin G j from rfl, N25_2.regular_apply hGl]
    rw [L1, ← hY]
    rfl
  · refine hL2.congr fun n => ?_
    rw [hσ, N37_3.comb_cmSigma]
    rfl

/-- The `L²` norm of a coordinate of the zero-boundary law is the dual norm of the test. -/
theorem eLpNorm_eval (φ : HTest) :
    eLpNorm (fun T : HField => T φ) 2 (gffLaw hWin fun _ => 0) =
      ENNReal.ofReal ‖zbRiesz hWin φ‖ := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  haveI : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm locallyIntegrableOn_zero
  have hX : IsZBGFFProcess hWin (fun φ (T : HField) => T φ) ν :=
    (N25_2.isZeroBoundaryGFF_gffLaw_zero N37_3.hWin_adm).process
  have hL : MemLp (fun T : HField => T φ) 2 ν := (hX.gaussian.hasGaussianLaw_eval φ).memLp_two
  rw [hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have h1 : ∫ T, ‖T φ‖ ^ (2 : ℝ≥0∞).toReal ∂ν = ∫ T, (T φ) ^ 2 ∂ν := by
    congr 1; funext T
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  have h2 : ∫ T, (T φ) ^ 2 ∂ν = ‖zbRiesz hWin φ‖ ^ 2 := by
    rw [← variance_of_integral_eq_zero (hX.measurable φ).aemeasurable (hX.centered φ),
      ← covariance_self (hX.measurable φ).aemeasurable, hX.covariance_eq,
      zeroGFFTestCov_eq_inner N37_3.hWin_adm, real_inner_self_eq_norm_sq]
  rw [h1, h2, ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- **The collar tests read the Cameron–Martin coordinate**: under the zero-boundary law, the
pairings with `collarT G n` converge in `L²` to `Y`. -/
theorem tendsto_collarT {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (hG0 : ∀ x : ℝ, G x = 0) {Y : HField → ℝ}
    (hYm : Measurable Y)
    (hL2 : Tendsto (fun n => eLpNorm (fun T : HField => T (cmTestOn (cutZ hG hGc n)) - Y T) 2
      (gffLaw hWin fun _ => 0)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun T : HField => T (collarT hG hGc n) - Y T) 2
      (gffLaw hWin fun _ => 0)) atTop (𝓝 0) := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  obtain ⟨K, hK0, hK⟩ := norm_zbRiesz_stripT_le hG hGc hG0
  have hle : ∀ n, eLpNorm (fun T : HField => T (collarT hG hGc n) - Y T) 2 ν ≤
      eLpNorm (fun T : HField => T (cmTestOn (cutZ hG hGc n)) - Y T) 2 ν +
        ENNReal.ofReal (K * Real.sqrt (1 / ((n : ℝ) + 1))) := by
    intro n
    have e : (fun T : HField => T (collarT hG hGc n) - Y T) =
        (fun T : HField => T (cmTestOn (cutZ hG hGc n)) - Y T) - fun T => T (stripT hG hGc n) := by
      funext T
      simp only [Pi.sub_apply, stripT, map_sub]
      ring
    rw [e]
    refine (eLpNorm_sub_le ?_ ?_ one_le_two).trans ?_
    · exact ((N25_2.measurable_eval _).sub hYm).aestronglyMeasurable
    · exact (N25_2.measurable_eval _).aestronglyMeasurable
    · rw [eLpNorm_eval]
      gcongr
      exact hK n
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (K * Real.sqrt (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => K * Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 (K * 0)) := by
      refine tendsto_const_nhds.mul ?_
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at h1
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h1
  have hsum := hL2.add hlim
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le) hle

/-- `N37_3Kr.gffLaw_add_eq_withDensity` for a given density of the zero-boundary law. -/
theorem gffLaw_add_eq_withDensity_of {m G : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) {Y : HField → ℝ} {c : ℝ} (hYm : Measurable Y)
    (hD : (gffLaw hWin fun _ => 0).withDensity (fun T => ENNReal.ofReal (Real.exp (Y T - c / 2))) =
        (gffLaw hWin fun _ => 0).map (· + regular hWin G)) :
    gffLaw hWin (m + G) = (gffLaw hWin m).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2))) := by
  have hGl : LocallyIntegrableOn G (points hWin) :=
    hG.continuous.locallyIntegrable.locallyIntegrableOn _
  have hreg : regular hWin (m + G) = regular hWin m + regular hWin G :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply (hm.add hGl), ContinuousLinearMap.add_apply,
        N25_2.regular_apply hm, N25_2.regular_apply hGl, ← integral_add]
      · congr 1; funext z; simp only [Pi.add_apply]; ring
      · exact N37_3.integrable_mul_test_of_loc hm φ
      · exact N37_3.integrable_mul_test_of_loc hGl φ
  rw [N37_3.gffLaw_eq_map_add (hm.add hGl), N37_3.gffLaw_eq_map_add hm, hreg]
  have haddm := N25_2.measurable_add_fld (regular hWin m)
  have haddG := N25_2.measurable_add_fld (regular hWin G)
  have hsub : Measurable fun T : HField => T - regular hWin m := by
    simp_rw [sub_eq_add_neg]; exact N25_2.measurable_add_fld _
  have hDm : Measurable fun T : HField =>
      ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hYm.comp hsub).sub_const _))
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_map hs hDm haddm, Measure.map_apply _ hs]
  · have e : ∀ T : HField, T + regular hWin m - regular hWin m = T := fun T =>
      add_sub_cancel_right _ _
    simp only [e]
    rw [← withDensity_apply _ (haddm hs), hD, Measure.map_apply haddG (haddm hs),
      ← Set.preimage_comp]
    congr 1
    ext T
    simp only [Set.mem_preimage, Function.comp_apply, add_assoc]
    rw [add_comm (regular hWin m)]
  · exact N25_2.measurable_add_fld _

/-- The translation of fields by a fixed field, as a measurable equivalence. -/
def addEquiv (r : HField) : HField ≃ᵐ HField where
  toFun := (· + r)
  invFun := (· + -r)
  left_inv T := by simp
  right_inv T := by simp
  measurable_toFun := N25_2.measurable_add_fld r
  measurable_invFun := N25_2.measurable_add_fld (-r)

/-- **The Cameron–Martin density is read by the collar tests.** For any density of the cut-off
shift `G` of the mean `m`, along a subsequence the pairings of `h − m` with the collar tests
`collarT G n` converge a.e., and the density is `exp (lim − c'/2)`. -/
theorem density_eq_collar {m G : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) {Y : HField → ℝ} {c : ℝ} (hYm : Measurable Y)
    (hD : gffLaw hWin (m + G) = (gffLaw hWin m).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2)))) :
    ∃ (ns : ℕ → ℕ) (c' : ℝ), StrictMono ns ∧ ∀ᵐ h ∂gffLaw hWin m, ∃ y : ℝ,
      Tendsto (fun k => h (collarT hG hGc (ns k)) - ∫ z, m z * collarT hG hGc (ns k) z) atTop (𝓝 y) ∧
      ENNReal.ofReal (Real.exp (Y (h - regular hWin m) - c / 2)) =
        ENNReal.ofReal (Real.exp (y - c' / 2)) := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  obtain ⟨Y', c', hY'm, hD', hL2⟩ := exists_density_shift_L2 hG hGc hG0
  have hpsi := tendsto_collarT hG hGc hG0 hY'm hL2
  -- a.e. convergence along a subsequence under `ν`
  have hmeas : ∀ φ : HTest, Measurable fun T : HField => T φ := fun φ => N25_2.measurable_eval φ
  have hTm := tendstoInMeasure_of_tendsto_eLpNorm (f := fun n (T : HField) => T (collarT hG hGc n))
    two_ne_zero (fun n => (hmeas _).aestronglyMeasurable) hY'm.aestronglyMeasurable hpsi
  obtain ⟨ns, hns, hae⟩ := hTm.exists_seq_tendsto_ae
  refine ⟨ns, c', hns, ?_⟩
  -- uniqueness of the density under `gffLaw m`
  have hGl : LocallyIntegrableOn G (points hWin) :=
    hG.continuous.locallyIntegrable.locallyIntegrableOn _
  haveI : IsProbabilityMeasure (gffLaw hWin (m + G)) :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (hm.add hGl)
  have hsub : Measurable fun T : HField => T - regular hWin m := by
    simp_rw [sub_eq_add_neg]; exact N25_2.measurable_add_fld _
  have hD2 := gffLaw_add_eq_withDensity_of hm hG hY'm hD'
  have hDm : ∀ {Z : HField → ℝ} (z : ℝ), Measurable Z → Measurable fun T : HField =>
      ENNReal.ofReal (Real.exp (Z (T - regular hWin m) - z / 2)) := fun z hZ =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hZ.comp hsub).sub_const _))
  have hfin : ∫⁻ T, ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2)) ∂gffLaw hWin m ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hD, measure_univ]
    exact ENNReal.one_ne_top
  have huniq := (withDensity_eq_iff (hDm c hYm).aemeasurable (hDm c' hY'm).aemeasurable hfin).1
    (hD.symm.trans hD2)
  -- transport the a.e. convergence to `gffLaw m`
  have hae' : ∀ᵐ h ∂gffLaw hWin m, Tendsto (fun k => (h - regular hWin m) (collarT hG hGc (ns k)))
      atTop (𝓝 (Y' (h - regular hWin m))) := by
    rw [N37_3.gffLaw_eq_map_add hm]
    refine ((addEquiv (regular hWin m)).measurableEmbedding.ae_map_iff).2 ?_
    filter_upwards [hae] with T hT
    have e : T + regular hWin m - regular hWin m = T := add_sub_cancel_right _ _
    show Tendsto (fun k => (T + regular hWin m - regular hWin m) (collarT hG hGc (ns k))) atTop
      (𝓝 (Y' (T + regular hWin m - regular hWin m)))
    rw [e]
    exact hT
  filter_upwards [huniq, hae'] with h h1 h2
  refine ⟨Y' (h - regular hWin m), h2.congr fun k => ?_, h1⟩
  show h (collarT hG hGc (ns k)) - regular hWin m (collarT hG hGc (ns k)) = _
  rw [N25_2.regular_apply hm]

/-! ### Collar pairings through the chart of a stopped stage -/

open InteractingSLE (Chart) in
/-- **A pairing away from the hull is a pairing of the active field**: for `ψ` supported in the
chart domain of the stage at time `s`,
`h ψ = active h (pullTest ψ) − ∫ χ · logTerm · pullTest ψ`. -/
theorem eval_eq_active_pull (a : Stage) (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) (q : ℝ) (h : HField) (s : NNReal) (ψ : HTest)
    (hψ : tsupport ψ ⊆ (N37_3.lchart a.toDrive.realDriver s).dom) :
    h ψ = a.active q h s (N37_3.pullTest (N37_3.isConformal_lchart hW hW0 s.2) ψ hψ) -
      ∫ w, chi q * N37_3.logTerm a.toDrive.realDriver s w *
        N37_3.pullTest (N37_3.isConformal_lchart hW hW0 s.2) ψ hψ w := by
  rw [N37_3.active_apply a hW hW0 q h s, add_sub_cancel_right]
  exact congrArg h (N37_3.pushTest_pullTest _ ψ hψ)

end IGBlueprint.Lib.N37_3Ob
