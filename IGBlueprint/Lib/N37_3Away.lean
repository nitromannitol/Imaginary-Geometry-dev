import IGBlueprint.Lib.N37_3CM
import QuantumZipper.Proofs.GFF.K3.MixedM7D2

/-!
# Node 37.3, the energy clause: a criterion for `dirichletMember`

`dirichletMember hWin g` asks `(∫ g φ)² ≤ C · Var⟨h̊, φ⟩` for every test `φ` on `H`.

* `sq_integral_le_of_compact`: for `F` smooth with compact support in `ℂ` and `F = 0` on `ℝ`,
  `(∫ F φ)² ≤ Var⟨h̊, φ⟩ · E_H(F)`. The cut-off approximants `cutH F n ∈ C_c^∞(H)` of N37_3CM
  converge in energy to `F` (`tendsto_energy_cutH`); the Riesz vector of `φ` represents
  `f ↦ ∫ f φ` (`inner_zbRiesz_gradFeat`); Cauchy–Schwarz.
* **`dirichletMember_of_smooth`**: for `G` smooth on `ℂ`, `G = 0` on `ℝ`, with
  `∫_H |∇G|² < ∞` and `∫_H G²/(1 + |z|²) < ∞`, every `g` equal to `G` on `H` is a
  `dirichletMember`. The radial cut-offs `G · β(z/R)` have energies bounded uniformly in `R ≥ 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N37_3A

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3

theorem hpos_H : ∃ g ∈ zeroSpace (points hWin), 0 < dirichletEnergyOn (points hWin) g :=
  exists_pos_energy_zeroSpace_m7d hWin.isOpen N37_3.hWin_nonempty

/-- **The cut-off approximants converge to `F` in energy.** -/
theorem tendsto_energy_cutH {F : ℂ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hFc : HasCompactSupport F) (hF0 : ∀ x : ℝ, F x = 0) :
    Tendsto (fun n => dirichletEnergyOn (points hWin) (N37_3.cutH F n)) atTop
      (𝓝 (dirichletEnergyOn (points hWin) F)) := by
  have hDm : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have hV := isDNSpace_zeroSpace (points hWin)
  have hmem := N37_3.mem_zeroSpace_cutH hF hFc
  obtain ⟨C, hC⟩ := N37_3.exists_fderiv_cutH_bound (hF.of_le (by exact_mod_cast le_top)) hFc hF0
  have hzero : ∀ n z, z ∉ tsupport F → fderiv ℝ (N37_3.cutH F n) z = 0 := by
    intro n z hz
    by_contra h
    have h1 : z ∈ tsupport (N37_3.cutH F n) := support_fderiv_subset ℝ h
    exact hz ((tsupport_mul_subset_left (f := F) (g := N37_3.lift n)) h1)
  unfold dirichletEnergyOn
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_filter_of_dominated_convergence
    ((tsupport F).indicator fun _ => C ^ 2) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n =>
      ((((hV.smooth _ (hmem n)).continuous_fderiv one_ne_zero).norm).pow 2).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hz : z ∈ tsupport F
    · rw [indicator_of_mem hz]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC n z) 2
    · rw [indicator_of_notMem hz, hzero _ _ hz, norm_zero]
      norm_num
  · exact ((integrableOn_const hFc.isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport F).measurableSet).restrict
  · refine ae_restrict_of_forall_mem hDm fun z hz => ?_
    obtain ⟨N, hN⟩ := N37_3.eventually_cutH_eq F (z := z) hz
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    exact ⟨N, fun n hn => by rw [(hN n hn).fderiv_eq]⟩

/-- **Cauchy–Schwarz for a compactly supported shift vanishing on `ℝ`.** -/
theorem sq_integral_le_of_compact {F : ℂ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hFc : HasCompactSupport F) (hF0 : ∀ x : ℝ, F x = 0) (φ : HTest) :
    (∫ z, F z * φ z) ^ 2 ≤
      zeroGFFTestCov (points hWin) φ φ * dirichletEnergyOn (points hWin) F := by
  obtain ⟨v, hv⟩ := N37_3.exists_tendsto_gradFeat_cutH hF hFc hF0
  have hV := isDNSpace_zeroSpace (points hWin)
  have hmem := N37_3.mem_zeroSpace_cutH hF hFc
  have h1 : Tendsto (fun n => ∫ z, N37_3.cutH F n z * φ z) atTop
      (𝓝 ⟪zbRiesz hWin φ, v⟫) := by
    refine ((tendsto_const_nhds (x := zbRiesz hWin φ)).inner hv).congr fun n => ?_
    exact inner_zbRiesz_gradFeat N37_3.hWin_adm hpos_H φ (hmem n)
  have e := tendsto_nhds_unique (N37_3.tendsto_integral_cutH hF.continuous φ) h1
  have hnv : ‖v‖ ^ 2 = dirichletEnergyOn (points hWin) F := by
    have h2 : Tendsto (fun n => ‖gradFeat (points hWin) (N37_3.cutH F n)‖ ^ 2) atTop
        (𝓝 (‖v‖ ^ 2)) := hv.norm.pow 2
    have h3 : (fun n => ‖gradFeat (points hWin) (N37_3.cutH F n)‖ ^ 2) =
        fun n => dirichletEnergyOn (points hWin) (N37_3.cutH F n) :=
      funext fun n => norm_gradFeat_sq (hV.smooth _ (hmem n)) (hV.energy _ (hmem n))
    rw [h3] at h2
    exact tendsto_nhds_unique h2 (tendsto_energy_cutH hF hFc hF0)
  rw [e]
  show _ ≤ zeroGFFTestCov (hWin : Set ℂ) φ φ * _
  rw [zeroGFFTestCov_eq_inner N37_3.hWin_adm, real_inner_self_eq_norm_sq, ← hnv, ← mul_pow,
    ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2


/-! ### Radial cut-offs -/

/-- The fixed bump: `1` on the unit disc, supported in the disc of radius `2`. -/
def bump0 : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The radial cut-off at scale `R`. -/
def rcut (R : ℝ) (z : ℂ) : ℝ := bump0 (R⁻¹ • z)

theorem contDiff_rcut (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rcut R) :=
  bump0.contDiff.comp (contDiff_const_smul _)

theorem rcut_eq_one {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) : rcut R z = 1 := by
  refine bump0.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  show R⁻¹ * ‖z‖ ≤ 1
  rw [inv_mul_le_iff₀ hR, mul_one]
  exact hz

theorem rcut_eq_zero {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) : rcut R z = 0 := by
  refine bump0.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  show 2 ≤ R⁻¹ * ‖z‖
  rw [le_inv_mul_iff₀ hR]
  linarith

theorem rcut_mem_Icc (R : ℝ) (z : ℂ) : rcut R z ∈ Icc (0 : ℝ) 1 :=
  ⟨bump0.nonneg, bump0.le_one⟩

theorem hasCompactSupport_rcut {R : ℝ} (hR : 0 < R) : HasCompactSupport (rcut R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * R)) fun z hz => by
    refine rcut_eq_zero hR ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact hz.le

theorem exists_fderiv_bump0_bound : ∃ K : ℝ, ∀ x, ‖fderiv ℝ (bump0 : ℂ → ℝ) x‖ ≤ K :=
  ((bump0.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (bump0.hasCompactSupport.fderiv (𝕜 := ℝ))

theorem norm_fderiv_rcut_le {K : ℝ} (hK : ∀ x, ‖fderiv ℝ (bump0 : ℂ → ℝ) x‖ ≤ K) {R : ℝ}
    (hR : 0 < R) (z : ℂ) : ‖fderiv ℝ (rcut R) z‖ ≤ K * R⁻¹ := by
  have hd : HasFDerivAt (rcut R)
      ((fderiv ℝ (bump0 : ℂ → ℝ) (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    ((bump0.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul R⁻¹)
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine mul_le_mul (hK _) ?_ (norm_nonneg _) hK0
  refine (norm_smul_le R⁻¹ (ContinuousLinearMap.id ℝ ℂ)).trans ?_
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  exact mul_le_of_le_one_right (inv_nonneg.2 hR.le) ContinuousLinearMap.norm_id_le

theorem fderiv_rcut_eq_zero {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 2 * R < ‖z‖) :
    fderiv ℝ (rcut R) z = 0 := by
  have hev : rcut R =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact rcut_eq_zero hR hw.le
  rw [hev.fderiv_eq]
  simp

/-- `|∇ rcut R|² ≤ 5K²/(1 + |z|²)` for `R ≥ 1`. -/
theorem sq_norm_fderiv_rcut_le {K : ℝ} (hK : ∀ x, ‖fderiv ℝ (bump0 : ℂ → ℝ) x‖ ≤ K) {R : ℝ}
    (hR : 1 ≤ R) (z : ℂ) : ‖fderiv ℝ (rcut R) z‖ ^ 2 ≤ 5 * K ^ 2 / (1 + ‖z‖ ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
  by_cases hz : 2 * R < ‖z‖
  · rw [fderiv_rcut_eq_zero hR0 hz, norm_zero]
    norm_num
    positivity
  · push_neg at hz
    have h1 := norm_fderiv_rcut_le hK hR0 z
    have h2 : ‖fderiv ℝ (rcut R) z‖ ^ 2 ≤ (K * R⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ?_
    rw [le_div_iff₀ hden, mul_pow, inv_pow]
    have hz2 : ‖z‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg z]
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have hRi : (R ^ 2)⁻¹ * R ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    have hRi0 : 0 ≤ (R ^ 2)⁻¹ := by positivity
    calc K ^ 2 * (R ^ 2)⁻¹ * (1 + ‖z‖ ^ 2) ≤ K ^ 2 * (R ^ 2)⁻¹ * (5 * R ^ 2) := by
          gcongr
          linarith
      _ = 5 * K ^ 2 * ((R ^ 2)⁻¹ * R ^ 2) := by ring
      _ = 5 * K ^ 2 := by rw [hRi, mul_one]

/-! ### The criterion -/

/-- **A smooth function vanishing on `ℝ` with finite energy and weighted `L²` mass on `H` is a
`dirichletMember`** (on `H`, through any `g` equal to it there). -/
theorem dirichletMember_of_smooth {g G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hG0 : ∀ x : ℝ, G x = 0)
    (hE : IntegrableOn (fun z => ‖fderiv ℝ G z‖ ^ 2) (points hWin))
    (hD : IntegrableOn (fun z => G z ^ 2 / (1 + ‖z‖ ^ 2)) (points hWin))
    (hgG : EqOn g G (points hWin)) : dirichletMember hWin g := by
  obtain ⟨K, hK⟩ := exists_fderiv_bump0_bound
  set M : ℝ := (2 * Real.pi)⁻¹ * ((10 * K ^ 2) * (∫ z in points hWin, G z ^ 2 / (1 + ‖z‖ ^ 2)) +
    2 * ∫ z in points hWin, ‖fderiv ℝ G z‖ ^ 2) with hM
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ ∫ z in points hWin, G z ^ 2 / (1 + ‖z‖ ^ 2) :=
      setIntegral_nonneg hWin.isOpen.measurableSet fun z _ => by positivity
    have h2 : 0 ≤ ∫ z in points hWin, ‖fderiv ℝ G z‖ ^ 2 :=
      setIntegral_nonneg hWin.isOpen.measurableSet fun z _ => by positivity
    have : 0 < (2 * Real.pi)⁻¹ := by positivity
    rw [hM]
    have : 0 ≤ 10 * K ^ 2 := by positivity
    positivity
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  -- the energy of the cut-off
  have hEn : ∀ R : ℝ, 1 ≤ R → dirichletEnergyOn (points hWin) (fun z => G z * rcut R z) ≤ M := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    have hrd : Differentiable ℝ (rcut R) := (contDiff_rcut R).differentiable (by simp)
    have hpt : ∀ z, ‖fderiv ℝ (fun z => G z * rcut R z) z‖ ^ 2 ≤
        10 * K ^ 2 * (G z ^ 2 / (1 + ‖z‖ ^ 2)) + 2 * ‖fderiv ℝ G z‖ ^ 2 := by
      intro z
      have hd : HasFDerivAt (fun z => G z * rcut R z)
          (G z • fderiv ℝ (rcut R) z + rcut R z • fderiv ℝ G z) z :=
        (hGd z).hasFDerivAt.mul (hrd z).hasFDerivAt
      rw [hd.fderiv]
      have h1 : ‖G z • fderiv ℝ (rcut R) z + rcut R z • fderiv ℝ G z‖ ≤
          |G z| * ‖fderiv ℝ (rcut R) z‖ + ‖fderiv ℝ G z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rcut_mem_Icc R z).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (rcut_mem_Icc R z).2
      have h2 := sq_norm_fderiv_rcut_le hK hR z
      have ha : 0 ≤ |G z| * ‖fderiv ℝ (rcut R) z‖ := by positivity
      have h3 : ‖G z • fderiv ℝ (rcut R) z + rcut R z • fderiv ℝ G z‖ ^ 2 ≤
          2 * (|G z| * ‖fderiv ℝ (rcut R) z‖) ^ 2 + 2 * ‖fderiv ℝ G z‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (|G z| * ‖fderiv ℝ (rcut R) z‖ - ‖fderiv ℝ G z‖)]
      have h4 : (|G z| * ‖fderiv ℝ (rcut R) z‖) ^ 2 ≤ G z ^ 2 * (5 * K ^ 2 / (1 + ‖z‖ ^ 2)) := by
        rw [mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have h5 : G z ^ 2 * (5 * K ^ 2 / (1 + ‖z‖ ^ 2)) =
          5 * K ^ 2 * (G z ^ 2 / (1 + ‖z‖ ^ 2)) := by ring
      linarith
    unfold dirichletEnergyOn
    rw [hM]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint : IntegrableOn (fun z => 10 * K ^ 2 * (G z ^ 2 / (1 + ‖z‖ ^ 2)) +
        2 * ‖fderiv ℝ G z‖ ^ 2) (points hWin) := (hD.const_mul _).add (hE.const_mul _)
    calc ∫ z in points hWin, ‖fderiv ℝ (fun z => G z * rcut R z) z‖ ^ 2
        ≤ ∫ z in points hWin, (10 * K ^ 2 * (G z ^ 2 / (1 + ‖z‖ ^ 2)) +
            2 * ‖fderiv ℝ G z‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint
            (Eventually.of_forall hpt)
      _ = _ := by
          rw [integral_add (hD.const_mul _) (hE.const_mul _), integral_const_mul,
            integral_const_mul]
  refine ⟨M, hM0, fun φ => ?_⟩
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R := max r 1
  have hR : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have e : ∫ z, g z * φ z = ∫ z, (G z * rcut R z) * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · have hzH : z ∈ points hWin := φ.tsupport_subset hz
      have hzR : ‖z‖ ≤ R := by
        have := hr hz
        rw [mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      show g z * φ z = G z * rcut R z * φ z
      rw [hgG hzH, rcut_eq_one hR0 hzR, mul_one]
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      show g z * φ z = G z * rcut R z * φ z
      rw [this, mul_zero, mul_zero]
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => G z * rcut R z := hG.mul (contDiff_rcut R)
  have hFc : HasCompactSupport fun z => G z * rcut R z := (hasCompactSupport_rcut hR0).mul_left
  have hF0 : ∀ x : ℝ, G x * rcut R x = 0 := fun x => by rw [hG0 x, zero_mul]
  have hcov : 0 ≤ zeroGFFTestCov (points hWin) φ φ := by
    show 0 ≤ zeroGFFTestCov (hWin : Set ℂ) φ φ
    rw [zeroGFFTestCov_eq_inner N37_3.hWin_adm]
    exact real_inner_self_nonneg
  rw [e]
  refine (sq_integral_le_of_compact hF hFc hF0 φ).trans ?_
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (hEn R hR) hcov

end IGBlueprint.Lib.N37_3A
