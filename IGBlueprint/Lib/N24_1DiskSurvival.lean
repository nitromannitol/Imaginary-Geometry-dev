import IGBlueprint.Lib.N24_1OpeningGeom
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N2_2PTest3
import SmallGammaGeodesics.NIC.Laplacian
import IGBlueprint.S21Radial

/-! # Node 24.1: `DiskKernels` implies `DiskSurvival` for legal circle words

1. `ae_life_eq_top_of_legal`: a legal `CircleWord` never hits the `-2` killing threshold
   at either endpoint, because `radial_same_gap_persist` preserves initial coincidences and
   monotonicity turns `{i | gap i t = 0}` (resp. `2π`) into an initial prefix (resp. suffix).
2. `projectionTest_of_distPullback`: conformal bijections `φ : U → V` preserve `ProjectionTest`
   via `distPullback`. This transfers `N2_2Integrand.projectionTest_of` from `hWin` to `dWin`,
   and also transfers `DiskSurvival`'s `ProjectionTest` from `dWin` to `hWin` via `o.f`.
3. `diskSurvival_of_diskKernels`: for any `L` satisfying `DiskKernels q b C L` and any legal
   `a : CircleWord`, `L a` satisfies `DiskSurvival q b C a (L a)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_3
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open QuantumZipper SmallGammaGeodesics.NIC

/-! ### Legal circle words have infinite radial lifetime -/

theorem life_eq_top_of_solves_legal {q μ : ℝ} {a : CircleWord} (ha : a.legal)
    {r : Radial} {B : Angle} (h : r.solves q μ a B) : r.life = ⊤ := by
  by_contra hne
  let T : ℝ≥0 := r.life.toNNReal
  have hT : (T : ℝ≥0∞) = r.life := ENNReal.coe_toNNReal hne
  have hstep := h.2 T hT.le
  have hordT : (r.atCut a T).ordered := hstep.1
  have hkill : (r.atCut a T).killed := hstep.2.1.2 hT
  have hmonoT : Monotone (fun i : a.Idx => r.gap a i T) := (ordered_cut_iff a r T).1 hordT |>.1
  have hrangeT : ∀ i : a.Idx, r.gap a i T ∈ Icc 0 (2 * π) := (ordered_cut_iff a r T).1 hordT |>.2
  rcases hkill with h0 | h2pi
  · -- Lower endpoint killed: `{i | r.gap a i T = 0}` has sum `≤ -2`
    rw [cut_atGap_sum] at h0
    let S : Finset a.Idx := Finset.univ.filter fun i => r.gap a i T = 0
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : (∑ i : a.Idx, if r.gap a i T = 0 then a.ρ i else 0) = 0 := by
        rw [← Finset.sum_filter]
        simp [S, hempty]
      linarith
    let x := S.sup' hSne a.gap
    obtain ⟨j, hjS, hjx⟩ := Finset.exists_mem_eq_sup' hSne a.gap
    have hj0 : r.gap a j T = 0 := (Finset.mem_filter.1 hjS).2
    have hx_eq : x = a.gap j := hjx
    have hx_mem : x ∈ Icc (0 : ℝ) fullTurn := by rw [hx_eq]; exact ha.1.2 j
    have hiff : ∀ i : a.Idx, r.gap a i T = 0 ↔ a.gap i ≤ x := by
      intro i
      constructor
      · intro hi0
        exact Finset.le_sup' a.gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩)
      · intro hix
        rw [hx_eq] at hix
        rcases eq_or_lt_of_le hix with heq | hlt
        · rw [radial_same_gap_persist h heq T hT.le, hj0]
        · have hij : i ≤ j := by
            by_contra hji
            exact not_le_of_gt hlt (ha.1.1 (le_of_not_ge hji))
          exact le_antisymm (hj0 ▸ hmonoT hij) (hrangeT i).1
    have hgt := (ha.2 x hx_mem).1
    simp_rw [hiff] at h0
    linarith
  · -- Upper endpoint killed: `{i | r.gap a i T = 2π}` has sum `≤ -2`
    rw [cut_atGap_sum] at h2pi
    let S : Finset a.Idx := Finset.univ.filter fun i => r.gap a i T = 2 * π
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : (∑ i : a.Idx, if r.gap a i T = 2 * π then a.ρ i else 0) = 0 := by
        rw [← Finset.sum_filter]
        simp [S, hempty]
      linarith
    let x := S.inf' hSne a.gap
    obtain ⟨j, hjS, hjx⟩ := Finset.exists_mem_eq_inf' hSne a.gap
    have hj2 : r.gap a j T = 2 * π := (Finset.mem_filter.1 hjS).2
    have hx_eq : x = a.gap j := hjx
    have hx_mem : x ∈ Icc (0 : ℝ) fullTurn := by rw [hx_eq]; exact ha.1.2 j
    have hiff : ∀ i : a.Idx, r.gap a i T = 2 * π ↔ x ≤ a.gap i := by
      intro i
      constructor
      · intro hi2
        exact Finset.inf'_le a.gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi2⟩)
      · intro hxi
        rw [hx_eq] at hxi
        rcases eq_or_lt_of_le hxi with heq | hlt
        · rw [radial_same_gap_persist h heq.symm T hT.le, hj2]
        · have hji : j ≤ i := by
            by_contra hij
            exact not_le_of_gt hlt (ha.1.1 (le_of_not_ge hij))
          exact le_antisymm (hrangeT i).2 (hj2 ▸ hmonoT hji)
    have hgt := (ha.2 x hx_mem).2
    simp_rw [hiff] at h2pi
    linarith

theorem ae_life_eq_top_of_legal {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r ∂radial q μ a, r.life = ⊤ := by
  have hex : ∃ ν, RadialLaw q μ a ν := (n21_1 q (μ * Real.sqrt q) 0 hq).1 a ha.1 |>.2.1.exists.elim
    fun ν hν => ⟨ν, by
      have he : μ * Real.sqrt q / Real.sqrt q = μ := mul_div_cancel_right₀ μ (Real.sqrt_ne_zero'.2 hq)
      rwa [he] at hν⟩
  obtain ⟨e, F, X, B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec hex
  have hm : MeasurableSet {r : Radial | r.life = ⊤} :=
    (measurableSet_singleton ⊤).preimage (measurable_snd.snd.fst.comp
      (comap_measurable fun r : Radial =>
        (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))))
  unfold radial
  rw [← hlaw, ae_map_iff hXm hm]
  filter_upwards [hSDE.2.2.2.2] with ω hω
  exact life_eq_top_of_solves_legal ha hω

/-! ### Conformal transport of `ProjectionTest` -/

/-- Pull a test function `v` on `V` back to a test function `v ∘ φ` on `U` along a conformal
bijection `φ : U → V` (extended by zero outside `U`). -/
def confCompTest {φ : ℂ → ℂ} {U V : Window} (hφ : IsConformalBijection φ U V) (v : Test V) : Test U :=
  let g : ℂ → ℝ := fun z => if z ∈ (U : Set ℂ) then v (φ z) else 0
  have hK : IsCompact (Function.invFunOn φ (U : Set ℂ) '' tsupport (v : ℂ → ℝ)) := by
    have hinv_diff : DifferentiableOn ℂ (Function.invFunOn φ (U : Set ℂ)) V := by
      have h := SmallGammaGeodesics.CC.differentiableOn_leftInv U.isOpen hφ.1 hφ.2.injOn
        (fun _ hx => hφ.2.injOn.leftInvOn_invFunOn hx)
      rwa [hφ.2.image_eq] at h
    exact v.hasCompactSupport.isCompact.image_of_continuousOn
      (hinv_diff.continuousOn.mono v.tsupport_subset)
  have hK_sub : Function.invFunOn φ (U : Set ℂ) '' tsupport (v : ℂ → ℝ) ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hφ.2.surjOn (v.tsupport_subset hw)
    rwa [hφ.2.injOn.leftInvOn_invFunOn hz]
  have hsupp_sub : Function.support g ⊆ Function.invFunOn φ (U : Set ℂ) '' tsupport (v : ℂ → ℝ) := by
    intro z hz
    have hzU : z ∈ (U : Set ℂ) := by
      by_contra hnot
      exact hz (if_neg hnot)
    have hvz : v (φ z) ≠ 0 := by intro h0; exact hz (by simp [g, hzU, h0])
    exact ⟨φ z, subset_tsupport _ hvz, hφ.2.injOn.leftInvOn_invFunOn hzU⟩
  have htsupp_sub : tsupport g ⊆ Function.invFunOn φ (U : Set ℂ) '' tsupport (v : ℂ → ℝ) :=
    closure_minimal hsupp_sub hK.isClosed
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ (U : Set ℂ)
    · have hφ_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ z :=
        ((hφ.1.analyticAt (U.isOpen.mem_nhds hz)).contDiffAt).restrict_scalars ℝ
      have hv_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v : ℂ → ℝ) (φ z) :=
        v.contDiff.contDiffAt
      refine (hv_cd.comp z hφ_cd).congr_of_eventuallyEq ?_
      filter_upwards [U.isOpen.mem_nhds hz] with w hw
      exact if_pos hw
    · have hz_out : z ∉ tsupport g := fun h => hz (hK_sub (htsupp_sub h))
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hz_out] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
  ⟨g, hcd, HasCompactSupport.of_support_subset_isCompact hK hsupp_sub, htsupp_sub.trans hK_sub⟩

theorem confCompTest_apply_of_mem {φ : ℂ → ℂ} {U V : Window} (hφ : IsConformalBijection φ U V)
    (v : Test V) {z : ℂ} (hz : z ∈ (U : Set ℂ)) :
    confCompTest hφ v z = v (φ z) := if_pos hz

theorem confCompTest_tsupport {φ : ℂ → ℂ} {U V : Window} (hφ : IsConformalBijection φ U V)
    (v : Test V) {A : Set ℂ} (hA : tsupport (v : ℂ → ℝ) ⊆ A) :
    tsupport (confCompTest hφ v : ℂ → ℝ) ⊆ (U : Set ℂ) ∩ φ ⁻¹' A := by
  intro z hz
  have hzU : z ∈ (U : Set ℂ) := (confCompTest hφ v).tsupport_subset hz
  refine ⟨hzU, ?_⟩
  have hK : IsCompact (Function.invFunOn φ (U : Set ℂ) '' tsupport (v : ℂ → ℝ)) := by
    have hinv_diff : DifferentiableOn ℂ (Function.invFunOn φ (U : Set ℂ)) V := by
      have h := SmallGammaGeodesics.CC.differentiableOn_leftInv U.isOpen hφ.1 hφ.2.injOn
        (fun _ hx => hφ.2.injOn.leftInvOn_invFunOn hx)
      rwa [hφ.2.image_eq] at h
    exact v.hasCompactSupport.isCompact.image_of_continuousOn
      (hinv_diff.continuousOn.mono v.tsupport_subset)
  have hsub : tsupport (confCompTest hφ v : ℂ → ℝ) ⊆ Function.invFunOn φ (U : Set ℂ) '' tsupport (v : ℂ → ℝ) := by
    refine closure_minimal (fun w hw => ?_) hK.isClosed
    have hwU : w ∈ (U : Set ℂ) := by
      by_contra hnot
      exact hw (if_neg hnot)
    exact ⟨φ w, subset_tsupport _ (by intro h0; exact hw (by simp [confCompTest, hwU, h0])),
      hφ.2.injOn.leftInvOn_invFunOn hwU⟩
  obtain ⟨y, hy, hyz⟩ := hsub hz
  have hφz : φ z = y := by
    rw [← hyz]
    exact SmallGammaGeodesics.CC.apply_leftInv (fun _ hx => hφ.2.injOn.leftInvOn_invFunOn hx)
      (hφ.2.image_eq.symm ▸ v.tsupport_subset hy)
  rw [mem_preimage, hφz]
  exact hA hy

theorem dirPair_confCompTest {φ : ℂ → ℂ} {U V : Window} (hφ : IsConformalBijection φ U V)
    (v₁ v₂ : Test V) :
    dirPair (points U) (confCompTest hφ v₁) (confCompTest hφ v₂) =
      dirPair (points V) v₁ v₂ := by
  have hconf : QuantumZipper.K3.IsConformalOnto φ U V := isConformalOnto hφ
  have he (f : Test V) : energy (points U) (confCompTest hφ f) = energy (points V) f := by
    exact QuantumZipper.K3.dirichletEnergyOn_eq_of_eqOn_comp hconf
      ((confCompTest hφ f).contDiff.of_le (by simp)) (f.contDiff.of_le (by simp))
      (fun z hz => confCompTest_apply_of_mem hφ f hz)
  have hadd : energy (points U) ((confCompTest hφ v₁ : ℂ → ℝ) + (confCompTest hφ v₂ : ℂ → ℝ)) =
      energy (points V) ((v₁ : ℂ → ℝ) + (v₂ : ℂ → ℝ)) := by
    exact QuantumZipper.K3.dirichletEnergyOn_eq_of_eqOn_comp hconf
      (((confCompTest hφ v₁).contDiff.add (confCompTest hφ v₂).contDiff).of_le (by simp))
      ((v₁.contDiff.add v₂.contDiff).of_le (by simp))
      (fun z hz => by simp [confCompTest_apply_of_mem hφ _ hz])
  unfold dirPair
  rw [hadd, he v₁, he v₂]

theorem dirTest_apply {U : Window} (v : Test U) (z : ℂ) :
    dirTest v z = negLap v z := by
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (negLap v) := by
    have heq : negLap v = fun w => -(2 * π)⁻¹ * Laplacian.laplacian (v : ℂ → ℝ) w :=
      funext fun w => N2_2Integrand.negLap_eq (v.contDiff.of_le (by simp)) w
    rw [heq]
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ (fun u => fderiv ℝ (v : ℂ → ℝ) u 1) w 1) :=
      (((v.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ (fun u => fderiv ℝ (v : ℂ → ℝ) u Complex.I) w Complex.I) :=
      (((v.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    have hlap : Laplacian.laplacian (v : ℂ → ℝ) = fun w =>
        fderiv ℝ (fun u => fderiv ℝ (v : ℂ → ℝ) u 1) w 1 +
          fderiv ℝ (fun u => fderiv ℝ (v : ℂ → ℝ) u Complex.I) w Complex.I := by
      funext w
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      dsimp only
      rw [← N2_2Integrand.d2_eq (v.contDiff.of_le (by simp)),
        ← N2_2Integrand.d2_eq (v.contDiff.of_le (by simp))]
      rfl
    rw [hlap]
    exact contDiff_const.mul (h1.add h2)
  have hts : tsupport (negLap v) ⊆ tsupport (v : ℂ → ℝ) := by
    refine closure_minimal (fun w hw => ?_) (isClosed_tsupport _)
    by_contra hnot
    have hev : (v : ℂ → ℝ) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport (v : ℂ → ℝ)).isOpen_compl.mem_nhds hnot] with u hu
      exact image_eq_zero_of_notMem_tsupport hu
    have hlap0 : Laplacian.laplacian (v : ℂ → ℝ) w = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, InnerProductSpace.laplacian_const]
      rfl
    have h0 : negLap v w = 0 := by
      rw [N2_2Integrand.negLap_eq (v.contDiff.of_le (by simp)), hlap0, mul_zero]
    exact hw h0
  have hex : ∃ ψ : Test U, ∀ w, ψ w = negLap v w :=
    ⟨⟨negLap v, hcd, HasCompactSupport.of_support_subset_isCompact v.hasCompactSupport.isCompact
      (subset_closure.trans hts), hts.trans v.tsupport_subset⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec hex z

theorem confPushTest_dirTest {φ : ℂ → ℂ} {U V : Window} (hφ : IsConformalBijection φ U V)
    (v : Test V) :
    confPushTest hφ (dirTest (confCompTest hφ v)) = dirTest v := by
  ext y
  by_cases hy : y ∈ (V : Set ℂ)
  · obtain ⟨z, hz, rfl⟩ := hφ.2.surjOn hy
    have hinv_z : Function.invFunOn φ (U : Set ℂ) (φ z) = z := hφ.2.injOn.leftInvOn_invFunOn hz
    have hinv_mul : ‖deriv (Function.invFunOn φ (U : Set ℂ)) (φ z)‖ ^ 2 * ‖deriv φ z‖ ^ 2 = 1 := by
      have hm := congrArg norm (SupercriticalConformalCovariance.Reversal.inverse_deriv_mul hφ hz)
      rw [norm_mul, norm_one] at hm
      rw [← mul_pow, hm, one_pow]
    -- `Δ(v ∘ φ)(z) = ‖φ'(z)‖² * Δv(φ z)` locally near `z`
    have hlap : Laplacian.laplacian (confCompTest hφ v : ℂ → ℝ) z =
        ‖deriv φ z‖ ^ 2 * Laplacian.laplacian (v : ℂ → ℝ) (φ z) := by
      have hev : (confCompTest hφ v : ℂ → ℝ) =ᶠ[𝓝 z] fun w => v (φ w) := by
        filter_upwards [U.isOpen.mem_nhds hz] with w hw
        exact confCompTest_apply_of_mem hφ v hw
      rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds]
      -- Use `laplacian_comp_holomorphic` on a small ball `ball z r ⊆ U` where `φ` is `ContDiff ℝ 2` via cutoff,
      -- or directly compute on the neighborhood `U`.
      -- Wait: `laplacian_comp_holomorphic` takes global `ContDiff ℝ 2 Ψ`, so let's cut off or use a bump around `z`!
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 U.isOpen z hz
      obtain ⟨χ, hχs, hχc, hχsub, hχ1⟩ :=
        InteractingSLE.GFF.exists_cutoff (isCompact_closedBall z (r / 4)) isOpen_ball
          (closedBall_subset_ball (by linarith : r / 4 < r / 2))
      let Ψ : ℂ → ℂ := fun w => (χ w : ℂ) * φ w
      have hΨ2 : ContDiff ℝ 2 Ψ := by
        rw [contDiff_iff_contDiffAt]
        intro w
        by_cases hw : w ∈ Metric.ball z r
        · exact (Complex.ofRealCLM.contDiff.comp hχs |>.contDiffAt.of_le (by simp)).mul
            ((hφ.1.analyticAt (U.isOpen.mem_nhds (hbr hw))).contDiffAt.of_le le_top |>.restrict_scalars ℝ)
        · have hw' : w ∉ tsupport χ := fun h => hw (Metric.ball_subset_ball (by linarith) (hχsub h))
          refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hw'] with u hu
          simp [Ψ, image_eq_zero_of_notMem_tsupport hu]
      have hΨ_eq : Ψ =ᶠ[𝓝 z] φ := by
        filter_upwards [Metric.ball_mem_nhds z (by linarith : 0 < r / 4)] with w hw
        simp [Ψ, hχ1 (ball_subset_closedBall hw)]
      have hΨ_hol : DifferentiableOn ℂ Ψ (Metric.ball z (r / 4)) := fun w hw => by
        have h1 : Ψ =ᶠ[𝓝 w] φ := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
          simp [Ψ, hχ1 (ball_subset_closedBall hu)]
        exact ((hφ.1.differentiableAt (U.isOpen.mem_nhds (hbr (Metric.ball_subset_ball (by linarith) hw)))).congr_of_eventuallyEq h1).differentiableWithinAt
      have hev2 : (fun w => v (φ w)) =ᶠ[𝓝 z] (fun w => v (Ψ w)) :=
        hΨ_eq.mono fun w hw => congrArg (v : ℂ → ℝ) hw.symm
      rw [(InnerProductSpace.laplacian_congr_nhds hev2).self_of_nhds,
        laplacian_comp_holomorphic isOpen_ball (v.contDiff.of_le (by simp)) hΨ2 hΨ_hol
          (mem_ball_self (by linarith)),
        hΨ_eq.deriv_eq, hΨ_eq.eq_of_nhds]
    change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn φ (U : Set ℂ)) V
      (dirTest (confCompTest hφ v)) (φ z) = dirTest v (φ z)
    rw [SmallGammaGeodesics.CC.confPullFun_of_mem hy, hinv_z, dirTest_apply, dirTest_apply,
      N2_2Integrand.negLap_eq ((confCompTest hφ v).contDiff.of_le (by simp)),
      N2_2Integrand.negLap_eq (v.contDiff.of_le (by simp)), hlap]
    have hfac : ‖deriv (Function.invFunOn φ (U : Set ℂ)) (φ z)‖ ^ 2 *
        (-(2 * π)⁻¹ * (‖deriv φ z‖ ^ 2 * Laplacian.laplacian (v : ℂ → ℝ) (φ z))) =
        (‖deriv (Function.invFunOn φ (U : Set ℂ)) (φ z)‖ ^ 2 * ‖deriv φ z‖ ^ 2) *
        (-(2 * π)⁻¹ * Laplacian.laplacian (v : ℂ → ℝ) (φ z)) := by ring
    rw [hfac, hinv_mul, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hy ((confPushTest hφ _).tsupport_subset h)),
      image_eq_zero_of_notMem_tsupport (fun h => hy ((dirTest v).tsupport_subset h))]

/-- Conformal bijections transport `ProjectionTest` in both directions via `distPullback`. -/
theorem projectionTest_of_distPullback {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {φ : ℂ → ℂ} {U V : Window} (hφ : IsConformalBijection φ U V)
    {h : Ω → Fld V} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points V))
    (hmφ : LocallyIntegrableOn (m ∘ φ) (points U)) {A : Ω → Set ℂ}
    (hPT : ProjectionTest P G (fun ω => distPullback hφ (h ω)) (m ∘ φ)
      (fun ω => (U : Set ℂ) ∩ φ ⁻¹' A ω)) :
    ProjectionTest P G h m A := by
  intro n v hv u
  let v' : Fin n → Test U := fun i => confCompTest hφ (v i)
  have hv' : OrthonormalTests v' := fun i j => (dirPair_confCompTest hφ (v i) (v j)).trans (hv i j)
  have hcoeff : ∀ (T : Fld V) (i : Fin n),
      coefficients v' (m ∘ φ) (distPullback hφ T) i = coefficients v m T i := by
    intro T i
    unfold coefficients
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
      distPullback_apply, confPushTest_dirTest hφ (v i),
      N25_2.regular_apply hmφ, N25_2.regular_apply hm]
    congr 1
    simp only [Function.comp_apply]
    rw [← integral_mul_confPushTest hφ (dirTest (v' i)) m, confPushTest_dirTest hφ (v i)]
  have hrem : ∀ T : Fld V,
      remainder v' (m ∘ φ) (distPullback hφ T) = distPullback hφ (remainder v m T) := by
    intro T
    ext ψ
    simp only [remainder, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, distPullback_apply, map_sub, map_sum, map_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoeff T i]
    congr 1
    have hloc1 : LocallyIntegrableOn (v' i : ℂ → ℝ) (points U) :=
      (v' i).continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
    have hloc2 : LocallyIntegrableOn (v i : ℂ → ℝ) (points V) :=
      (v i).continuous.continuousOn.locallyIntegrableOn V.isOpen.measurableSet
    rw [N25_2.regular_apply hloc1, N25_2.regular_apply hloc2, integral_mul_confPushTest hφ ψ (v i)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    by_cases hz : z ∈ (U : Set ℂ)
    · rw [confCompTest_apply_of_mem hφ (v i) hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (ψ.tsupport_subset h)), mul_zero, mul_zero]
  -- `distPullback hφ` is a measurable bijection `Fld V → Fld U`, so `observed (remainder v m ∘ h)` equals
  -- `observed (remainder v' (m ∘ φ) ∘ (distPullback hφ ∘ h))`!
  let ψinv : ℂ → ℂ := Function.invFunOn φ (U : Set ℂ)
  have hφinv : IsConformalBijection ψinv V U := SupercriticalConformalCovariance.Reversal.inverse_conformal hφ
  have hleft_inv : ∀ T : Fld V, distPullback hφinv (distPullback hφ T) = T := by
    intro T
    ext ξ
    rw [distPullback_apply, distPullback_apply]
    congr 1
    ext y
    by_cases hy : y ∈ (V : Set ℂ)
    · obtain ⟨z, hz, rfl⟩ := hφ.2.surjOn hy
      have hz1 : ψinv (φ z) = z := hφ.2.injOn.leftInvOn_invFunOn hz
      have hφ1 : Function.invFunOn ψinv (V : Set ℂ) z = φ z := by
        have h1 : ψinv (φ z) = z := hz1
        have := hφinv.2.injOn.leftInvOn_invFunOn hy
        rwa [h1] at this
      have hmul : ‖deriv ψinv (φ z)‖ ^ 2 * ‖deriv φ z‖ ^ 2 = 1 := by
        have hm := congrArg norm (SupercriticalConformalCovariance.Reversal.inverse_deriv_mul hφ hz)
        rw [norm_mul, norm_one] at hm
        rw [← mul_pow, hm, one_pow]
      have hmul2 : ‖deriv (Function.invFunOn ψinv (V : Set ℂ)) z‖ ^ 2 * ‖deriv ψinv (φ z)‖ ^ 2 = 1 := by
        have hm := congrArg norm (SupercriticalConformalCovariance.Reversal.inverse_deriv_mul hφinv hy)
        rw [hz1, norm_mul, norm_one] at hm
        rw [← mul_pow, hm, one_pow]
      change SmallGammaGeodesics.CC.confPullFun ψinv V (confPushTest hφinv ξ) (φ z) = ξ (φ z)
      rw [SmallGammaGeodesics.CC.confPullFun_of_mem hy, hz1]
      change ‖deriv ψinv (φ z)‖ ^ 2 *
        SmallGammaGeodesics.CC.confPullFun (Function.invFunOn ψinv (V : Set ℂ)) U ξ z = ξ (φ z)
      rw [SmallGammaGeodesics.CC.confPullFun_of_mem hz, hφ1, ← mul_assoc, mul_comm (‖deriv ψinv (φ z)‖ ^ 2),
        hmul2, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy ((confPushTest hφ _).tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (ξ.tsupport_subset h))]
  have hobs_eq : observed (remainder v' (m ∘ φ) ∘ (fun ω => distPullback hφ (h ω))) =
      observed (remainder v m ∘ h) := by
    have hcomp1 : remainder v' (m ∘ φ) ∘ (fun ω => distPullback hφ (h ω)) =
        distPullback hφ ∘ (remainder v m ∘ h) := funext fun ω => hrem (h ω)
    have hcomp2 : remainder v m ∘ h =
        distPullback hφinv ∘ (remainder v' (m ∘ φ) ∘ (fun ω => distPullback hφ (h ω))) :=
      funext fun ω => by simp [hcomp1, hleft_inv]
    refine le_antisymm ?_ ?_
    · rw [hcomp1]
      change MeasurableSpace.comap (distPullback hφ ∘ (remainder v m ∘ h)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_distPullback hφ).comap_le
    · rw [hcomp2]
      change MeasurableSpace.comap (distPullback hφinv ∘ _) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_distPullback hφinv).comap_le
  have hmain := hPT n v' hv' u
  dsimp only at hmain ⊢
  rw [hobs_eq] at hmain
  have hY_eq : (fun ω => cis (∑ i, u i * coefficients v' (m ∘ φ) (distPullback hφ (h ω)) i)) =
      (fun ω => cis (∑ i, u i * coefficients v m (h ω) i)) := by
    funext ω; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hcoeff]
  rw [hY_eq] at hmain
  filter_upwards [hmain] with ω hω hsupp
  exact hω fun i => confCompTest_tsupport hφ (v i) (hsupp i)

/-! ### `DiskKernels` implies `DiskSurvival` for legal words -/

theorem diskSurvival_of_diskKernels {q b C : ℝ} (hq : 0 < q)
    {L : CircleWord → Measure DiskPair} (hL : DiskKernels q b C L)
    {a : CircleWord} (ha : a.legal) :
    DiskSurvival q b C a (L a) := by
  haveI : IsProbabilityMeasure (L a) := hL.1.2 a ha.1
  obtain ⟨hCoup, -, M, hMsealed, hStops⟩ := hL.2 a ha.1
  have hlife : ∀ᵐ x ∂L a, x.1.life = ⊤ := by
    have hm : MeasurableSet {r : Radial | r.life = ⊤} :=
      (measurableSet_singleton ⊤).preimage (measurable_snd.snd.fst.comp
        (comap_measurable fun r : Radial =>
          (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))))
    have h1 := ae_life_eq_top_of_legal (μ := b / Real.sqrt q) hq ha
    rw [← hCoup.1, ae_map_iff measurable_fst.aemeasurable hm] at h1
    exact h1
  have hvalid : ∀ᵐ x ∂L a, x.1.valid := by
    have h1 := ((n21_1 q b C hq).1 a ha.1).2.2.2.2
    -- Use `hCoup.1` to lift `r.valid` to `L a`
    have h2 : ∀ᵐ r ∂(L a).map Prod.fst, r.valid := hCoup.1.symm ▸ h1.mono fun _ h => h.1
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  have hsealed : ∀ᵐ x ∂L a, x.1.sealedMeans a q b C (M x.1) := by
    have h2 : ∀ᵐ r ∂(L a).map Prod.fst, r.sealedMeans a q b C (M r) := hCoup.1.symm ▸ hMsealed
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  refine ⟨inferInstance, hCoup, hlife, fun τ hτ => ?_⟩
  have hτ' : RecordStop (radial q (b / Real.sqrt q) a) Radial.past τ := hCoup.1 ▸ hτ
  obtain ⟨hGreen, -, -⟩ := hStops τ hτ'
  -- Since `x.1.life = ⊤` a.e., `{x | (τ x.1 : ℝ≥0∞) < x.1.life}` has full measure, so `ν = L a`!
  have hfull : ∀ᵐ x ∂L a, (τ x.1 : ℝ≥0∞) < x.1.life :=
    hlife.mono fun x hx => by simp [hx]
  have hν_eq : (L a).restrict {x : DiskPair | (τ x.1 : ℝ≥0∞) < x.1.life} = L a :=
    Measure.restrict_eq_self_of_ae_mem hfull
  rw [hν_eq] at hGreen
  -- Clopenness of `r.dom t` inside `r.residual t = D \ r.trace t`
  have hclopen : ∀ᵐ x ∂L a, IsOpen (x.1.dom (τ x.1)) ∧ x.1.dom (τ x.1) ⊆ x.1.residual (τ x.1) ∧
      IsOpen (x.1.residual (τ x.1) \ x.1.dom (τ x.1)) ∧
      Represents (M x.1 (τ x.1)) (x.1.dom (τ x.1)) (x.1.survivorMean a q b C (τ x.1)) ∧
      HarmonicDist (M x.1 (τ x.1)) (x.1.residual (τ x.1)) := by
    filter_upwards [hvalid, hlife, hsealed] with x hval hl hseal
    have hlt : (τ x.1 : ℝ≥0∞) < x.1.life := by simp [hl]
    have hgen := hval.2 (τ x.1) hlt
    have hres_open : IsOpen (x.1.residual (τ x.1)) := by
      have hcomp : IsCompact (x.1.trace (τ x.1)) := by
        have hsub : Icc (0 : ℝ≥0) (τ x.1) ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < x.1.life} :=
          fun t _ => by simp [hl]
        exact isCompact_Icc.image_of_continuousOn (hval.1.mono hsub)
      exact isOpen_ball.sdiff hcomp.isClosed
    have hdom_eq : x.1.dom (τ x.1) = connectedComponentIn (x.1.residual (τ x.1)) 0 := hgen.2.2.2.2.2
    have hdom_open : IsOpen (x.1.dom (τ x.1)) := hdom_eq ▸ hres_open.connectedComponentIn
    have hdom_sub : x.1.dom (τ x.1) ⊆ x.1.residual (τ x.1) := hdom_eq ▸ connectedComponentIn_subset _ _
    have hdiff_open : IsOpen (x.1.residual (τ x.1) \ x.1.dom (τ x.1)) := by
      refine InteractingSLE.LocalSets.isOpen_diff_of_forall_connectedComponentIn_subset hres_open ?_
      intro z hz
      rw [hdom_eq] at hz ⊢
      rw [connectedComponentIn_eq hz]
    have hs := hseal (τ x.1) hlt
    exact ⟨hdom_open, hdom_sub, hdiff_open, hs.1, hs.2.1⟩
  -- Clause 1: `ProjectionTest` via conformal transport `CA.cayley : hWin → dWin`
  have hPT : ProjectionTest (L a) (readSigma (L a) (fun x : DiskPair => x.1.record a (τ x.1)))
      Prod.snd (a.harmonic q C) (fun x => x.1.dom (τ x.1)) := by
    let φ : ℂ → ℂ := QuantumZipper.CA.cayley
    have hφ : IsConformalBijection φ hWin dWin := by
      change IsConformalBijection φ (points hWin) (points dWin)
      have h1 : points hWin = QuantumZipper.H := rfl
      have h2 : points dWin = D := RadGen.isOpen_D.interior_eq
      rw [h1, h2]
      exact ⟨QuantumZipper.CA.differentiableOn_cayley_Hbar.mono fun z h => (show 0 < z.im from h).le,
        QuantumZipper.CA.bijOn_cayley_H⟩
    have hm_harm : Harmonic (points dWin) (a.harmonic q C) := by
      change Harmonic (interior D) _
      rw [RadGen.isOpen_D.interior_eq]
      exact N21_1.harmonic_harmonic a q C
    have hm_loc : LocallyIntegrableOn (a.harmonic q C) (points dWin) :=
      hm_harm.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet
    have hmφ_harm : Harmonic (points hWin) (a.harmonic q C ∘ φ) :=
      LQGMetric.harmonicOnNhd_comp_holo dWin.isOpen hWin.isOpen hm_harm hφ.1 hφ.2.mapsTo
    have hmφ_loc : LocallyIntegrableOn (a.harmonic q C ∘ φ) (points hWin) :=
      hmφ_harm.continuousOn.locallyIntegrableOn hWin.isOpen.measurableSet
    refine projectionTest_of_distPullback hφ hm_loc hmφ_loc ?_
    have hPT_res : ProjectionTest (L a) (readSigma (L a) (fun x : DiskPair => x.1.record a (τ x.1)))
        (fun x => distPullback hφ x.2) (a.harmonic q C ∘ φ)
        (fun x => (hWin : Set ℂ) ∩ φ ⁻¹' x.1.residual (τ x.1)) := by
      have hmh : InteractingSLE.IsHarmonicDistOn (regular hWin (a.harmonic q C ∘ φ)) H :=
        ⟨a.harmonic q C ∘ φ, hmφ_harm, fun ψ _ => N25_2.regular_apply hmφ_loc ψ⟩
      refine N2_2Integrand.projectionTest_of (M := fun x : DiskPair => distPullback hφ (M x.1 (τ x.1)))
        (readSigma_le _ _) ((measurable_distPullback hφ).comp measurable_snd) hmh ?_ ?_
      · filter_upwards [hclopen, hvalid, hlife] with x hx hval hl
        obtain ⟨-, -, -, -, ⟨g, hgharm, hgrep⟩⟩ := hx
        have hres_open : IsOpen (x.1.residual (τ x.1)) := by
          have hcomp : IsCompact (x.1.trace (τ x.1)) := by
            have hsub : Icc (0 : ℝ≥0) (τ x.1) ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < x.1.life} :=
              fun t _ => by simp [hl]
            exact isCompact_Icc.image_of_continuousOn (hval.1.mono hsub)
          exact isOpen_ball.sdiff hcomp.isClosed
        have hopen' : IsOpen ((hWin : Set ℂ) ∩ φ ⁻¹' x.1.residual (τ x.1)) :=
          hφ.1.continuousOn.isOpen_inter_preimage hWin.isOpen hres_open
        refine ⟨hopen', inter_subset_left, g ∘ φ, ?_, ?_⟩
        · exact LQGMetric.harmonicOnNhd_comp_holo hres_open hopen' hgharm
            (hφ.1.mono inter_subset_left) (fun z hz => hz.2)
        · intro ψ hψ
          have hts_push : tsupport (confPushTest hφ ψ : ℂ → ℝ) ⊆ x.1.residual (τ x.1) :=
            (InteractingSLE.WangWu.tsupport_confPushTest_subset hφ ψ).trans
              ((image_mono hψ).trans fun y hy => by
                obtain ⟨z, hz, rfl⟩ := hy
                exact hz.2)
          rw [distPullback_apply, hgrep (confPushTest hφ ψ) hts_push,
            integral_mul_confPushTest hφ ψ g]
          rfl
      · intro ψ
        have hcf := hGreen.2.2 (confPushTest hφ ψ)
        have heq_lhs : (fun ω : DiskPair => cexp (I * (((distPullback hφ ∘ Prod.snd) ω ψ : ℝ) : ℂ))) =
            fun x : DiskPair => cis (x.2 (confPushTest hφ ψ)) := by
          funext x; unfold cis; simp only [Function.comp_apply, distPullback_apply, mul_comm]
        rw [heq_lhs]
        filter_upwards [hcf, hvalid, hlife] with x hx hval hl
        rw [hx, distPullback_apply]
        congr 1
        -- Conformal invariance of `zeroGFFTestCov` on the open subset `U' = H ∩ φ ⁻¹' residual` → `V' = residual`
        have hres_open : IsOpen (x.1.residual (τ x.1)) := by
          have hcomp : IsCompact (x.1.trace (τ x.1)) := by
            have hsub : Icc (0 : ℝ≥0) (τ x.1) ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < x.1.life} :=
              fun t _ => by simp [hl]
            exact isCompact_Icc.image_of_continuousOn (hval.1.mono hsub)
          exact isOpen_ball.sdiff hcomp.isClosed
        have hU'_open : IsOpen ((hWin : Set ℂ) ∩ φ ⁻¹' x.1.residual (τ x.1)) :=
          hφ.1.continuousOn.isOpen_inter_preimage hWin.isOpen hres_open
        let U' : TopologicalSpace.Opens ℂ := ⟨(hWin : Set ℂ) ∩ φ ⁻¹' x.1.residual (τ x.1), hU'_open⟩
        let V' : TopologicalSpace.Opens ℂ := ⟨x.1.residual (τ x.1), hres_open⟩
        have hφ' : IsConformalBijection φ U' V' := by
          refine ⟨hφ.1.mono inter_subset_left, ?_, hφ.2.injOn.mono inter_subset_left, ?_⟩
          · intro z hz; exact hz.2
          · intro y hy
            have hyD : y ∈ (dWin : Set ℂ) := by
              change y ∈ interior (Metric.ball 0 1)
              rw [isOpen_ball.interior_eq]
              exact hy.1
            obtain ⟨z, hzH, rfl⟩ := hφ.2.surjOn hyD
            exact ⟨z, ⟨hzH, hy⟩, rfl⟩
        have hpair_pos (f : ℂ → ℝ) (hf : f ∈ QuantumZipper.zeroSpace (V' : Set ℂ)) :
            ∫ y, f y ∂QuantumZipper.testMeasPos (confPushTest hφ ψ) =
              ∫ y, f y ∂((QuantumZipper.testMeasPos ψ).restrict U' |>.map φ) := by
          haveI : IsFiniteMeasure (QuantumZipper.testMeasPos ψ) :=
            (QuantumZipper.K3.isGoodMeas_withDensity ψ.continuous ψ.hasCompactSupport).1
          have h1 := integral_pos_transport_measure hφ ψ f hf.1.continuous
          have hae_U : AEMeasurable φ ((QuantumZipper.testMeasPos ψ).restrict (hWin : Set ℂ)) :=
            ContinuousOn.aemeasurable hφ.1.continuousOn hWin.isOpen.measurableSet
          have hae_U' : AEMeasurable φ ((QuantumZipper.testMeasPos ψ).restrict (U' : Set ℂ)) :=
            ContinuousOn.aemeasurable hφ'.1.continuousOn U'.isOpen.measurableSet
          rw [h1, integral_map hae_U hf.1.continuous.aestronglyMeasurable,
            integral_map hae_U' hf.1.continuous.aestronglyMeasurable]
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hWin.isOpen.measurableSet
            (inter_subset_left : (U' : Set ℂ) ⊆ hWin) fun z hz => ?_
          have hnot : φ z ∉ (V' : Set ℂ) := fun h => hz.2 ⟨hz.1, h⟩
          exact image_eq_zero_of_notMem_tsupport fun hh => hnot (hf.2.2 hh)
        have hpair_neg (f : ℂ → ℝ) (hf : f ∈ QuantumZipper.zeroSpace (V' : Set ℂ)) :
            ∫ y, f y ∂QuantumZipper.testMeasNeg (confPushTest hφ ψ) =
              ∫ y, f y ∂((QuantumZipper.testMeasNeg ψ).restrict U' |>.map φ) := by
          haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg ψ) :=
            (QuantumZipper.K3.isGoodMeas_withDensity ψ.continuous.neg ψ.hasCompactSupport.neg).1
          have h1 := integral_neg_transport_measure hφ ψ f hf.1.continuous
          have hae_U : AEMeasurable φ ((QuantumZipper.testMeasNeg ψ).restrict (hWin : Set ℂ)) :=
            ContinuousOn.aemeasurable hφ.1.continuousOn hWin.isOpen.measurableSet
          have hae_U' : AEMeasurable φ ((QuantumZipper.testMeasNeg ψ).restrict (U' : Set ℂ)) :=
            ContinuousOn.aemeasurable hφ'.1.continuousOn U'.isOpen.measurableSet
          rw [h1, integral_map hae_U hf.1.continuous.aestronglyMeasurable,
            integral_map hae_U' hf.1.continuous.aestronglyMeasurable]
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hWin.isOpen.measurableSet
            (inter_subset_left : (U' : Set ℂ) ⊆ hWin) fun z hz => ?_
          have hnot : φ z ∉ (V' : Set ℂ) := fun h => hz.2 ⟨hz.1, h⟩
          exact image_eq_zero_of_notMem_tsupport fun hh => hnot (hf.2.2 hh)
        haveI : IsFiniteMeasure (QuantumZipper.testMeasPos ψ) :=
          (QuantumZipper.K3.isGoodMeas_withDensity ψ.continuous ψ.hasCompactSupport).1
        haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg ψ) :=
          (QuantumZipper.K3.isGoodMeas_withDensity ψ.continuous.neg ψ.hasCompactSupport.neg).1
        haveI : IsFiniteMeasure (QuantumZipper.testMeasPos (confPushTest hφ ψ)) :=
          (QuantumZipper.K3.isGoodMeas_withDensity (confPushTest hφ ψ).continuous (confPushTest hφ ψ).hasCompactSupport).1
        haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg (confPushTest hφ ψ)) :=
          (QuantumZipper.K3.isGoodMeas_withDensity (confPushTest hφ ψ).continuous.neg (confPushTest hφ ψ).hasCompactSupport.neg).1
        have hpair_add {μ₁ μ₂ μ₁' μ₂' : Measure ℂ}
            [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₁'] [IsFiniteMeasure μ₂']
            (h1 : ∀ f ∈ QuantumZipper.zeroSpace (V' : Set ℂ),
              ∫ y, f y ∂μ₁' = ∫ y, f y ∂((μ₁.restrict U').map φ))
            (h2 : ∀ f ∈ QuantumZipper.zeroSpace (V' : Set ℂ),
              ∫ y, f y ∂μ₂' = ∫ y, f y ∂((μ₂.restrict U').map φ)) :
            ∀ f ∈ QuantumZipper.zeroSpace (V' : Set ℂ),
              ∫ y, f y ∂(μ₁' + μ₂') = ∫ y, f y ∂(((μ₁ + μ₂).restrict U').map φ) := by
          intro f hf
          have hae₁ : AEMeasurable φ (μ₁.restrict U') :=
            ContinuousOn.aemeasurable hφ'.1.continuousOn U'.isOpen.measurableSet
          have hae₂ : AEMeasurable φ (μ₂.restrict U') :=
            ContinuousOn.aemeasurable hφ'.1.continuousOn U'.isOpen.measurableSet
          rw [Measure.restrict_add, AEMeasurable.map_add₀ hae₁ hae₂,
            integral_add_measure (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)
              (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1),
            integral_add_measure (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)
              (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1),
            h1 f hf, h2 f hf]
        change QuantumZipper.zeroGFFTestCov (V' : Set ℂ) (confPushTest hφ ψ) (confPushTest hφ ψ) =
          QuantumZipper.zeroGFFTestCov (U' : Set ℂ) ψ ψ
        unfold QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov
        rw [dualNormSq_transport hφ' (hpair_add hpair_pos hpair_pos),
          dualNormSq_transport hφ' (hpair_add hpair_pos hpair_neg),
          dualNormSq_transport hφ' (hpair_add hpair_neg hpair_pos),
          dualNormSq_transport hφ' (hpair_add hpair_neg hpair_neg),
          dualNormSq_transport hφ' hpair_pos,
          dualNormSq_transport hφ' hpair_neg]
    -- Monotonicity of `ProjectionTest`: `dom ⊆ residual` a.e.
    intro n v hv u
    filter_upwards [hPT_res n v hv u, hclopen] with x hx hcl hsupp
    exact hx fun i => (hsupp i).trans (inter_subset_inter_right _ (preimage_mono hcl.2.1))
  -- Clause 2: conditional characteristic function on `tsupport φ ⊆ x.1.dom (τ x.1)`
  refine ⟨hPT, fun φ => ?_⟩
  filter_upwards [hGreen.2.2 φ, hclopen] with x hx hcl hsupp
  rw [hx, hcl.2.2.2.1 φ hsupp]
  congr 1
  exact zeroGFFTestCov_eq_of_isClopen_general hcl.1 hcl.2.1 hcl.2.2.1
    fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hsupp h)

end IGBlueprint.Lib.N24_1
