import IGBlueprint.Lib.N30_4FinEneDet
import IGBlueprint.SurveyKernels

/-!
# Node 30.4, energy away from the observed set: membership in the Dirichlet space

* `exists_approx`: tests `-Δf/2π` are dense for the Dirichlet norm.
* `rep_of_limits`: if the pairings of a distribution with cut errors tend to zero, then the cut harmonic function is an
  element of the Dirichlet space of `U`.
* `member_of_rep`: then `(1 - g) u` is in the Dirichlet space of `A` for every plateau `g` near `U \ A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N30_4FinEne

open IGBlueprint IGBlueprint.Lib.N26_1Fin QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open N30_2MultiplierRiesz N30_2CompletedMultiplier N30_2PlateProjection N30_2AmbientCov N30_2EnergyTesting

variable {U A : Window}

theorem exists_approx (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (φ : Test U) :
    ∃ f : ℕ → zsSub (U : Set ℂ), ∀ n, ‖testVector (φ - cmTestOn (f n))‖ ≤ (1 / 2 : ℝ) ^ n := by
  have h : ∀ n : ℕ, ∃ f : zsSub (U : Set ℂ), dist (testVector φ) (gradLin U f) < (1 / 2 : ℝ) ^ n := fun n =>
    (denseRange_gradLin U).exists_dist_lt _ (by positivity)
  choose f hf using h
  refine ⟨f, fun n => ?_⟩
  rw [tv_sub hne hU, tv_lap hU, ← dist_eq_norm]
  exact (hf n).le

/-- Cutting a test is bounded for the Dirichlet norm. -/
theorem tv_cut (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {ψ : ℂ → ℝ} (hψ : Sm ψ)
    (hc : HasCompactSupport (fderiv ℝ ψ)) {P : ℝ} (hP : 0 ≤ P) (hv : ∀ z, |ψ z| ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Test U, ‖testVector (cutoffTest ψ hψ φ)‖ ≤ C * ‖testVector φ‖ :=
  ⟨‖(mulGrad U ψ hψ).adjoint‖, norm_nonneg _, fun φ => by
    rw [← adjoint_mulGrad_test hne hU hψ hc hP hv]
    exact ContinuousLinearMap.le_opNorm _ _⟩

/-- **The cut harmonic function is in the Dirichlet space of `U`.** -/
theorem rep_of_limits (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hAU : A ≤ U) {T : Fld U} {u ψ : ℂ → ℝ}
    (hu : Harmonic (points A) u) (hT : Represents T (points A) u) (hψ : Sm ψ) (hs : tsupport ψ ∩ points U ⊆ points A)
    (hc : HasCompactSupport (fderiv ℝ ψ)) (hcU : tsupport (fderiv ℝ ψ) ⊆ points U) {f : ℕ × ℕ → ℕ → zsSub (U : Set ℂ)}
    (hf : ∀ j n, ‖testVector (distGen U j - cmTestOn (f j n))‖ ≤ (1 / 2 : ℝ) ^ n)
    (hlim : ∀ j, Tendsto (fun n => T (cutoffTest ψ hψ (distGen U j - cmTestOn (f j n)))) atTop (𝓝 0)) :
    ∃ v : gradClosure (U : Set ℂ) (zeroSpace U), EnergyRep v fun z => ψ z * u z := by
  obtain ⟨ρ, hρ⟩ := exists_source hne hU hAU hu hψ hs hc hcU
  have hcut : ∀ φ : Test U, T (cutoffTest ψ hψ φ) = ∫ z, (ψ z * u z) * φ z := fun φ => by
    rw [hT _ fun z hz => hs ⟨tsupport_mul_subset_left hz, φ.tsupport_subset (tsupport_mul_subset_right hz)⟩]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show u z * (ψ z * φ z) = _
    ring
  have hq : ContinuousOn (fun z => ψ z * u z) U := fun z hz => by
    by_cases h : z ∈ tsupport ψ
    · exact (hψ.continuous.continuousAt.mul (hu z (hs ⟨h, hz⟩)).1.continuousAt).continuousWithinAt
    · refine ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with w hw
      rw [hw]; exact zero_mul _
  refine ⟨testVector ρ, N30_2EnergyTestFamily.energyRep_of_distGen hne hU hq fun j => ?_⟩
  rw [← hcut]
  have h1 : ∀ n, T (cutoffTest ψ hψ (distGen U j - cmTestOn (f j n))) =
      T (cutoffTest ψ hψ (distGen U j)) - ⟪testVector (cmTestOn (f j n)), testVector ρ⟫ := fun n => by
    have e : cutoffTest ψ hψ (distGen U j - cmTestOn (f j n)) =
        cutoffTest ψ hψ (distGen U j) - cutoffTest ψ hψ (cmTestOn (f j n)) :=
      test_ext fun z => mul_sub (ψ z) _ _
    rw [e, map_sub, hcut (cmTestOn (f j n)), hρ, tv_lap hU, real_inner_comm, tv_inner hne hU]
  have h2 : Tendsto (fun n => testVector (distGen U j - cmTestOn (f j n))) atTop (𝓝 0) :=
    squeeze_zero_norm (hf j) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h3 : Tendsto (fun n => ⟪testVector (cmTestOn (f j n)), testVector ρ⟫) atTop
      (𝓝 ⟪testVector (distGen U j), testVector ρ⟫) := by
    have h4 := Filter.Tendsto.inner (𝕜 := ℝ) (h2.const_sub (testVector (distGen U j)))
      (tendsto_const_nhds (x := testVector ρ))
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    rw [tv_sub hne hU, sub_sub_cancel]
  have h5 := (tendsto_const_nhds (x := T (cutoffTest ψ hψ (distGen U j)))).sub h3
  have h6 := tendsto_nhds_unique ((hlim j).congr h1) h5
  linarith

/-- **Away from the wall.** -/
theorem member_of_rep (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hAU : A ≤ U) {u ψ g : ℂ → ℝ}
    (hu : Harmonic (points A) u) (hψ : Sm ψ) {O : Set ℂ} (hO : IsCompact (closure O)) (hOU : closure O ⊆ points U)
    (h1 : EqOn ψ 1 Oᶜ) {v : gradClosure (U : Set ℂ) (zeroSpace U)} (hr : EnergyRep v fun z => ψ z * u z)
    (hg : plateau (points U \ points A) U g 1) : dirichletMember A fun z => (1 - g z) * u z := by
  obtain ⟨g1, g2, g3, V, hV, hKV, hgV⟩ := hg
  set β : ℂ → ℝ := fun z => 1 - g z with hβ
  have hβs : Sm β := contDiff_const.sub g1
  have hβc : HasCompactSupport (fderiv ℝ β) := by
    have he : fderiv ℝ β = fun z => -(fderiv ℝ g z) := funext fun z => fderiv_const_sub (1 : ℝ)
    rw [he]
    exact (g2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => -L) (by simp)
  have hβA : tsupport β ∩ points U ⊆ points A := fun z hz => by
    by_contra hzA
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz.1
    filter_upwards [hV.mem_nhds (hKV ⟨hz.2, hzA⟩)] with w hw
    show 1 - g w = 0
    rw [hgV hw, sub_self]
  obtain ⟨P, hP⟩ := g2.exists_bound_of_continuous g1.continuous
  have hβb : ∀ z, |β z| ≤ 1 + |P| := fun z => by
    have h2 := (hP z).trans (le_abs_self P)
    rw [Real.norm_eq_abs] at h2
    calc |1 - g z| ≤ |1| + |g z| := abs_sub _ _
      _ ≤ _ := by rw [abs_one]; linarith
  set C := ‖mulGrad U β hβs‖ with hC
  -- the part near the wall
  let θ : ℂ → ℝ := fun z => β z * (1 - ψ z)
  have hθs : Sm θ := hβs.mul (contDiff_const.sub hψ)
  have hθO : tsupport θ ⊆ closure O := by
    refine tsupport_mul_subset_right.trans (closure_mono fun z hz => ?_)
    by_contra hzO
    refine hz ?_
    show 1 - ψ z = 0
    rw [h1 hzO]; exact sub_self _
  have hθA : tsupport θ ⊆ points A := fun z hz => hβA ⟨tsupport_mul_subset_left hz, hOU (hθO hz)⟩
  let F : zsSub (A : Set ℂ) := ⟨fun z => θ z * u z, smooth_cut hu hθs hθA,
    (show HasCompactSupport θ from hO.of_isClosed_subset (isClosed_tsupport _) hθO).mul_right, tsupport_mul_subset_left.trans hθA⟩
  refine ⟨(C * ‖v‖ + ‖gradFeat (A : Set ℂ) F.1‖) ^ 2, sq_nonneg _, fun φ => ?_⟩
  let φ' : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAU⟩
  have hG : greenCov (points A) φ φ = ‖ambientRiesz A φ'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← greenCov_eq hU hAU φ' φ']; rfl
  -- the pairing with the cut test
  have hw : ‖testVector (cutoffTest β hβs φ')‖ ≤ C * ‖ambientRiesz A φ'‖ := by
    set w := testVector (cutoffTest β hβs φ')
    have key : ∀ y : gradClosure (U : Set ℂ) (zeroSpace U), ⟪w, y⟫ ≤ C * ‖ambientRiesz A φ'‖ * ‖y‖ := fun y => by
      refine (denseRange_gradLin U).induction_on y ?_ fun f => ?_
      · exact isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
      have hfA : (testMul U β hβs f).1 ∈ zeroSpace (A : Set ℂ) :=
        ⟨(testMul U β hβs f).2.1, (testMul U β hβs f).2.2.1, fun z hz =>
          hβA ⟨tsupport_mul_subset_left hz, f.2.2.2 (tsupport_mul_subset_right hz)⟩⟩
      have e1 : ⟪w, gradLin U f⟫ = ⟪ambientRiesz A φ', gradFeat (A : Set ℂ) (testMul U β hβs f).1⟫ := by
        rw [tv_inner hne hU, inner_aR hU hAU φ' hfA]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show f.1 z * (β z * φ z) = β z * f.1 z * φ z
        ring
      have e2 : ‖gradFeat (A : Set ℂ) (testMul U β hβs f).1‖ ≤ C * ‖gradLin U f‖ := by
        have e3 : ‖gradFeat (A : Set ℂ) (testMul U β hβs f).1‖ = ‖mulGrad U β hβs (gradLin U f)‖ := by
          rw [actual_mulGrad_test hne hU hβs hβc (by positivity) hβb]
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [← energy_eq_norm hfA, N30_2LocalEnergySpace.norm_gradLin_sq]
          exact (N30_2Around.energy_of_tsupport hfA.2.2).trans (N30_2Around.energy_of_tsupport (testMul U β hβs f).2.2.2).symm
        rw [e3]
        exact ContinuousLinearMap.le_opNorm _ _
      rw [e1]
      refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left e2 (norm_nonneg _)).trans_eq ?_)
      ring
    have h2 := key w
    rw [real_inner_self_eq_norm_mul_norm] at h2
    rcases (norm_nonneg w).eq_or_lt with h3 | h3
    · rw [← h3]; positivity
    · exact le_of_mul_le_mul_right h2 h3
  have e1 : ∫ z, (β z * u z) * φ z = ⟪testVector (cutoffTest β hβs φ'), v⟫ + ⟪ambientRiesz A φ', gradFeat (A : Set ℂ) F.1⟫ := by
    rw [hr, inner_aR hU hAU φ' F.2]
    have i2 : Integrable fun z => F.1 z * φ' z := integrable_mul φ' F.2.1.continuous
    have i1 : Integrable fun z => (ψ z * u z) * cutoffTest β hβs φ' z := by
      have i3 : Integrable fun z => u z * φ z := by
        refine N30_2EnergyLocalRep.integrable_mul_test (U := A) (fun z hz => (hu z hz).1.continuousAt.continuousWithinAt) φ
      refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ)
        (ContinuousOn.integrableOn_compact φ.hasCompactSupport.isCompact ?_) fun z hz => ?_
      · refine ContinuousOn.mul (hψ.continuous.continuousOn.mul fun z hz =>
          (hu z (φ.tsupport_subset hz)).1.continuousAt.continuousWithinAt) (cutoffTest β hβs φ').continuous.continuousOn
      · show _ * (β z * φ z) = 0
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show β z * u z * φ z = ψ z * u z * (β z * φ z) + β z * (1 - ψ z) * u z * φ z
    ring
  have e2 : |∫ z, (β z * u z) * φ z| ≤ (C * ‖v‖ + ‖gradFeat (A : Set ℂ) F.1‖) * ‖ambientRiesz A φ'‖ := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have a1 := abs_real_inner_le_norm (testVector (cutoffTest β hβs φ')) v
    have a2 := abs_real_inner_le_norm (ambientRiesz A φ') (gradFeat (A : Set ℂ) F.1)
    have a3 := mul_le_mul_of_nonneg_right hw (norm_nonneg v)
    nlinarith
  rw [hG, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) e2 2

end IGBlueprint.Lib.N30_4FinEne
