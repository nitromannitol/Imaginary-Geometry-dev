import IGBlueprint.Lib.PrintedP2dDefs
import IGBlueprint.Lib.PrintedP2dAnn
import IGBlueprint.Lib.PrintedP2dNon
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N22_1GroundSource

/-!
# Theorem 1.6 in a proper domain: the values on the curve

In a domain the conditional mean off the line is the grounded mean of the seed. It differs from the
mean of the seed in the plane by a function which tends to `0` at every point of the line. So the
values on the line are those of the plane mean, which in the disk chart are the two angles.

That the values are the two angles is meant on the outer boundary only. In a bounded component cut
off by the line all that is given is that the two means differ by a function which tends to `0` on
the line; no values of the plane mean are stated there.

The proof uses no conformal map of the domain. The difference of the two means is, against tests,
a limit of the gradient pairings of functions which vanish near the line. Every circle of radius
between `ρ` and `2ρ` about a point at distance `ρ` from the line meets the line, so these functions
are small on average near that point, and the mean value property gives the bound at the point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N30_2AmbientCov IGBlueprint.Lib.N22_1

/-- A smooth radial weight supported between the radii `ρ/4` and `ρ/2`. -/
def ringWeight (ρ : ℝ) (y : ℂ) : ℝ :=
  Real.smoothTransition (‖y‖ ^ 2 / ρ ^ 2 - 1 / 16) *
    Real.smoothTransition (1 / 5 - ‖y‖ ^ 2 / ρ ^ 2)

theorem ringWeight_smooth (ρ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ringWeight ρ) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℂ => ‖y‖ ^ 2 / ρ ^ 2) :=
    (contDiff_norm_sq ℝ).div_const _
  exact (Real.smoothTransition.contDiff.comp (h.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub h))

theorem ringWeight_nonneg (ρ : ℝ) (y : ℂ) : 0 ≤ ringWeight ρ y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem ringWeight_norm (ρ : ℝ) {y z : ℂ} (h : ‖y‖ = ‖z‖) : ringWeight ρ y = ringWeight ρ z := by
  unfold ringWeight
  rw [h]

theorem ringWeight_supp {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ} (h : ringWeight ρ y ≠ 0) :
    ρ / 4 ≤ ‖y‖ ∧ ‖y‖ < ρ / 2 := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : 0 < ‖y‖ ^ 2 / ρ ^ 2 - 1 / 16 := by
    by_contra hc
    exact h (by
      unfold ringWeight
      rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hc), zero_mul])
  have h2 : 0 < 1 / 5 - ‖y‖ ^ 2 / ρ ^ 2 := by
    by_contra hc
    exact h (by
      unfold ringWeight
      rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hc), mul_zero])
  have h3 : ρ ^ 2 / 16 < ‖y‖ ^ 2 := by
    have := (lt_div_iff₀ hρ2).1 (sub_pos.1 h1)
    linarith
  have h4 : ‖y‖ ^ 2 < ρ ^ 2 / 5 := by
    have := (div_lt_iff₀ hρ2).1 (sub_pos.1 h2)
    linarith
  have h0 := norm_nonneg y
  constructor
  · nlinarith
  · nlinarith

theorem ringWeight_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < ringWeight ρ ((ρ / 3 : ℝ) : ℂ) := by
  have h : ‖((ρ / 3 : ℝ) : ℂ)‖ ^ 2 / ρ ^ 2 = 1 / 9 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
    ring
  unfold ringWeight
  rw [h]
  exact mul_pos (Real.smoothTransition.pos_of_pos (by norm_num))
    (Real.smoothTransition.pos_of_pos (by norm_num))

theorem ringWeight_integral_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < ∫ y, ringWeight ρ y := by
  have hc : Continuous (ringWeight ρ) := (ringWeight_smooth ρ).continuous
  have hcs : HasCompactSupport (ringWeight ρ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun y hy => ?_
    by_contra h
    have := (ringWeight_supp hρ h).2
    exact hy (mem_closedBall_zero_iff.2 (by linarith))
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (ringWeight_nonneg ρ)
    (ringWeight_pos hρ).ne'

/-- The square of the gradient features over a set is the energy there. -/
theorem setIntegral_gradFeat_sq {D B : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace D)
    (hB : MeasurableSet B) :
    ∫ q in B ×ˢ (univ : Set (Fin 2)), (gradFeat D f q) ^ 2 ∂gradMeasure D =
      (2 * π)⁻¹ * ∫ y in B, ‖fderiv ℝ f y‖ ^ 2 := by
  have hV := isDNSpace_zeroSpace D
  have hL := memLp_gradVal (hV.smooth f hf) (hV.energy f hf)
  have hae : ∀ᵐ q ∂gradMeasure D, gradFeat D f q = gradVal f q := by
    rw [gradFeat, dif_pos hL]
    exact hL.coeFn_toLp
  have h1 : ∫ q in B ×ˢ (univ : Set (Fin 2)), (gradFeat D f q) ^ 2 ∂gradMeasure D =
      ∫ q in B ×ˢ (univ : Set (Fin 2)), gradVal f q ^ 2 ∂gradMeasure D :=
    integral_congr_ae ((ae_restrict_of_ae hae).mono fun q hq => by
      change (gradFeat D f q) ^ 2 = gradVal f q ^ 2
      rw [hq])
  have hm : (gradMeasure D).restrict (B ×ˢ (univ : Set (Fin 2))) =
      ((volume.restrict D).restrict B).prod Measure.count := by
    unfold gradMeasure
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (fun q => gradVal f q ^ 2)
      (((volume.restrict D).restrict B).prod Measure.count) := by
    rw [← hm]
    exact hL.integrable_sq.restrict
  rw [h1, hm, integral_prod _ hint]
  simp only [integral_count, sum_gradVal_sq]
  rw [integral_const_mul, Measure.restrict_restrict hB]
  congr 1
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := B ∩ D) (t := B) hB
    inter_subset_left fun y hy => ?_).symm
  have hyD : y ∉ D := fun h => hy.2 ⟨hy.1, h⟩
  have h2 : fderiv ℝ f y = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => hyD ?_
    exact hf.2.2 (tsupport_fderiv_subset ℝ h)
  rw [h2, norm_zero]
  ring

/-- **Theorem 1.6 in a domain, the values on the curve.** The grounded mean of a seed is, off the
line, a harmonic function which differs from the mean of the seed in the plane by a function
tending to `0` at every point of the line. -/
theorem curve_values_of_grounded (p : Seed) (e : PlaneRay) (s : ℝ) (he : e.geometricTo s)
    {U : Window} (hU : Greenian U) (hK : e.trace s ⊆ points U) (m : ℂ → ℝ)
    (hm : Harmonic (points U) m) (M : Fld U) (hM : e.grounded p m s M) :
    CurveValues e p s M := by
  -- the line up to time `s` is a compact connected set which is more than a point
  set K := e.trace s with hKdef
  have hKcl : IsClosed K := Lib.N21_3.isClosed_trace e s he.1 he.2.2.1
  have hKc : IsCompact K := by
    obtain ⟨S, hS⟩ := (atBot_basis.tendsto_iff Metric.nhds_basis_ball).1 he.1 1 one_pos
    have h1 : IsCompact (e.η '' Icc (min S s) s) :=
      isCompact_Icc.image_of_continuousOn (he.2.2.1.mono Icc_subset_Iic_self)
    refine Metric.isCompact_of_isClosed_isBounded hKcl ?_
    refine ((isBounded_ball (x := (0 : ℂ)) (r := 1)).union h1.isBounded).subset ?_
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact Or.inl (mem_ball_self one_pos)
    · rcases le_total t (min S s) with h | h
      · exact Or.inl (hS.2 t (h.trans (min_le_left _ _)))
      · exact Or.inr ⟨t, ⟨h, ht⟩, rfl⟩
  have hKconn : IsPreconnected K := by
    have h1 : IsPreconnected (e.η '' Iic s) := isPreconnected_Iic.image _ he.2.2.1
    refine h1.subset_closure (fun z hz => mem_insert_of_mem _ hz) ?_
    rintro z (rfl | hz)
    · refine mem_closure_of_tendsto he.1 ?_
      filter_upwards [eventually_le_atBot s] with t ht
      exact mem_image_of_mem _ ht
    · exact subset_closure hz
  have h0K : (0 : ℂ) ∈ K := mem_insert _ _
  have hKfar : ∀ w ∈ K, ∃ z0 ∈ K, z0 ≠ w := by
    intro w _
    by_cases hw : w = 0
    · obtain ⟨z, hz, hz0⟩ := Non.exists_ne_zero (he.2.2.2 s le_rfl).2.1.1 h0K
      exact ⟨z, hz, hw ▸ hz0⟩
    · exact ⟨0, h0K, Ne.symm hw⟩
  -- the harmonic function off the line
  let D : Window := ⟨points U \ K, U.isOpen.sdiff hKcl⟩
  have hDU : D ≤ U := fun z hz => hz.1
  have hD : points D = points U \ e.trace s := rfl
  obtain ⟨g, hg, hRep⟩ := grounded_represents_harmonic (e := e) (U := U) (D := D) p s hU.2 hDU hD
    hm hKc hK hM
  refine ⟨g, hg, hRep, fun w hwK => ?_⟩
  change Tendsto (fun y => g y - e.mean p s y) (𝓝[points D] w) (𝓝 0)
  -- the cutoff and its source
  have hwU : w ∈ points U := hK hwK
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open U.isOpen hK
  obtain ⟨ψ, -, hOne⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := U)
    (hKc.cthickening (r := δ)) hδU
  have hPlateau : plateau K U ψ 1 :=
    ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset, thickening δ K, isOpen_thickening,
      self_subset_thickening hδ _, fun z hz => hOne (thickening_subset_cthickening _ _ hz)⟩
  obtain ⟨S, hS, -⟩ := sourceTerm_test p s hm hM.1 hKcl hK hPlateau
  set F : GradSpace (points D) := ambientRiesz D S with hFdef
  -- approximation of the source in energy by functions vanishing near the line
  have hV := isDNSpace_zeroSpace (points D)
  have happ : ∃ f : ℕ → ℂ → ℝ, (∀ n, f n ∈ zeroSpace (points D)) ∧
      Tendsto (fun n => gradFeat (points D) (f n)) atTop (𝓝 F) := by
    have h1 : F ∈ closure (gradFeat (points D) '' zeroSpace (points D)) := by
      have h2 : F ∈ gradClosure D (zeroSpace D) := ambientRiesz_mem D S
      have h3 : (Submodule.span ℝ (gradFeat (points D) '' zeroSpace (points D)) : Set _) ⊆
          gradFeat (points D) '' zeroSpace (points D) := by
        intro x hx
        refine Submodule.span_induction (p := fun x _ =>
          x ∈ gradFeat (points D) '' zeroSpace (points D)) (fun x hx => hx) ?_ ?_ ?_ hx
        · exact ⟨0, hV.zero_mem, gradFeat_zero hV⟩
        · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, hV.add_mem a ha b hb, gradFeat_add hV ha hb⟩
        · rintro c _ _ ⟨a, ha, rfl⟩
          exact ⟨c • a, hV.smul_mem c a ha, gradFeat_smul hV c ha⟩
      exact closure_mono h3 h2
    have h4 : ∀ n : ℕ, ∃ f ∈ zeroSpace (points D),
        dist F (gradFeat (points D) f) < 1 / (n + 1) := by
      intro n
      obtain ⟨x, ⟨f, hf, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 h1 (1 / (n + 1)) (by positivity)
      exact ⟨f, hf, hd⟩
    choose f hf hfd using h4
    refine ⟨f, hf, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    exact (dist_comm _ _).trans_le (hfd n).le
  obtain ⟨f, hf, hflim⟩ := happ
  -- the energy of `F` near `w`
  set SB : ℝ → Set (ℂ × Fin 2) := fun r => ball w r ×ˢ (univ : Set (Fin 2)) with hSB
  have hsmall : Tendsto (fun y => ∫ q in SB (3 * dist y w), (F q) ^ 2 ∂gradMeasure D)
      (𝓝[points D] w) (𝓝 0) := by
    refine (Lp.memLp F).integrable_sq.tendsto_setIntegral_nhds_zero ?_
    have h1 : ∀ r : ℝ, gradMeasure D (SB r) ≤ volume (ball w r) * 2 := by
      intro r
      unfold gradMeasure
      rw [hSB, Measure.prod_prod]
      refine mul_le_mul' (Measure.restrict_apply_le _ _) ?_
      rw [Measure.count_univ]
      simp
    have h2 : Tendsto (fun y : ℂ => volume (ball w (3 * dist y w)) * 2) (𝓝[points D] w) (𝓝 0) := by
      have h3 : Tendsto (fun y : ℂ => ENNReal.ofReal (3 * dist y w) ^ 2 * NNReal.pi * 2)
          (𝓝[points D] w) (𝓝 (ENNReal.ofReal (3 * dist w w) ^ 2 * NNReal.pi * 2)) := by
        have h4 : Continuous (fun y : ℂ => ENNReal.ofReal (3 * dist y w)) :=
          ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.dist continuous_const))
        refine ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const ?_ ?_) (Or.inr (by norm_num))
        · exact (ENNReal.Tendsto.pow (h4.tendsto w)).mono_left nhdsWithin_le_nhds
        · exact Or.inr ENNReal.coe_ne_top
      rw [dist_self, mul_zero, ENNReal.ofReal_zero, zero_pow two_ne_zero, zero_mul, zero_mul] at h3
      refine h3.congr fun y => ?_
      rw [Complex.volume_ball]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
      fun y => h1 _
  -- the bound at a point near `w`
  obtain ⟨z0, hz0K, hz0w⟩ := hKfar w hwK
  set r0 : ℝ := min (δ / 2) (dist z0 w / 3) with hr0
  have hr0pos : 0 < r0 := lt_min (half_pos hδ) (by
    have := dist_pos.2 hz0w
    linarith)
  have hbound : ∀ᶠ x in 𝓝[points D] w, ‖g x - e.mean p s x‖ ≤
      40 * Real.sqrt (2 * π * ∫ q in SB (3 * dist x w), (F q) ^ 2 ∂gradMeasure D) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds w hr0pos)] with x hxD hxw
    rw [mem_ball] at hxw
    set ρ : ℝ := infDist x K with hρdef
    have hρ : 0 < ρ := (hKcl.notMem_iff_infDist_pos ⟨0, h0K⟩).1 hxD.2
    have hρw : ρ ≤ dist x w := infDist_le_dist_of_mem hwK
    have hxr : dist x w < δ / 2 := hxw.trans_le (min_le_left _ _)
    have hxz : dist x w < dist z0 w / 3 := hxw.trans_le (min_le_right _ _)
    have hxw0 : 0 < dist x w := hρ.trans_le hρw
    -- the neighbourhood of `x` on which the difference is harmonic
    set V : Set ℂ := points D ∩ ball w (2 * dist x w) with hVdef
    have hVo : IsOpen V := D.isOpen.inter isOpen_ball
    have hball : closedBall x (ρ / 2) ⊆ V := by
      intro z hz
      rw [mem_closedBall] at hz
      have hzw : dist z w < 2 * dist x w := by
        linarith [dist_triangle z x w]
      have hzK : z ∉ K := by
        intro h
        have := infDist_le_dist_of_mem (x := x) h
        rw [dist_comm] at hz
        linarith
      refine ⟨⟨?_, hzK⟩, mem_ball.2 hzw⟩
      apply hδU
      refine mem_cthickening_of_dist_le z w δ K hwK ?_
      linarith
    have hVth : ∀ z ∈ V, ψ z = 1 := by
      intro z hz
      refine hOne (mem_cthickening_of_dist_le z w δ K hwK ?_)
      have := mem_ball.1 hz.2
      linarith
    set P : ℂ → ℝ := fun z => g z - e.mean p s z with hPdef
    have hP : InnerProductSpace.HarmonicOnNhd P V := by
      intro z hz
      exact (hg z hz.1).sub (hM.1.1 z hz.1.2)
    -- the radial test about `x`
    set χ : ℂ → ℝ := fun z => ringWeight ρ (z - x) with hχ
    have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ :=
      (ringWeight_smooth ρ).comp (contDiff_id.sub contDiff_const)
    have hχsupp : tsupport χ ⊆ closedBall x (ρ / 2) := by
      refine closure_minimal (fun z hz => ?_) isClosed_closedBall
      have h := (ringWeight_supp hρ (show ringWeight ρ (z - x) ≠ 0 from hz)).2
      rw [mem_closedBall, dist_eq_norm]
      exact h.le
    have hχc : HasCompactSupport χ :=
      (isCompact_closedBall x (ρ / 2)).of_isClosed_subset (isClosed_tsupport χ) hχsupp
    have hχD : tsupport χ ⊆ points D := (hχsupp.trans hball).trans inter_subset_left
    let φ : Test U := ⟨χ, hχs, hχc, hχD.trans (fun z hz => hz.1)⟩
    have hφD : tsupport φ ⊆ points D := hχD
    -- the identity against the radial test
    have hid : ∫ z, P z * χ z = greenCov (points D) S φ := by
      have hsupp : Function.support χ ⊆ V := (subset_tsupport χ).trans (hχsupp.trans hball)
      have hint (u : ℂ → ℝ) (hu : ContinuousOn u (points D)) : Integrable (fun z => u z * χ z) := by
        have h1 : ContinuousOn (fun z => u z * χ z) (tsupport χ) :=
          (hu.mono hχD).mul hχs.continuous.continuousOn
        refine (h1.integrableOn_compact hχc).integrable_of_forall_notMem_eq_zero fun z hz => ?_
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      have hgc : ContinuousOn g (points D) := fun z hz =>
        (hg z hz).1.continuousAt.continuousWithinAt
      have hbc : ContinuousOn (m + ψ * (e.mean p s - m) : ℂ → ℝ) (points D) := by
        intro z hz
        have h1 : ContinuousAt m z := (hm z hz.1).1.continuousAt
        have h2 : ContinuousAt (e.mean p s) z := (hM.1.1 z hz.2).1.continuousAt
        exact (h1.add (ψ.contDiff.continuous.continuousAt.mul (h2.sub h1))).continuousWithinAt
      have h1 : ∫ z, g z * χ z = M φ := (hRep φ hφD).symm
      have h2 := hM.2 ψ hPlateau φ (hD ▸ hφD)
      have h3 : ∫ z, P z * χ z =
          (∫ z, g z * χ z) - ∫ z, (m + ψ * (e.mean p s - m) : ℂ → ℝ) z * χ z := by
        rw [← integral_sub (hint g hgc) (hint _ hbc)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ Function.support χ
        · have h4 := hVth z (hsupp hz)
          change (g z - e.mean p s z) * χ z =
            g z * χ z - (m z + ψ z * (e.mean p s z - m z)) * χ z
          rw [h4]
          ring
        · rw [Function.notMem_support] at hz
          simp [hz]
      rw [h3, h1, h2, ← hS, ← hD]
      unfold against
      change _ + greenCov (points D) S φ - _ = _
      exact add_sub_cancel_left _ _
    -- the limit of the pairings
    have hpos : ∃ h ∈ zeroSpace (points D), 0 < dirichletEnergyOn D h := by
      have hχ0 : χ ∈ zeroSpace (points D) := ⟨hχs, hχc, hχD⟩
      refine ⟨χ, hχ0, ?_⟩
      have h1 : 0 ≤ dirichletEnergyOn D χ := energy_nonneg _ _
      refine lt_of_le_of_ne h1 fun h2 => ?_
      have h3 : ∀ z, fderiv ℝ χ z = 0 := by
        have hc : Continuous fun z => ‖fderiv ℝ χ z‖ ^ 2 :=
          ((hχs.continuous_fderiv (by simp)).norm).pow 2
        have h4 : ∫ z in points D, ‖fderiv ℝ χ z‖ ^ 2 = 0 := by
          have h5 := h2.symm
          unfold dirichletEnergyOn at h5
          exact (mul_eq_zero.1 h5).resolve_left (inv_ne_zero (by positivity))
        intro z
        by_contra hz
        have hzD : z ∈ points D := by
          have h6 : z ∈ tsupport χ := by
            by_contra h7
            exact hz (image_eq_zero_of_notMem_tsupport fun h => h7 (tsupport_fderiv_subset ℝ h))
          exact hχD h6
        have h7 : 0 < ∫ z in points D, ‖fderiv ℝ χ z‖ ^ 2 := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
            ((isDNSpace_zeroSpace (points D)).energy χ hχ0)]
          have h8 : IsOpen (Function.support (fun z => ‖fderiv ℝ χ z‖ ^ 2) ∩ points D) :=
            hc.isOpen_support.inter D.isOpen
          exact h8.measure_pos volume ⟨z, by
            simpa using hz, hzD⟩
        exact h7.ne' h4
      have h9 : χ (x + ((ρ / 3 : ℝ) : ℂ)) = χ (x + (ρ : ℂ)) :=
        is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hχs.differentiable (by simp)) h3 _ _
      have h10 : χ (x + ((ρ / 3 : ℝ) : ℂ)) = ringWeight ρ ((ρ / 3 : ℝ) : ℂ) := by
        change ringWeight ρ (x + _ - x) = _
        rw [add_sub_cancel_left]
      have h11 : χ (x + (ρ : ℂ)) = 0 := by
        change ringWeight ρ (x + _ - x) = 0
        rw [add_sub_cancel_left]
        by_contra h
        have h12 := (ringWeight_supp hρ h).2
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at h12
        linarith
      exact (ringWeight_pos hρ).ne' (h10.symm.trans (h9.trans h11))
    have hlim : Tendsto (fun n => ∫ z, f n z * χ z) atTop (𝓝 (greenCov (points D) S φ)) := by
      have h1 (n : ℕ) : ∫ z, f n z * χ z = ⟪ambientRiesz D φ, gradFeat D (f n)⟫ :=
        (inner_ambientRiesz_gradFeat hU.2 hDU hpos φ (hf n)).symm
      have h2 : greenCov (points D) S φ = ⟪ambientRiesz D φ, F⟫ := by
        change zeroGFFTestCov D S φ = _
        rw [ambient_cov_eq_inner hU.2 hDU, real_inner_comm, hFdef]
      rw [h2]
      simp only [h1]
      exact tendsto_const_nhds.inner hflim
    -- the bound for each approximation
    have hzero : ∀ n, ∀ r ∈ Icc ρ (2 * ρ), ∃ θ ∈ Ioc (-π) π, f n (x + circleMap 0 r θ) = 0 := by
      intro n r hr
      obtain ⟨z1, hz1K, hz1⟩ := hKc.exists_infDist_eq_dist ⟨0, h0K⟩ x
      have hz0x : 2 * ρ ≤ dist x z0 := by
        have h1 := dist_triangle z0 x w
        rw [dist_comm z0 x] at h1
        linarith
      have h1 : IsPreconnected ((fun z => dist x z) '' K) :=
        hKconn.image _ (continuous_const.dist continuous_id).continuousOn
      have h2 : r ∈ (fun z => dist x z) '' K :=
        h1.ordConnected.out ⟨z1, hz1K, hz1.symm⟩ ⟨z0, hz0K, rfl⟩ ⟨hr.1, hr.2.trans hz0x⟩
      obtain ⟨z, hzK, hzr⟩ := h2
      refine ⟨(z - x).arg, Complex.arg_mem_Ioc _, ?_⟩
      have h3 : x + circleMap 0 r (z - x).arg = z := by
        have h4 : ‖z - x‖ = r := by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact hzr
        rw [circleMap_zero, ← h4, Complex.norm_mul_exp_arg_mul_I]
        ring
      rw [h3]
      exact image_eq_zero_of_notMem_tsupport fun h => ((hf n).2.2 h).2 hzK
    have hest (n : ℕ) : |∫ z, f n z * χ z| ≤
        40 * Real.sqrt (2 * π * ∫ q in SB (3 * dist x w), (gradFeat D (f n) q) ^ 2
          ∂gradMeasure D) * ∫ y, ringWeight ρ y := by
      have h1 : ∫ z, f n z * χ z = ∫ y, f n (x + y) * ringWeight ρ y := by
        rw [← integral_add_left_eq_self (fun z => f n z * χ z) x]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        change f n (x + y) * ringWeight ρ (x + y - x) = _
        rw [add_sub_cancel_left]
      have h2 := Ann.radial_pair_le ((hf n).1.of_le (by exact_mod_cast le_top)) hρ (hzero n)
        (ψ := ringWeight ρ) (ringWeight_smooth ρ).continuous (ringWeight_nonneg ρ)
        (fun r θ => ringWeight_norm ρ (by rw [norm_circleMap_zero, norm_circleMap_zero]))
        (fun y hy => ringWeight_supp hρ hy)
      rw [h1]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (ringWeight_nonneg ρ)))
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      have h3 := setIntegral_gradFeat_sq (D := points D) (B := ball w (3 * dist x w)) (hf n)
        measurableSet_ball
      have h4 : 2 * π * ∫ q in SB (3 * dist x w), (gradFeat D (f n) q) ^ 2 ∂gradMeasure D =
          ∫ y in ball w (3 * dist x w), ‖fderiv ℝ (f n) y‖ ^ 2 := by
        rw [show (∫ q in SB (3 * dist x w), (gradFeat D (f n) q) ^ 2 ∂gradMeasure D) = _ from h3,
          ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [h4]
      refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _)
        (LE.le.eventuallySubset fun y hy => ?_)
      · have hc : Continuous fun y => ‖fderiv ℝ (f n) y‖ ^ 2 :=
          (((hf n).1.continuous_fderiv (by simp)).norm).pow 2
        exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall w _)).mono_set
          ball_subset_closedBall
      · rw [mem_ball] at hy ⊢
        have := dist_triangle y x w
        linarith
    -- pass to the limit
    have hrest : Tendsto (fun n => ∫ q in SB (3 * dist x w), (gradFeat D (f n) q) ^ 2
        ∂gradMeasure D) atTop (𝓝 (∫ q in SB (3 * dist x w), (F q) ^ 2 ∂gradMeasure D)) := by
      set R := LpToLpRestrictCLM (ℂ × Fin 2) ℝ ℝ (gradMeasure (points D)) 2 (SB (3 * dist x w)) with hR
      have h1 (G : GradSpace (points D)) :
          ∫ q in SB (3 * dist x w), (G q) ^ 2 ∂gradMeasure (points D) =
          ‖R G‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [LpToLpRestrictCLM_coeFn ℝ (SB (3 * dist x w)) G] with q hq
        rw [hR, hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have h2 : Tendsto (fun n => ‖R (gradFeat (points D) (f n))‖ ^ 2) atTop (𝓝 (‖R F‖ ^ 2)) :=
        ((R.continuous.tendsto F).comp hflim).norm.pow 2
      rw [← h1 F] at h2
      exact h2.congr fun n => (h1 _).symm
    have hfin : |greenCov (points D) S φ| ≤
        40 * Real.sqrt (2 * π * ∫ q in SB (3 * dist x w), (F q) ^ 2 ∂gradMeasure D)
          * ∫ y, ringWeight ρ y :=
      le_of_tendsto_of_tendsto' hlim.abs
        ((((hrest.const_mul (2 * π)).sqrt).const_mul 40).mul_const _) hest
    -- the mean value property
    have hmv : ∫ z, P z * χ z = P x * ∫ y, ringWeight ρ y := by
      have h1 := LQGMetric.GM.integral_mul_radial_of_harmonic hVo hP (u := x) (δ := ρ / 2) hball
        (ψ := ringWeight ρ) (ringWeight_smooth ρ).continuous
        (fun y hy => by
          by_contra h
          exact lt_asymm hy (ringWeight_supp hρ h).2)
        (fun a y => ringWeight_norm ρ (by rw [norm_mul, Circle.norm_coe, one_mul]))
      rw [← h1, ← integral_add_left_eq_self (fun z => P z * χ z) x]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change P (x + y) * ringWeight ρ (x + y - x) = _
      rw [add_sub_cancel_left]
    rw [← hid, hmv, abs_mul, abs_of_pos (ringWeight_integral_pos hρ)] at hfin
    exact le_of_mul_le_mul_right hfin (ringWeight_integral_pos hρ)
  refine squeeze_zero_norm' hbound ?_
  have h1 := ((hsmall.const_mul (2 * π)).sqrt).const_mul 40
  rwa [mul_zero, Real.sqrt_zero, mul_zero] at h1

end IGBlueprint.PrintedIV
