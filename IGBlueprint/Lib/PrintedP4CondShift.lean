import IGBlueprint.Lib.PrintedP4GeneralAcProof
import IGBlueprint.Lib.N26_1FinPlate
import LQGMetric.Field.ZeroBoundaryAffine

/-!
# The shift as a limit of test functions: identification of the limit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint

namespace IGBlueprint.PrintedIV.General

/-- A limit of vectors of the closed span is `gradFeat hWin f` if the pairings with all `gradFeat hWin θ` agree. -/
lemma limit_eq_gradFeat {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (h0 : ∀ x : ℝ, f x = 0) {v : ℕ → GradSpace hWin} (hv : ∀ n, v n ∈ gradClosure (hWin : Set ℂ) (zeroSpace H))
    (hc : CauchySeq v)
    (hp : ∀ θ ∈ zeroSpace H, Tendsto (fun n => ⟪v n, gradFeat hWin θ⟫) atTop (𝓝 ⟪gradFeat hWin f, gradFeat hWin θ⟫)) :
    Tendsto v atTop (𝓝 (gradFeat hWin f)) := by
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hc
  have hcl : IsClosed (gradClosure (hWin : Set ℂ) (zeroSpace H) : Set (GradSpace hWin)) :=
    Submodule.isClosed_topologicalClosure _
  have hZm : Z ∈ gradClosure (hWin : Set ℂ) (zeroSpace H) :=
    hcl.mem_of_tendsto hZ (Eventually.of_forall hv)
  obtain ⟨g, hg, hgrad, -⟩ := cutoff_approx hf hfc h0
  have hfm : gradFeat hWin f ∈ gradClosure (hWin : Set ℂ) (zeroSpace H) :=
    hcl.mem_of_tendsto hgrad (Eventually.of_forall fun n => gradFeat_mem_gradClosure (hg n))
  have e : Z = gradFeat hWin f := by
    have h : ∀ θ ∈ zeroSpace H, ⟪Z, gradFeat hWin θ⟫ = ⟪gradFeat hWin f, gradFeat hWin θ⟫ := fun θ hθ =>
      tendsto_nhds_unique (Filter.Tendsto.inner (𝕜 := ℝ) hZ tendsto_const_nhds) (hp θ hθ)
    exact LQGMetric.eq_of_mem_gradClosure (U := hWin) hZm hfm h
  rwa [e] at hZ

/-- Test functions of `H` which tend to `negLap f`, cut off near the real line. -/
lemma exists_outer_tests {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ ψ : ℕ → HTest, (∀ n z, ψ n z = negLap f z * Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)) ∧
      ∀ θ : ℂ → ℝ, Continuous θ → HasCompactSupport θ → tsupport θ ⊆ H →
        Tendsto (fun n => ∫ z, θ z * ψ n z) atTop (𝓝 (∫ z, θ z * negLap f z)) := by
  have hft : f ∈ zeroSpace ((⊤ : Window) : Set ℂ) := ⟨hf, hfc, fun _ _ => trivial⟩
  set φ := cmTestOn (⟨f, hft⟩ : zsSub ((⊤ : Window) : Set ℂ)) with hφ
  have e : ⇑φ = negLap f := Lib.N26_1Fin.coe_cmTestOn (U := (⊤ : Window)) _
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (negLap f) := e ▸ φ.contDiff
  have hc : HasCompactSupport (negLap f) := e ▸ φ.hasCompactSupport
  set η : ℕ → ℂ → ℝ := fun n z => Real.smoothTransition (((n : ℝ) + 1) * z.im - 1) with hη
  have hηs : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η n) := fun n =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const)
  have hsub : ∀ n, tsupport (fun z => negLap f z * η n z) ⊆ points hWin := by
    intro n
    have h1 : tsupport (fun z => negLap f z * η n z) ⊆ {z | 1 ≤ ((n : ℝ) + 1) * z.im} := by
      refine closure_minimal (fun z hz => ?_)
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
      by_contra h
      have h' : ((n : ℝ) + 1) * z.im < 1 := not_le.1 h
      refine hz (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_))
      linarith
    intro z hz
    have h : 1 ≤ ((n : ℝ) + 1) * z.im := h1 hz
    exact pos_of_mul_pos_right (lt_of_lt_of_le one_pos h) (by positivity)
  let ψ : ℕ → HTest := fun n =>
    ⟨fun z => negLap f z * η n z, hs.mul (hηs n), hc.mul_right, hsub n⟩
  refine ⟨ψ, fun n z => rfl, fun θ hθ hθc hθH => ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun z => ‖θ z * negLap f z‖)
    (fun n => (hθ.mul (ψ n).continuous).aestronglyMeasurable)
    ((hθ.mul hs.continuous).integrable_of_hasCompactSupport hθc.mul_right).norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · have e1 : θ z * ψ n z = η n z * (θ z * negLap f z) := by
      show θ z * (negLap f z * η n z) = η n z * (θ z * negLap f z)
      ring
    rw [e1, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  by_cases hz : θ z = 0
  · simp [hz]
  have hy : 0 < z.im := hθH (subset_tsupport _ hz)
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * z.im) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim.eventually_ge_atTop 2] with n hn
  have h1 : η n z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  show θ z * negLap f z = θ z * (negLap f z * η n z)
  rw [h1, mul_one]

/-- The covariance of two signed densities, written with their positive and negative parts. -/
lemma kernelCov_withDensity_eq {a b : ℂ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hA : IsAdmissibleH (volume.withDensity fun z => ENNReal.ofReal (a z)))
    (hB : IsAdmissibleH (volume.withDensity fun z => ENNReal.ofReal (b z))) :
    kernelCov greenH (volume.withDensity fun z => ENNReal.ofReal (a z))
        (volume.withDensity fun z => ENNReal.ofReal (b z))
      = ∫ p : ℂ × ℂ, greenH p.1 p.2 * (max (a p.1) 0 * max (b p.2) 0) ∂(volume.prod volume) ∧
    Integrable (fun p : ℂ × ℂ => greenH p.1 p.2 * (max (a p.1) 0 * max (b p.2) 0))
      (volume.prod volume) := by
  have hi := integrable_greenH_prod hA hB
  have hm : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (a p.1) * ENNReal.ofReal (b p.2) :=
    (ha.comp measurable_fst).ennreal_ofReal.mul (hb.comp measurable_snd).ennreal_ofReal
  have htop : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume),
      ENNReal.ofReal (a p.1) * ENNReal.ofReal (b p.2) < ⊤ :=
    Eventually.of_forall fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have e : (volume.withDensity fun z => ENNReal.ofReal (a z)).prod
        (volume.withDensity fun z => ENNReal.ofReal (b z))
      = (volume.prod volume).withDensity fun p : ℂ × ℂ =>
        ENNReal.ofReal (a p.1) * ENNReal.ofReal (b p.2) :=
    prod_withDensity ha.ennreal_ofReal hb.ennreal_ofReal
  have et : ∀ p : ℂ × ℂ, (ENNReal.ofReal (a p.1) * ENNReal.ofReal (b p.2)).toReal •
      greenH p.1 p.2 = greenH p.1 p.2 * (max (a p.1) 0 * max (b p.2) 0) := by
    intro p
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', smul_eq_mul, mul_comm]
  have hk : kernelCov greenH (volume.withDensity fun z => ENNReal.ofReal (a z))
        (volume.withDensity fun z => ENNReal.ofReal (b z))
      = ∫ p : ℂ × ℂ, greenH p.1 p.2 ∂((volume.withDensity fun z => ENNReal.ofReal (a z)).prod
        (volume.withDensity fun z => ENNReal.ofReal (b z))) := (integral_prod _ hi).symm
  rw [e] at hi hk
  refine ⟨?_, ?_⟩
  · rw [hk, integral_withDensity_eq_integral_toReal_smul hm htop]
    exact integral_congr_ae (Eventually.of_forall et)
  · exact ((integrable_withDensity_iff_integrable_smul' hm htop).1 hi).congr
      (Eventually.of_forall et)

/-- The half-plane Green covariance of two test functions is the double integral of the kernel. -/
lemma greenCov_hWin_eq_integral (φ ψ : HTest) :
    greenCov H φ ψ = ∫ p : ℂ × ℂ, greenH p.1 p.2 * (φ p.1 * ψ p.2) ∂(volume.prod volume) := by
  have hsub : ∀ χ : HTest, tsupport χ ⊆ Hbar := fun χ z hz => by
    have h : 0 < z.im := χ.tsupport_subset hz
    exact le_of_lt h
  have hp : ∀ χ : HTest, IsAdmissibleH (volume.withDensity fun z => ENNReal.ofReal (χ z)) :=
    fun χ => isAdmissibleH_testMeasPos_of χ.continuous χ.hasCompactSupport (hsub χ)
  have hn : ∀ χ : HTest, IsAdmissibleH (volume.withDensity fun z => ENNReal.ofReal (-χ z)) :=
    fun χ => isAdmissibleH_testMeasNeg_of χ.continuous χ.hasCompactSupport (hsub χ)
  have m := φ.continuous.measurable
  have m' := ψ.continuous.measurable
  have h1 := kernelCov_withDensity_eq m m' (hp φ) (hp ψ)
  have h2 := kernelCov_withDensity_eq (b := fun z => -ψ z) m m'.neg (hp φ) (hn ψ)
  have h3 := kernelCov_withDensity_eq (a := fun z => -φ z) m.neg m' (hn φ) (hp ψ)
  have h4 := kernelCov_withDensity_eq (a := fun z => -φ z) (b := fun z => -ψ z) m.neg m'.neg
    (hn φ) (hn ψ)
  show zeroGFFTestCov QuantumZipper.H φ ψ = _
  unfold zeroGFFTestCov testMeasPos testMeasNeg
  rw [dualCov_H_eq (hp φ) (hp ψ), dualCov_H_eq (hp φ) (hn ψ), dualCov_H_eq (hn φ) (hp ψ),
    dualCov_H_eq (hn φ) (hn ψ), h1.1, h2.1, h3.1, h4.1,
    ← integral_sub h1.2 h2.2, ← integral_sub (by exact h1.2.sub h2.2) h3.2,
    ← integral_add (by exact (h1.2.sub h2.2).sub h3.2) h4.2]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have key : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
  have e1 := key (φ p.1)
  have e2 := key (ψ p.2)
  show _ - _ - _ + _ = greenH p.1 p.2 * (φ p.1 * ψ p.2)
  linear_combination (greenH p.1 p.2 * (max (ψ p.2) 0 - max (-ψ p.2) 0)) * e1
    + (greenH p.1 p.2 * φ p.1) * e2

/-- Vectors whose pairwise inner products converge form a Cauchy sequence. -/
lemma cauchy_of_tendsto_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℕ → E} {L : ℝ}
    (h : Tendsto (fun q : ℕ × ℕ => ⟪v q.1, v q.2⟫) (atTop ×ˢ atTop) (𝓝 L)) : CauchySeq v := by
  have hdiag : Tendsto (fun n : ℕ => ⟪v n, v n⟫) atTop (𝓝 L) := h.comp (tendsto_id.prodMk tendsto_id)
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have h2 := ((hdiag.comp (tendsto_fst (f := atTop) (g := atTop))).sub (h.const_mul 2)).add
    (hdiag.comp (tendsto_snd (f := atTop) (g := atTop)))
  have h0 : L - 2 * L + L = 0 := by ring
  rw [h0] at h2
  have h3 := h2.sqrt
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun q => ?_
  have e : ⟪v q.1, v q.1⟫ - 2 * ⟪v q.1, v q.2⟫ + ⟪v q.2, v q.2⟫ = dist (v q.1) (v q.2) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [Function.comp_apply]
  rw [e, Real.sqrt_sq dist_nonneg]

/-- The Green covariances of the cut-off source terms converge. -/
lemma tendsto_greenCov_cut {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    {ψ : ℕ → HTest}
    (hψ : ∀ n z, ψ n z = negLap f z * Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)) :
    ∃ L : ℝ, Tendsto (fun q : ℕ × ℕ => greenCov H (ψ q.1) (ψ q.2)) (atTop ×ˢ atTop) (𝓝 L) := by
  have hft : f ∈ zeroSpace ((⊤ : Window) : Set ℂ) := ⟨hf, hfc, fun _ _ => trivial⟩
  have hs : Continuous (negLap f) ∧ HasCompactSupport (negLap f) := by
    have e : ⇑(cmTestOn (⟨f, hft⟩ : zsSub ((⊤ : Window) : Set ℂ))) = negLap f :=
      Lib.N26_1Fin.coe_cmTestOn (U := (⊤ : Window)) _
    rw [← e]
    exact ⟨(cmTestOn _).contDiff.continuous, (cmTestOn _).hasCompactSupport⟩
  obtain ⟨hs, hc⟩ := hs
  -- the source term restricted to the half-plane
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℝ, g = H.indicator (negLap f) := ⟨_, rfl⟩
  have hHm : MeasurableSet H :=
    (measurableSet_lt measurable_const Complex.measurable_im : MeasurableSet {z : ℂ | 0 < z.im})
  have gm : Measurable g := hg ▸ hs.measurable.indicator hHm
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℝ, G = fun z => |g z| := ⟨_, rfl⟩
  have Gm : Measurable G := by
    simpa [hG, Real.norm_eq_abs] using gm.norm
  have hA : IsAdmissibleH (volume.withDensity fun z => ENNReal.ofReal (G z)) := by
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hs
    refine isAdmissibleH_withDensity Gm.ennreal_ofReal (M := ENNReal.ofReal M) ENNReal.ofReal_lt_top
      (fun x => ENNReal.ofReal_le_ofReal ?_) (K := tsupport (negLap f) ∩ Hbar) ?_
      Set.inter_subset_right (fun x hx => ?_)
    · have h1 : ‖g x‖ ≤ ‖negLap f x‖ := by
        rw [hg]
        exact norm_indicator_le_norm_self (s := H) (negLap f) x
      simpa [hG, Real.norm_eq_abs] using h1.trans (hM x)
    · exact hc.inter_right (isClosed_le continuous_const Complex.continuous_im)
    · have h0 : g x = 0 := by
        by_cases hxH : x ∈ H
        · rw [hg, Set.indicator_of_mem hxH]
          refine image_eq_zero_of_notMem_tsupport fun h => hx ⟨h, ?_⟩
          have h' : 0 < x.im := hxH
          exact le_of_lt h'
        · rw [hg]
          exact Set.indicator_of_notMem hxH _
      simp [hG, h0]
  have hB := (kernelCov_withDensity_eq Gm Gm hA hA).2
  have eG : ∀ z, max (G z) 0 = G z := fun z => max_eq_left (by rw [hG]; exact abs_nonneg _)
  simp only [eG] at hB
  -- pointwise bounds and limits
  have hb : ∀ n z, ‖ψ n z‖ ≤ G z := by
    intro n z
    rw [hG]
    show ‖ψ n z‖ ≤ |g z|
    rw [hψ, Real.norm_eq_abs]
    by_cases hz : z ∈ H
    · rw [hg, Set.indicator_of_mem hz, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · have h0 : z.im ≤ 0 := not_lt.1 hz
      have h1 : ((n : ℝ) + 1) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, abs_zero]
      exact abs_nonneg _
  have hl : ∀ z, Tendsto (fun n => ψ n z) atTop (𝓝 (g z)) := by
    intro z
    by_cases hz : z ∈ H
    · have hy : 0 < z.im := hz
      have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * z.im) atTop atTop :=
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually_ge_atTop 2] with n hn
      rw [hψ, Real.smoothTransition.one_of_one_le (by linarith), mul_one, hg,
        Set.indicator_of_mem hz]
    · have h0 : g z = 0 := by
        rw [hg]
        exact Set.indicator_of_notMem hz _
      have h : ∀ n, ψ n z = 0 := fun n => by
        have h1 : ‖ψ n z‖ ≤ 0 := by simpa [hG, h0] using hb n z
        exact norm_le_zero_iff.1 h1
      simp only [h, h0]
      exact tendsto_const_nhds
  refine ⟨∫ p : ℂ × ℂ, greenH p.1 p.2 * (g p.1 * g p.2) ∂(volume.prod volume), ?_⟩
  simp only [greenCov_hWin_eq_integral]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖greenH p.1 p.2 * (G p.1 * G p.2)‖) (Eventually.of_forall fun q => ?_)
    (Eventually.of_forall fun q => Eventually.of_forall fun p => ?_) hB.norm
    (Eventually.of_forall fun p => ?_)
  · have hgm : Measurable fun p : ℂ × ℂ => greenH p.1 p.2 := measurable_greenH
    exact (hgm.mul (((ψ q.1).continuous.measurable.comp measurable_fst).mul
      ((ψ q.2).continuous.measurable.comp measurable_snd))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_mul (greenH p.1 p.2), norm_mul (G p.1)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul ((hb _ _).trans (le_abs_self _)) ((hb _ _).trans (le_abs_self _))
      (norm_nonneg _) (norm_nonneg _)
  · exact (((hl p.1).comp tendsto_fst).mul ((hl p.2).comp tendsto_snd)).const_mul _

/-- The ambient Riesz vectors of the cut-off source terms form a Cauchy sequence. -/
lemma cauchy_riesz {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    {ψ : ℕ → HTest}
    (hψ : ∀ n z, ψ n z = negLap f z * Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)) :
    CauchySeq (fun n => Lib.N30_2AmbientCov.ambientRiesz hWin (ψ n)) := by
  obtain ⟨L, hL⟩ := tendsto_greenCov_cut hf hfc hψ
  have hH : LQGMetric.ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  refine cauchy_of_tendsto_inner (L := L) (hL.congr fun q => ?_)
  exact Lib.N26_1Fin.greenCov_eq (A := hWin) hH le_rfl (ψ q.1) (ψ q.2)

/-- Green's identity for two compactly supported smooth functions of the plane. -/
lemma integral_mul_negLap_comm {f θ : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθc : HasCompactSupport θ) :
    ∫ z, θ z * negLap f z = ∫ z, f z * negLap θ z := by
  obtain ⟨R, hR⟩ := (hfc.isCompact.union hθc.isCompact).isBounded.subset_ball (0 : ℂ)
  set B : Window := ⟨Metric.ball (0 : ℂ) R, Metric.isOpen_ball⟩ with hB
  have hadm : LQGMetric.ZBAdmissible B := LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball
  have mf : f ∈ zeroSpace (B : Set ℂ) := ⟨hf, hfc, subset_union_left.trans hR⟩
  have mθ : θ ∈ zeroSpace (B : Set ℂ) := ⟨hθ, hθc, subset_union_right.trans hR⟩
  have ef : ⇑(cmTestOn (⟨f, mf⟩ : zsSub (B : Set ℂ))) = negLap f := Lib.N26_1Fin.coe_cmTestOn (U := B) _
  have eθ : ⇑(cmTestOn (⟨θ, mθ⟩ : zsSub (B : Set ℂ))) = negLap θ := Lib.N26_1Fin.coe_cmTestOn (U := B) _
  have h1 := Lib.N26_1Fin.greenCov_lap (A := B) hadm le_rfl mθ (cmTestOn (⟨f, mf⟩ : zsSub (B : Set ℂ)))
  have h2 := Lib.N26_1Fin.greenCov_lap (A := B) hadm le_rfl mf (cmTestOn (⟨θ, mθ⟩ : zsSub (B : Set ℂ)))
  have h3 := Lib.N26_1Fin.greenCov_comm (A := B) hadm le_rfl (cmTestOn (⟨θ, mθ⟩ : zsSub (B : Set ℂ)))
    (cmTestOn (⟨f, mf⟩ : zsSub (B : Set ℂ)))
  rw [ef] at h1 h3
  rw [eθ] at h2 h3
  rw [← h1, h3, h2]

/-- The pairing of `gradFeat hWin f` with the Riesz vector of a test function of the half-plane. -/
lemma inner_gradFeat_riesz {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (h0 : ∀ x : ℝ, f x = 0) (j : HTest) :
    ⟪gradFeat hWin f, Lib.N30_2AmbientCov.ambientRiesz hWin j⟫ = ∫ z, f z * j z := by
  have hH : LQGMetric.ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  obtain ⟨g, hg, hgrad, hint⟩ := cutoff_approx hf hfc h0
  have h1 : Tendsto (fun n => ⟪gradFeat hWin (g n), Lib.N30_2AmbientCov.ambientRiesz hWin j⟫) atTop
      (𝓝 ⟪gradFeat hWin f, Lib.N30_2AmbientCov.ambientRiesz hWin j⟫) :=
    Filter.Tendsto.inner (𝕜 := ℝ) hgrad tendsto_const_nhds
  have e : ∀ n, ⟪gradFeat hWin (g n), Lib.N30_2AmbientCov.ambientRiesz hWin j⟫ = ∫ z, g n z * j z := by
    intro n
    rw [real_inner_comm]
    exact Lib.N26_1Fin.inner_aR (A := hWin) hH le_rfl j (hg n)
  have h2 := hint j j.tsupport_subset j.continuous j.hasCompactSupport
  exact tendsto_nhds_unique (h1.congr e) h2

/-- The shift by `f` is the limit of the covariance shifts of test functions. -/
lemma exists_shift_tests {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (h0 : ∀ x : ℝ, f x = 0) :
    ∃ (ψ : ℕ → HTest) (c : ℝ),
      (∀ n z, ψ n z = negLap f z * Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)) ∧
      Tendsto (fun q : ℕ × ℕ => greenCov H (ψ q.1) (ψ q.2)) (atTop ×ˢ atTop) (𝓝 c) ∧
      ∀ j : HTest, Tendsto (fun n => greenCov H j (ψ n)) atTop (𝓝 (∫ z, f z * j z)) := by
  have hH : LQGMetric.ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  obtain ⟨ψ, hψ, hlim⟩ := exists_outer_tests hf hfc
  have hp : ∀ θ ∈ zeroSpace H, Tendsto (fun n => ⟪Lib.N30_2AmbientCov.ambientRiesz hWin (ψ n),
      gradFeat hWin θ⟫) atTop (𝓝 ⟪gradFeat hWin f, gradFeat hWin θ⟫) := by
    intro θ hθ
    have e1 : ∀ n, ⟪Lib.N30_2AmbientCov.ambientRiesz hWin (ψ n), gradFeat hWin θ⟫ = ∫ z, θ z * ψ n z :=
      fun n => Lib.N26_1Fin.inner_aR (A := hWin) hH le_rfl (ψ n) hθ
    have e2 : ⟪gradFeat hWin f, gradFeat hWin θ⟫ = ∫ z, θ z * negLap f z := by
      have mθ : θ ∈ zeroSpace ((hWin : Window) : Set ℂ) := hθ
      have eθ : ⇑(cmTestOn (⟨θ, mθ⟩ : zsSub ((hWin : Window) : Set ℂ))) = negLap θ :=
        Lib.N26_1Fin.coe_cmTestOn (U := hWin) _
      have h1 := inner_gradFeat_riesz hf hfc h0 (cmTestOn (⟨θ, mθ⟩ : zsSub ((hWin : Window) : Set ℂ)))
      have h2 : Lib.N30_2AmbientCov.ambientRiesz hWin
          (cmTestOn (⟨θ, mθ⟩ : zsSub ((hWin : Window) : Set ℂ))) = gradFeat hWin θ :=
        Lib.N26_1Fin.ambientRiesz_lap (U := hWin) (A := hWin) hH le_rfl ⟨θ, mθ⟩
      rw [h2, eθ] at h1
      rw [integral_mul_negLap_comm hf hfc hθ.1 hθ.2.1]
      exact h1
    simp only [e1, e2]
    exact hlim θ hθ.1.continuous hθ.2.1 hθ.2.2
  have hR : Tendsto (fun n => Lib.N30_2AmbientCov.ambientRiesz hWin (ψ n)) atTop (𝓝 (gradFeat hWin f)) :=
    limit_eq_gradFeat hf hfc h0 (fun n => Lib.N30_2AmbientCov.ambientRiesz_mem hWin (ψ n))
      (cauchy_riesz hf hfc hψ) hp
  refine ⟨ψ, ⟪gradFeat hWin f, gradFeat hWin f⟫, hψ, ?_, fun j => ?_⟩
  · have h := Filter.Tendsto.inner (𝕜 := ℝ) (hR.comp (tendsto_fst (f := atTop) (g := atTop)))
      (hR.comp (tendsto_snd (f := atTop) (g := atTop)))
    exact h.congr fun q => (Lib.N26_1Fin.greenCov_eq (A := hWin) hH le_rfl (ψ q.1) (ψ q.2)).symm
  · have h := Filter.Tendsto.inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := Lib.N30_2AmbientCov.ambientRiesz hWin j) (f := (atTop : Filter ℕ))) hR
    have e : ⟪Lib.N30_2AmbientCov.ambientRiesz hWin j, gradFeat hWin f⟫ = ∫ z, f z * j z := by
      rw [real_inner_comm]
      exact inner_gradFeat_riesz hf hfc h0 j
    rw [← e]
    exact h.congr fun n => (Lib.N26_1Fin.greenCov_eq (A := hWin) hH le_rfl j (ψ n)).symm

end IGBlueprint.PrintedIV.General
