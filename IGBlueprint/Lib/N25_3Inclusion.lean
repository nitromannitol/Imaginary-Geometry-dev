import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N30_2CompletedTruncation
import IGBlueprint.Lib.N30_2BoundaryGaussian
import IGBlueprint.Lib.N30_2EnergyLocalRep
import IGBlueprint.Lib.N30_2MultiplierRiesz
import IGBlueprint.Lib.N30_2GridSelection
import InteractingSLE.Spec.Restart.FlowStopIdentCMICut

/-! The energy inclusion used in 25.3: an energy vector which vanishes
on an open set `O` lies in the energy space of any open `A` with
`U ⊆ A ∪ O`. Only one-variable smooth truncations are used. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N25_3
open N30_2CompletedMultiplier N30_2LocalEnergySpace N30_2PlanarSquare N30_2SmoothTruncation
  N30_2CompletedTruncation N30_2WeakEnergy N30_2MultiplierRiesz N30_2EnergyTesting
  N30_2EnergyLocalRep N30_2BoundaryGaussian N30_2BoundaryHilbertSchmidt N30_2GridSelection

/-- A smooth version of the positive part, vanishing on `(-∞,1]`. -/
def cut (t : ℝ) : ℝ := ∫ s in (1:ℝ)..t, Real.smoothTransition (s-1)

private theorem cut_cont : Continuous fun s : ℝ => Real.smoothTransition (s-1) :=
  Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)

theorem hasDerivAt_cut (t : ℝ) : HasDerivAt cut (Real.smoothTransition (t-1)) t :=
  intervalIntegral.integral_hasDerivAt_right (cut_cont.intervalIntegrable _ _)
    cut_cont.aestronglyMeasurable.stronglyMeasurableAtFilter cut_cont.continuousAt

theorem contDiff_cut : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cut := by
  have hd : deriv cut = fun t => Real.smoothTransition (t-1) :=
    funext fun t => (hasDerivAt_cut t).deriv
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_cut t).differentiableAt, ?_⟩
  rw [hd]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cut_of_le {t : ℝ} (ht : t ≤ 1) : cut t = 0 := by
  have he : EqOn (fun s : ℝ => Real.smoothTransition (s-1)) (fun _ => (0:ℝ)) (uIcc 1 t) := by
    intro s hs
    rw [uIcc_of_ge ht] at hs
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs.2)
  rw [cut, intervalIntegral.integral_congr he]
  simp

theorem cut_nonneg (t : ℝ) : 0 ≤ cut t := by
  rcases le_total t 1 with ht | ht
  · rw [cut_of_le ht]
  · exact intervalIntegral.integral_nonneg ht fun s _ => Real.smoothTransition.nonneg _

theorem cut_le (t : ℝ) : cut t ≤ max t 0 := by
  rcases le_total t 1 with ht | ht
  · rw [cut_of_le ht]; exact le_max_right _ _
  · have h : cut t ≤ ∫ _ in (1:ℝ)..t, (1:ℝ) :=
      intervalIntegral.integral_mono_on ht (cut_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun s _ => Real.smoothTransition.le_one _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    exact h.trans (le_trans (by linarith) (le_max_left _ _))

theorem le_cut (t : ℝ) : max t 0 - 2 ≤ cut t := by
  rcases le_total t 2 with ht | ht
  · have h : max t 0 ≤ 2 := max_le ht (by norm_num)
    linarith [cut_nonneg t]
  · have hsplit : cut 2 + ∫ s in (2:ℝ)..t, Real.smoothTransition (s-1) = cut t :=
      intervalIntegral.integral_add_adjacent_intervals (cut_cont.intervalIntegrable _ _)
        (cut_cont.intervalIntegrable _ _)
    have he : EqOn (fun s : ℝ => Real.smoothTransition (s-1)) (fun _ => (1:ℝ)) (uIcc 2 t) := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul,
      mul_one] at hsplit
    have h0 : max t 0 = t := max_eq_left (by linarith)
    linarith [cut_nonneg 2]

/-- The `n`-th rescaling. -/
def cutN (n : ℕ) (t : ℝ) : ℝ := cut (((n:ℝ)+1)*t)/((n:ℝ)+1)

theorem hasDerivAt_cutN (n : ℕ) (t : ℝ) :
    HasDerivAt (cutN n) (Real.smoothTransition (((n:ℝ)+1)*t-1)) t := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have h := ((hasDerivAt_cut (((n:ℝ)+1)*t)).comp t
    ((hasDerivAt_id t).const_mul ((n:ℝ)+1))).div_const ((n:ℝ)+1)
  rwa [mul_one, mul_div_cancel_right₀ _ hn] at h

theorem contDiff_cutN (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutN n) :=
  (contDiff_cut.comp (contDiff_const.mul contDiff_id)).div_const _

theorem deriv_cutN (n : ℕ) (t : ℝ) : 0 ≤ deriv (cutN n) t ∧ deriv (cutN n) t ≤ 1 := by
  rw [(hasDerivAt_cutN n t).deriv]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem lipschitz_cutN (n : ℕ) : LipschitzWith 1 (cutN n) :=
  lipschitzWith_of_nnnorm_deriv_le (fun t => (hasDerivAt_cutN n t).differentiableAt) fun t => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_of_nonneg (deriv_cutN n t).1]
    exact (deriv_cutN n t).2

theorem cutN_nonpos {n : ℕ} {t : ℝ} (ht : t ≤ 0) : cutN n t = 0 := by
  have h : ((n:ℝ)+1)*t ≤ 1 := by
    have : ((n:ℝ)+1)*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
    linarith
  rw [cutN, cut_of_le h, zero_div]

theorem cutN_zero (n : ℕ) : cutN n 0 = 0 := cutN_nonpos le_rfl

theorem cutN_nonneg (n : ℕ) (t : ℝ) : 0 ≤ cutN n t :=
  div_nonneg (cut_nonneg _) (by positivity)

theorem cutN_le (n : ℕ) (t : ℝ) : cutN n t ≤ max t 0 := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [cutN, div_le_iff₀ hn]
  refine (cut_le _).trans (le_of_eq ?_)
  rw [max_mul_of_nonneg _ _ hn.le, zero_mul, mul_comm]

theorem le_cutN (n : ℕ) (t : ℝ) : max t 0 - 2/((n:ℝ)+1) ≤ cutN n t := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [cutN, le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
  refine le_trans (le_of_eq ?_) (le_cut _)
  rw [max_mul_of_nonneg _ _ hn.le, zero_mul, mul_comm]

/-- The two-truncation substitute for `min`. -/
def wfun (n : ℕ) (t p : ℝ) : ℝ := cutN n t - cutN n (t - cutN n p)

theorem wfun_zero_right (n : ℕ) (t : ℝ) : wfun n t 0 = 0 := by
  simp [wfun, cutN_zero]

theorem wfun_zero_left (n : ℕ) (p : ℝ) : wfun n 0 p = 0 := by
  rw [wfun, cutN_zero, cutN_nonpos (sub_nonpos.2 (cutN_nonneg n p)), sub_self]

theorem abs_wfun_sub (n : ℕ) (t p : ℝ) :
    |wfun n t p - max t 0| ≤ 4/((n:ℝ)+1) + |p-t| := by
  have h4 : 4/((n:ℝ)+1) = 2/((n:ℝ)+1) + 2/((n:ℝ)+1) := by rw [← add_div]; norm_num
  have h2 : (0:ℝ) ≤ 2/((n:ℝ)+1) := by positivity
  have a1 := cutN_le n t
  have a2 := le_cutN n t
  have b0 := cutN_nonneg n (t - cutN n p)
  have b1 : cutN n (t - cutN n p) ≤ |p-t| + 2/((n:ℝ)+1) := by
    refine (cutN_le n _).trans (max_le ?_ (add_nonneg (abs_nonneg _) h2))
    have c := le_cutN n p
    have d : p ≤ max p 0 := le_max_left _ _
    have e : t - p ≤ |p-t| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hp := abs_nonneg (p-t)
  rw [abs_le, wfun, h4]
  constructor <;> linarith

theorem abs_wfun_diff (n : ℕ) (t p : ℝ) :
    |wfun n t p - wfun n (-t) (-p) - t| ≤ 8/((n:ℝ)+1) + 2*|p-t| := by
  have h1 := abs_wfun_sub n t p
  have h2 := abs_wfun_sub n (-t) (-p)
  rw [show -p - -t = -(p-t) by ring, abs_neg] at h2
  have ht : max t 0 - max (-t) 0 = t := by
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have h8 : 8/((n:ℝ)+1) = 4/((n:ℝ)+1) + 4/((n:ℝ)+1) := by rw [← add_div]; norm_num
  have e : wfun n t p - wfun n (-t) (-p) - t =
      (wfun n t p - max t 0) - (wfun n (-t) (-p) - max (-t) 0) := by linarith
  rw [e, h8]
  exact (abs_sub _ _).trans (by linarith)

private theorem finite_square (a c l : ℝ) :
    IsFiniteMeasure (volume.restrict (meshSquare a c l)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hK : IsCompact (Complex.equivRealProdCLM.toHomeomorph ⁻¹'
      (Icc a (a+l) ×ˢ Icc c (c+l))) :=
    (Homeomorph.isCompact_preimage _).2 (isCompact_Icc.prod isCompact_Icc)
  refine lt_of_le_of_lt (measure_mono ?_) hK.measure_lt_top
  intro z hz
  exact ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

variable {U : TopologicalSpace.Opens ℂ}

/-- A vector orthogonal to the tests in `O` has local representatives
vanishing on `O`. -/
theorem ae_zero_on (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {O : TopologicalSpace.Opens ℂ}
    (v : gradClosure U (zeroSpace U))
    (hv : ∀ φ : TestOn U, tsupport (φ : ℂ → ℝ) ⊆ O → ⟪testVector φ,v⟫ = 0)
    {a c l : ℝ} (hl : 0 < l) (χ : TestOn U)
    (hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l) (hχone : ∫ z, χ z = 1) :
    ∀ᵐ z ∂volume.restrict (meshSquare a c l), z ∈ O → z ∈ U →
      localSquareL2 U a c l v z = 0 := by
  haveI := finite_square a c l
  set f := localSquareL2 U a c l v with hf
  let R : Set ℂ := Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Ioo a (a+l) ×ˢ Ioo c (c+l))
  have hRo : IsOpen R := (isOpen_Ioo.prod isOpen_Ioo).preimage
    Complex.equivRealProdCLM.toHomeomorph.continuous
  have hRS : R ⊆ meshSquare a c l := fun z hz =>
    ⟨Ioo_subset_Ioc_self hz.1, Ioo_subset_Ioc_self hz.2⟩
  have hae : R =ᵐ[volume] meshSquare a c l :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq
      (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc)
  let W : Set ℂ := R ∩ O ∩ U
  have hW : IsOpen W := (hRo.inter O.isOpen).inter U.isOpen
  have hWS : W ⊆ meshSquare a c l := fun z hz => hRS hz.1.1
  have hint : IntegrableOn (f : ℂ → ℝ) (meshSquare a c l) :=
    (Lp.memLp f).integrable (by norm_num)
  have h0 := hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := (f : ℂ → ℝ))
    (hint.mono_set hWS).locallyIntegrableOn (fun g hg hgc hgs => by
      let ψ : TestOn U := ⟨g, hg, hgc, hgs.trans fun z hz => hz.2⟩
      have hψK : tsupport (ψ : ℂ → ℝ) ⊆ meshSquare a c l := hgs.trans hWS
      have h1 := inner_testVector_integral_square hUne hU hl χ hχK hχone ψ hψK v
      rw [hv ψ (hgs.trans fun z hz => hz.1.2)] at h1
      have h2 : ∫ z in meshSquare a c l, f z * g z = ∫ z, f z * g z := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hWS (hgs h))), mul_zero]
      rw [show (∫ z, g z • f z) = ∫ z, f z * g z from
        integral_congr_ae (Eventually.of_forall fun z => by
          simp only [smul_eq_mul]; ring), ← h2]
      exact h1.symm)
  have h3 : ∀ᵐ z ∂volume, z ∈ meshSquare a c l → z ∈ R := by
    filter_upwards [hae] with z hz h
    exact (Iff.of_eq hz).2 h
  rw [ae_restrict_iff' (measurableSet_meshSquare a c l)]
  filter_upwards [h0, h3] with z hz hz3 hzS hzO hzU
  exact hz ⟨⟨hz3 hzS, hzO⟩, hzU⟩

/-- The truncated vector built from `v` and a smooth approximation. -/
theorem exists_truncated (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {A O : TopologicalSpace.Opens ℂ} (hcover : (U : Set ℂ) ⊆ (A : Set ℂ) ∪ O)
    (v : gradClosure U (zeroSpace U))
    (hv : ∀ φ : TestOn U, tsupport (φ : ℂ → ℝ) ⊆ O → ⟪testVector φ,v⟫ = 0)
    (f : zsSub U) (n : ℕ) :
    ∃ w : gradClosure U (zeroSpace U), w ∈ supportedEnergy U (A : Set ℂ) ∧
      ‖w‖ ≤ 2*‖v‖ + ‖gradLin U f‖ ∧
      ∀ {a c l : ℝ} (hl : 0 < l) (χ : TestOn U)
        (_ : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l) (_ : ∫ z, χ z = 1),
        ∀ᵐ z ∂volume.restrict (meshSquare a c l),
          localSquareL2 U a c l w z = wfun n (localSquareL2 U a c l v z) (f.1 z) := by
  have hη := contDiff_cutN n
  have h0 := cutN_zero n
  have hL := lipschitz_cutN n
  have hd := deriv_cutN n
  have huniv (x : gradClosure U (zeroSpace U)) : x ∈ supportedEnergy U univ :=
    (denseRange_gradLin U).induction_on x
      (Submodule.isClosed_topologicalClosure _)
      fun g => gradLin_mem_supported g (subset_univ _)
  set g := gradLin U (truncTest f hη h0) with hg
  obtain ⟨a1, ha1, rep1⟩ := exists_completed_truncation hU ⟨v, huniv v⟩ hη h0 hL hd
  obtain ⟨a2, ha2, rep2⟩ := exists_completed_truncation hU ⟨v-g, huniv (v-g)⟩ hη h0 hL hd
  have hcontract (x a : supportedEnergy U univ) (h : ‖a‖^2 ≤ ⟪x,a⟫) : ‖a‖ ≤ ‖x‖ := by
    have h' := h.trans (real_inner_le_norm x a)
    rcases eq_or_lt_of_le (norm_nonneg a) with h0 | h0
    · rw [← h0]; exact norm_nonneg x
    · exact le_of_mul_le_mul_right (by rwa [sq] at h') h0
  have hgn : ‖g‖ ≤ ‖gradLin U f‖ := by
    refine (norm_gradLin_truncTest f hη h0 hL).trans ?_
    rw [NNReal.coe_one, one_mul]
  have hrep : ∀ {a c l : ℝ} (hl : 0 < l) (χ : TestOn U)
      (_ : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l) (_ : ∫ z, χ z = 1),
      ∀ᵐ z ∂volume.restrict (meshSquare a c l),
        localSquareL2 U a c l (a1.1-a2.1) z =
          wfun n (localSquareL2 U a c l v z) (f.1 z) := by
    intro a c l hl χ hχK hχone
    have e1 := rep1 hl χ hχK hχone
    have e2 := rep2 hl χ hχK hχone
    have e3 : localSquareL2 U a c l (v-g) =
        localSquareL2 U a c l v - testSquareLin U a c l (truncTest f hη h0) := by
      rw [map_sub, hg, localSquareL2_gradLin hU hl χ hχK hχone]
    rw [map_sub, e1, e2]
    simp only
    filter_upwards [Lp.coeFn_sub (hL.compLp h0 (localSquareL2 U a c l v))
        (hL.compLp h0 (localSquareL2 U a c l (v-g))),
      hL.coeFn_compLp h0 (localSquareL2 U a c l v),
      hL.coeFn_compLp h0 (localSquareL2 U a c l (v-g)),
      Lp.coeFn_sub (localSquareL2 U a c l v) (testSquareLin U a c l (truncTest f hη h0)),
      (test_memLp_square (truncTest f hη h0) a c l).coeFn_toLp] with z z1 z2 z3 z4 z5
    rw [z1, Pi.sub_apply, z2, Function.comp_apply, z3, Function.comp_apply, e3, z4, Pi.sub_apply]
    have z6 : testSquareLin U a c l (truncTest f hη h0) z = cutN n (f.1 z) := z5
    rw [z6, wfun]
  refine ⟨a1.1-a2.1, ?_, ?_, hrep⟩
  swap
  · have b1 : ‖a1.1‖ ≤ ‖v‖ := hcontract ⟨v, huniv v⟩ a1 ha1
    have b2 : ‖a2.1‖ ≤ ‖v-g‖ := hcontract ⟨v-g, huniv (v-g)⟩ a2 ha2
    have b3 := norm_sub_le a1.1 a2.1
    have b4 := norm_sub_le v g
    linarith
  have hf : f.1 ∈ zeroSpace (U : Set ℂ) := f.2
  have hfc : HasCompactSupport f.1 := hf.2.1
  have hfU : tsupport f.1 ⊆ U := hf.2.2
  set K : Set ℂ := tsupport f.1 ∩ (O : Set ℂ)ᶜ with hK
  have hKc : IsCompact K := hfc.isCompact.inter_right O.isOpen.isClosed_compl
  have hKA : K ⊆ A := fun z hz => (hcover (hfU hz.1)).resolve_right hz.2
  obtain ⟨θ, hθ, hθc, hθA, hθ1⟩ :=
    InteractingSLE.Restart.FlowStopIdentCMI.exists_smooth_cutoff hKc A.isOpen hKA
  obtain ⟨P, hP⟩ := hθc.exists_bound_of_continuous hθ.continuous
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hval : ∀ z, |θ z| ≤ P := fun z => by rw [← Real.norm_eq_abs]; exact hP z
  have hθg : HasCompactSupport (fderiv ℝ θ) := hθc.fderiv ℝ
  have he : mulGrad U θ hθ (a1.1-a2.1) = a1.1-a2.1 := by
    refine energy_eq_of_tests hU fun ψ => ?_
    obtain ⟨χ, hχone⟩ := exists_unit_anchor hUne
    obtain ⟨a, c, l, hl, hbig⟩ := exists_containing_square
      (ψ.hasCompactSupport.isCompact.union χ.hasCompactSupport.isCompact)
    have hψK : tsupport (ψ : ℂ → ℝ) ⊆ meshSquare a c l := subset_union_left.trans hbig
    have hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l := subset_union_right.trans hbig
    have hθψ : tsupport (cutoffTest θ hθ ψ : ℂ → ℝ) ⊆ meshSquare a c l :=
      (tsupport_mul_subset_right (f := θ) (g := (ψ : ℂ → ℝ))).trans hψK
    rw [inner_mulGrad_test hUne hU hθ hθg hP0 hval ψ (a1.1-a2.1),
      inner_testVector_integral_square hUne hU hl χ hχK hχone _ hθψ,
      inner_testVector_integral_square hUne hU hl χ hχK hχone ψ hψK]
    refine integral_congr_ae ?_
    filter_upwards [hrep hl χ hχK hχone, ae_zero_on hUne hU v hv hl χ hχK hχone]
      with z hz hz0
    change _ * (θ z * ψ z) = _
    by_cases hzK : z ∈ K
    · rw [hθ1.self_of_nhdsSet z hzK, one_mul]
    · have hw : localSquareL2 U a c l (a1.1-a2.1) z = 0 := by
        rw [hz]
        by_cases hzf : z ∈ tsupport f.1
        · have hzO : z ∈ O := by
            by_contra h
            exact hzK ⟨hzf, h⟩
          rw [hz0 hzO (hfU hzf), wfun_zero_left]
        · rw [image_eq_zero_of_notMem_tsupport hzf, wfun_zero_right]
      rw [hw, zero_mul, zero_mul]
  rw [← he]
  exact cutoff_range_supported (B := A) hUne hU hθ hθA hθg hP0 hval _

/-- **Energy inclusion.** -/
theorem mem_supported_of_vanish (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {A O : TopologicalSpace.Opens ℂ} (hcover : (U : Set ℂ) ⊆ (A : Set ℂ) ∪ O)
    (v : gradClosure U (zeroSpace U))
    (hv : ∀ φ : TestOn U, tsupport (φ : ℂ → ℝ) ⊆ O → ⟪testVector φ,v⟫ = 0) :
    v ∈ supportedEnergy U (A : Set ℂ) := by
  have huniv : v ∈ supportedEnergy U univ :=
    (denseRange_gradLin U).induction_on v
      (Submodule.isClosed_topologicalClosure _)
      fun g => gradLin_mem_supported g (subset_univ _)
  obtain ⟨f, _, hf⟩ := exists_supported_approximation ⟨v, huniv⟩
  have hvn : ∀ φ : TestOn U, tsupport (φ : ℂ → ℝ) ⊆ O → ⟪testVector φ,-v⟫ = 0 := fun φ hφ => by
    rw [inner_neg_right, hv φ hφ, neg_zero]
  choose Wp hWpS hWpN hWp using fun n => exists_truncated hUne hU hcover v hv (f n) n
  choose Wm hWmS hWmN hWm using fun n => exists_truncated hUne hU hcover (-v) hvn (-(f n)) n
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hf).exists_norm_le
  have hbound (n : ℕ) : ‖Wp n - Wm n‖ ≤ 2*(2*‖v‖+C) := by
    have h1 := hWpN n
    have h2 := hWmN n
    rw [norm_neg, map_neg, norm_neg] at h2
    have h3 := hC _ (mem_range_self n)
    have h4 := norm_sub_le (Wp n) (Wm n)
    linarith
  obtain ⟨d, k, hk, hw⟩ := exists_weak_subseq (fun n => Wp n - Wm n) hbound
  set S := supportedEnergy U (A : Set ℂ) with hS
  haveI : CompleteSpace S := by
    rw [hS]
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hdS : d ∈ S := by
    rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro q hq
    have hz : Tendsto (fun n => ⟪Wp (k n) - Wm (k n), q⟫) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun n => ?_
      exact ((S.mem_orthogonal q).1 hq _ (S.sub_mem (hWpS _) (hWmS _))).symm
    have h := tendsto_nhds_unique (hw q) hz
    rwa [real_inner_comm] at h
  have hdv : d = v := by
    refine energy_eq_of_tests hU fun ψ => ?_
    obtain ⟨χ, hχone⟩ := exists_unit_anchor hUne
    obtain ⟨a, c, l, hl, hbig⟩ := exists_containing_square
      (ψ.hasCompactSupport.isCompact.union χ.hasCompactSupport.isCompact)
    have hψK : tsupport (ψ : ℂ → ℝ) ⊆ meshSquare a c l := subset_union_left.trans hbig
    have hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l := subset_union_right.trans hbig
    haveI := finite_square a c l
    set μ := volume.restrict (meshSquare a c l) with hμ
    set T := localSquareL2 U a c l with hT
    have hg : Tendsto (fun n => T (gradLin U (f n))) atTop (𝓝 (T v)) :=
      (T.continuous.tendsto v).comp hf
    have he0 : Tendsto (fun n => eLpNorm (⇑(T (gradLin U (f n))) - ⇑(T v)) 2 μ) atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hg
    have hD : Tendsto (fun n => T (Wp n - Wm n)) atTop (𝓝 (T v)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hle (n : ℕ) : eLpNorm (⇑(T (Wp n - Wm n)) - ⇑(T v)) 2 μ ≤
          eLpNorm (fun _ : ℂ => 8/((n:ℝ)+1)) 2 μ +
            ‖(2:ℝ)‖ₑ * eLpNorm (⇑(T (gradLin U (f n))) - ⇑(T v)) 2 μ := by
        have hpt : ∀ᵐ z ∂μ, ‖(⇑(T (Wp n - Wm n)) - ⇑(T v)) z‖ ≤
            8/((n:ℝ)+1) + ‖((2:ℝ) • (⇑(T (gradLin U (f n))) - ⇑(T v))) z‖ := by
          have e0 : T (gradLin U (f n)) = testSquareLin U a c l (f n) :=
            localSquareL2_gradLin hU hl χ hχK hχone (f n)
          have en : T (-v) = -T v := map_neg T v
          filter_upwards [hWp n hl χ hχK hχone, hWm n hl χ hχK hχone,
            Lp.coeFn_sub (T (Wp n)) (T (Wm n)), Lp.coeFn_neg (T v),
            (test_memLp_square (f n) a c l).coeFn_toLp] with z z1 z2 z3 z4 z5
          have z6 : T (gradLin U (f n)) z = (f n).1 z := by rw [e0]; exact z5
          have z7 : T (-v) z = -(T v z) := by rw [en]; exact z4
          have z8 : (-(f n)).1 z = -((f n).1 z) := rfl
          rw [← hT] at z1 z2
          rw [Pi.sub_apply, map_sub, z3, Pi.sub_apply, z1, z2, z7, z8, Pi.smul_apply,
            Pi.sub_apply, z6, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_two]
          exact abs_wfun_diff n _ _
        have hm1 : AEStronglyMeasurable (fun _ : ℂ => 8/((n:ℝ)+1)) μ := aestronglyMeasurable_const
        have hm2 : AEStronglyMeasurable
            ((2:ℝ) • (⇑(T (gradLin U (f n))) - ⇑(T v))) μ :=
          ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).const_smul _
        refine (eLpNorm_mono_ae_real hpt).trans ((eLpNorm_add_le hm1 hm2.norm
          (by norm_num)).trans (le_of_eq ?_))
        rw [eLpNorm_norm, eLpNorm_const_smul]
      have hc : Tendsto (fun n : ℕ => eLpNorm (fun _ : ℂ => 8/((n:ℝ)+1)) 2 μ) atTop (𝓝 0) := by
        have h8 : Tendsto (fun n : ℕ => 8/((n:ℝ)+1)) atTop (𝓝 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8
          rw [mul_zero] at h
          exact h.congr fun n => by ring
        have hμ0 : μ ≠ 0 ∨ μ = 0 := (em _).symm
        rcases hμ0 with hμ0 | hμ0
        · simp_rw [eLpNorm_const (μ := μ) (p := 2) _ two_ne_zero hμ0]
          have h9 := ENNReal.Tendsto.mul_const (b := μ univ ^ (1/(2:ℝ≥0∞).toReal))
            (h8.enorm) (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
              (measure_ne_top μ univ)))
          simpa using h9
        · simp [hμ0]
      have h2 : Tendsto (fun n => ‖(2:ℝ)‖ₑ *
          eLpNorm (⇑(T (gradLin U (f n))) - ⇑(T v)) 2 μ) atTop (𝓝 0) := by
        have h := ENNReal.Tendsto.const_mul (a := ‖(2:ℝ)‖ₑ) he0 (Or.inr enorm_ne_top)
        rwa [mul_zero] at h
      have hsum := hc.add h2
      rw [add_zero] at hsum
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) hle
    have hTd : T d = T v := map_weak_eq_of_strong T hw (hD.comp hk.tendsto_atTop)
    rw [inner_testVector_integral_square hUne hU hl χ hχK hχone ψ hψK d,
      inner_testVector_integral_square hUne hU hl χ hχK hχone ψ hψK v, ← hT, hTd]
  rw [← hdv]
  exact hdS

end IGBlueprint.Lib.N25_3
