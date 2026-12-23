import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Geometry
import InteractingSLE.GFF.Markov
import LQGMetric.Field.ZeroBoundaryLaw
import LQGMetric.Field.MarkovHarm
import LQGMetric.Field.MarkovGauss
import LQGMetric.Field.ExistGFF
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! # Node 79.1: the Markov property of a zero-boundary field off a compact set

The field outside a compact set `K` of the window determines the conditional mean of every pairing, the pairing is
conditionally Gaussian, and its conditional variance lies between the variances of the zero-boundary fields of the open
sets inside `K` and around `K`. No regularity of `K` is used (Sheffield, math/0312099, section 2.6). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace InnerProductSpace
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovGauss QuantumZipper QuantumZipper.K3
open scoped ENNReal RealInnerProductSpace Real

namespace IGBlueprint.Lib.N79_1Markov

variable {D : Opens ℂ}

/-! ### Smooth cutoffs and Dirichlet estimates -/

lemma exists_cutoff {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (χ : ℂ → ℝ) (O : Set ℂ), ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      IsOpen O ∧ K ⊆ O ∧ EqOn χ 1 O ∧ ∀ z, χ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨O, hO, hKO, hOW, hOc⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  obtain ⟨V, hV, hOV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hOc hW hOW
  obtain ⟨χ, hχ, hrange, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) hV.isClosed_compl (isClosed_closure (s := O))
    (disjoint_compl_left_iff_subset.2 hOV)
  have hsupp : tsupport χ ⊆ closure V := closure_mono fun z hz => by_contra fun h => hz ((h0 z).1 h)
  refine ⟨χ, O, hχ, hVc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hVW, hO, hKO,
    fun z hz => (h1 z).1 (subset_closure hz), fun z => hrange (mem_range_self z)⟩

lemma sq_norm_gradFeat {g : ℂ → ℝ} (hg : g ∈ zeroSpace (D : Set ℂ)) :
    ‖gradFeat (D : Set ℂ) g‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
  have h := isDNSpace_zeroSpace (D : Set ℂ)
  rw [norm_gradFeat_sq (h.smooth g hg) (h.energy g hg), ← gradEnergy_eq_dirichletEnergyOn D hg]
  rfl

lemma continuous_fderiv_zs {U : Set ℂ} {g : ℂ → ℝ} (hg : g ∈ zeroSpace U) : Continuous (fderiv ℝ g) :=
  hg.1.continuous_fderiv (by simp)

lemma integrable_sq_fderiv {U : Set ℂ} {g : ℂ → ℝ} (hg : g ∈ zeroSpace U) :
    Integrable fun z => ‖fderiv ℝ g z‖ ^ 2 :=
  ((continuous_fderiv_zs hg).norm.pow 2).integrable_of_hasCompactSupport
    ((HasCompactSupport.fderiv ℝ hg.2.1).mono fun z hz h => hz (by simp [h]))

lemma eq_zero_of_norm_gradFeat {g : ℂ → ℝ} (hg : g ∈ zeroSpace (D : Set ℂ))
    (h : ‖gradFeat (D : Set ℂ) g‖ = 0) : g = 0 := by
  have h0 : ∫ z, ‖fderiv ℝ g z‖ ^ 2 = 0 := by
    have := sq_norm_gradFeat hg
    rw [h, zero_pow two_ne_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) (integrable_sq_fderiv hg)).1 h0
  have hfd : (fun z => ‖fderiv ℝ g z‖ ^ 2) = fun _ => (0 : ℝ) :=
    (Continuous.ae_eq_iff_eq volume ((continuous_fderiv_zs hg).norm.pow 2) continuous_const).1 hae
  have hd : ∀ z, fderiv ℝ g z = 0 := fun z =>
    norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (congrFun hfd z))
  have hc := is_const_of_fderiv_eq_zero (hg.1.differentiable (by simp)) hd
  obtain ⟨x, hx⟩ : ∃ x, x ∉ tsupport g := by
    by_contra hne
    push Not at hne
    exact NormedSpace.unbounded_univ ℝ ℂ
      (hg.2.1.isCompact.isBounded.subset fun x _ => hne x)
  funext z
  rw [hc z x, image_eq_zero_of_notMem_tsupport hx]
  rfl

/-- The representer pairs as the density, also when no test function has positive energy. -/
lemma pair_zbRiesz (hD : ZBAdmissible D) (ψ : TestOn D) {g : ℂ → ℝ} (hg : g ∈ zeroSpace (D : Set ℂ)) :
    ⟪zbRiesz D ψ, gradFeat (D : Set ℂ) g⟫ = ∫ x, g x * ψ x := by
  by_cases h : ‖gradFeat (D : Set ℂ) g‖ = 0
  · rw [norm_eq_zero.1 h, inner_zero_right]
    simp [eq_zero_of_norm_gradFeat hg h]
  · refine inner_zbRiesz_gradFeat hD ⟨g, hg, ?_⟩ ψ hg
    have hs := norm_gradFeat_sq ((isDNSpace_zeroSpace (D : Set ℂ)).smooth g hg)
      ((isDNSpace_zeroSpace (D : Set ℂ)).energy g hg)
    exact hs ▸ pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) 2

lemma l1_bound (hD : ZBAdmissible D) (ρ : TestOn D) (hρ : ∀ z, 0 ≤ ρ z) :
    ∃ N, 0 ≤ N ∧ ∀ g ∈ zeroSpace (D : Set ℂ), ∫ z, |g z| * ρ z ≤ N * ‖gradFeat (D : Set ℂ) g‖ := by
  refine ⟨‖zbRiesz D ρ‖, norm_nonneg _, fun g hg => ?_⟩
  have hρi : Integrable ρ := ρ.contDiff.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set a := ε / (∫ z, ρ z + 1 * ρ z) + 0 with ha_def
  obtain ⟨a, ha, haε⟩ : ∃ a : ℝ, 0 < a ∧ a * ∫ z, ρ z ≤ ε := by
    have h0 : 0 ≤ ∫ z, ρ z := integral_nonneg hρ
    refine ⟨ε / ((∫ z, ρ z) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set w : ℂ → ℝ := fun z => Real.sqrt (g z ^ 2 + a ^ 2) - a with hw
  have hpos : ∀ z, 0 < g z ^ 2 + a ^ 2 := fun z => by positivity
  have hsupp : Function.support w ⊆ Function.support g := fun z hz h => hz (by
    simp [hw, h, Real.sqrt_sq ha.le])
  have hwm : w ∈ zeroSpace (D : Set ℂ) :=
    ⟨((hg.1.pow 2).add contDiff_const).sqrt (fun z => (hpos z).ne') |>.sub contDiff_const,
      hg.2.1.mono' (hsupp.trans (subset_tsupport _)), (closure_mono hsupp).trans hg.2.2⟩
  have hfd : ∀ z, ‖fderiv ℝ w z‖ ≤ ‖fderiv ℝ g z‖ := by
    intro z
    have hd : HasFDerivAt g (fderiv ℝ g z) z := (hg.1.differentiable (by simp) z).hasFDerivAt
    have h1 := (((hd.pow 2).add_const (a ^ 2)).sqrt (hpos z).ne').sub_const a
    have h2 : fderiv ℝ w z = (g z / Real.sqrt (g z ^ 2 + a ^ 2)) • fderiv ℝ g z := by
      rw [show w = fun z => Real.sqrt (g z ^ 2 + a ^ 2) - a from hw, h1.fderiv]
      ext v
      simp
      ring
    rw [h2, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _))
    exact Real.abs_le_sqrt (by nlinarith)
  have hgrad : ‖gradFeat (D : Set ℂ) w‖ ≤ ‖gradFeat (D : Set ℂ) g‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq_norm_gradFeat hwm, sq_norm_gradFeat hg]
    refine mul_le_mul_of_nonneg_left (integral_mono (integrable_sq_fderiv hwm)
      (integrable_sq_fderiv hg) fun z => ?_) (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) (hfd z) 2
  have hint : ∀ u : ℂ → ℝ, Continuous u → Integrable fun z => u z * ρ z := fun u hu =>
    (hu.mul ρ.contDiff.continuous).integrable_of_hasCompactSupport ρ.hasCompactSupport.mul_left
  have hle : ∀ z, |g z| * ρ z ≤ w z * ρ z + a * ρ z := fun z => by
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hρ z)
    simp only [hw, sub_add_cancel]
    exact Real.abs_le_sqrt (by nlinarith)
  calc ∫ z, |g z| * ρ z ≤ ∫ z, (w z * ρ z + a * ρ z) :=
        integral_mono (hint _ hg.1.continuous.abs) ((hint _ hwm.1.continuous).add (hρi.const_mul a)) hle
    _ = (∫ z, w z * ρ z) + a * ∫ z, ρ z := by
        rw [integral_add (hint _ hwm.1.continuous) (hρi.const_mul a), integral_const_mul]
    _ ≤ ‖zbRiesz D ρ‖ * ‖gradFeat (D : Set ℂ) g‖ + ε := by
        refine add_le_add ?_ haε
        rw [← pair_zbRiesz hD ρ hwm]
        exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _))

/-- On a compact part of an admissible window a test function is bounded in `L²` by its energy. -/
lemma l2_bound (hD : ZBAdmissible D) {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ C, 0 ≤ C ∧ ∀ g ∈ zeroSpace (D : Set ℂ), ∫ z in K, g z ^ 2 ≤ C * ‖gradFeat (D : Set ℂ) g‖ ^ 2 := by
  obtain ⟨χ, O, hχ, hχc, hχD, -, hKO, hχ1, hχI⟩ := exists_cutoff hK D.isOpen hKD
  obtain ⟨ρ, O', hρ, hρc, hρD, -, hTO, hρ1, hρI⟩ := exists_cutoff hχc.isCompact D.isOpen hχD
  obtain ⟨N, hN, hl1⟩ := l1_bound hD ⟨ρ, hρ, hρc, hρD⟩ (fun z => (hρI z).1)
  set T := tsupport χ with hT
  have hTc : IsCompact T := hχc.isCompact
  have hfχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous hfχ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℂ) 1
  set A := Real.sqrt (volume.real T) * Real.sqrt (2 * π) + M * N with hA
  refine ⟨((c : ℝ) * A) ^ 2, sq_nonneg _, fun g hg => ?_⟩
  set u : ℂ → ℝ := fun z => χ z * g z with hu
  have huc : ContDiff ℝ (⊤ : ℕ∞) u := hχ.mul hg.1
  have hus : HasCompactSupport u := hg.2.1.mul_left
  have hfg := continuous_fderiv_zs hg
  have hfu : Continuous (fderiv ℝ u) := huc.continuous_fderiv (by simp)
  have hGi : Integrable (T.indicator fun z => ‖fderiv ℝ g z‖) :=
    (hfg.norm.continuousOn.integrableOn_compact hTc).integrable_indicator hTc.measurableSet
  have hρi : Integrable fun z => |g z| * ρ z :=
    (hg.1.continuous.abs.mul hρ.continuous).integrable_of_hasCompactSupport hρc.mul_left
  have hpt : ∀ z, ‖fderiv ℝ u z‖ ≤ T.indicator (fun z => ‖fderiv ℝ g z‖) z + M * (|g z| * ρ z) := by
    intro z
    by_cases hz : z ∈ T
    · have hd : fderiv ℝ u z = χ z • fderiv ℝ g z + g z • fderiv ℝ χ z :=
        fderiv_mul (hχ.differentiable (by simp) z) (hg.1.differentiable (by simp) z)
      rw [hd, indicator_of_mem hz, hρ1 (hTO hz), Pi.one_apply, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχI z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχI z).2
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
    · have h0 : fderiv ℝ u z = 0 := fderiv_of_notMem_tsupport ℝ fun h => hz (tsupport_mul_subset_left h)
      rw [h0, norm_zero, indicator_of_notMem hz, zero_add]
      exact mul_nonneg hM0 (mul_nonneg (abs_nonneg _) (hρI z).1)
  have hfui : Integrable (fun z => ‖fderiv ℝ u z‖) :=
    hfu.norm.integrable_of_hasCompactSupport (hus.fderiv ℝ).norm
  have hTg : ∫ z in T, ‖fderiv ℝ g z‖ ≤ Real.sqrt (volume.real T) * Real.sqrt (∫ z, ‖fderiv ℝ g z‖ ^ 2) := by
    have := Fact.mk (hTc.measure_lt_top (μ := volume))
    have hmem : MemLp (fun z => ‖fderiv ℝ g z‖) (ENNReal.ofReal 2) (volume.restrict T) := by
      refine MemLp.restrict T ?_
      exact hfg.norm.memLp_of_hasCompactSupport (hg.2.1.fderiv ℝ).norm
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict T) (p := 2) (q := 2)
      (f := fun _ => (1 : ℝ)) (g := fun z => ‖fderiv ℝ g z‖) Real.HolderConjugate.two_two
      (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun _ => norm_nonneg _)
      (memLp_const 1) hmem
    simp only [one_mul, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ, Real.rpow_two, one_pow] at h
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact setIntegral_le_integral (integrable_sq_fderiv hg) (Eventually.of_forall fun _ => sq_nonneg _)
  have hsq : Real.sqrt (∫ z, ‖fderiv ℝ g z‖ ^ 2) = Real.sqrt (2 * π) * ‖gradFeat (D : Set ℂ) g‖ := by
    have h := sq_norm_gradFeat hg
    have h2 : ∫ z, ‖fderiv ℝ g z‖ ^ 2 = 2 * π * ‖gradFeat (D : Set ℂ) g‖ ^ 2 := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    rw [h2, Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
  have h1 : ∫ z, ‖fderiv ℝ u z‖ ≤ A * ‖gradFeat (D : Set ℂ) g‖ := by
    calc ∫ z, ‖fderiv ℝ u z‖ ≤ ∫ z, (T.indicator (fun z => ‖fderiv ℝ g z‖) z + M * (|g z| * ρ z)) :=
          integral_mono hfui (hGi.add (hρi.const_mul M)) hpt
      _ = (∫ z in T, ‖fderiv ℝ g z‖) + M * ∫ z, |g z| * ρ z := by
          rw [integral_add hGi (hρi.const_mul M), integral_indicator hTc.measurableSet, integral_const_mul]
      _ ≤ Real.sqrt (volume.real T) * (Real.sqrt (2 * π) * ‖gradFeat (D : Set ℂ) g‖) +
            M * (N * ‖gradFeat (D : Set ℂ) g‖) :=
          add_le_add (hsq ▸ hTg) (mul_le_mul_of_nonneg_left (hl1 g hg) hM0)
      _ = A * ‖gradFeat (D : Set ℂ) g‖ := by rw [hA]; ring
  have hgns : eLpNorm u 2 volume ≤ c * eLpNorm (fderiv ℝ u) 1 volume := by
    have h2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    exact eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (huc.of_le (by simp)) hus (p := 1) (p' := 2)
      le_rfl (by rw [h2]; norm_num) (by rw [h2]; norm_num)
  have humem : MemLp u 2 volume := huc.continuous.memLp_of_hasCompactSupport hus
  have hA0 : 0 ≤ A := by positivity
  have h3 : eLpNorm u 2 volume ≤ ENNReal.ofReal ((c : ℝ) * A * ‖gradFeat (D : Set ℂ) g‖) := by
    refine hgns.trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      (hfu.integrable_of_hasCompactSupport (hus.fderiv ℝ)), mul_assoc, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _
  have h4 : ∫ z, u z ^ 2 ≤ ((c : ℝ) * A * ‖gradFeat (D : Set ℂ) g‖) ^ 2 := by
    have h5 : ‖humem.toLp u‖ ≤ (c : ℝ) * A * ‖gradFeat (D : Set ℂ) g‖ := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
    have h6 : ‖humem.toLp u‖ ^ 2 = ∫ z, u z ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [humem.coeFn_toLp] with z hz
      rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    exact h6 ▸ pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h7 : ∫ z in K, g z ^ 2 = ∫ z in K, u z ^ 2 :=
    setIntegral_congr_fun hK.measurableSet fun z hz => by simp [hu, hχ1 (hKO hz)]
  rw [h7, ← mul_pow]
  refine (setIntegral_le_integral ?_ (Eventually.of_forall fun _ => sq_nonneg _)).trans h4
  exact humem.integrable_sq

/-! ### The Dirichlet space of the window -/

/-- `H₀¹(D)`. -/
abbrev H (D : Opens ℂ) := gradClosure (D : Set ℂ) (zeroSpace (D : Set ℂ))

/-- The representer in `H₀¹(D)` of `g ↦ ∫ g ψ`. -/
def R (hD : ZBAdmissible D) : TestOn D →ₗ[ℝ] H D where
  toFun ψ := ⟨zbRiesz D ψ, zbRiesz_mem ψ⟩
  map_add' ψ χ := Subtype.ext <| eq_of_mem_gradClosure (zbRiesz_mem _)
    (add_mem (zbRiesz_mem ψ) (zbRiesz_mem χ)) fun g hg => by
      rw [Submodule.coe_add]
      dsimp only
      rw [inner_add_left, pair_zbRiesz hD _ hg, pair_zbRiesz hD _ hg, pair_zbRiesz hD _ hg,
        ← integral_add]
      · exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
      all_goals exact (hg.1.continuous.mul (TestFunction.contDiff _).continuous
        ).integrable_of_hasCompactSupport hg.2.1.mul_right
  map_smul' a ψ := Subtype.ext <| eq_of_mem_gradClosure (zbRiesz_mem _)
    (Submodule.smul_mem _ a (zbRiesz_mem ψ)) fun g hg => by
      rw [RingHom.id_apply, Submodule.coe_smul]
      dsimp only
      rw [real_inner_smul_left, pair_zbRiesz hD _ hg, pair_zbRiesz hD _ hg, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        change g x * (a * ψ x) = a * (g x * ψ x); ring)

lemma inner_grad_R (hD : ZBAdmissible D) (g : zsSub (D : Set ℂ)) (ψ : TestOn D) :
    ⟪gradLin D g, R hD ψ⟫ = ∫ x, g.1 x * ψ x := by
  rw [real_inner_comm]
  exact pair_zbRiesz hD ψ g.2

/-- The Riesz vector of `-Δg/2π` is `∇g`. -/
lemma R_cmTestOn (hD : ZBAdmissible D) (g : zsSub (D : Set ℂ)) : R hD (cmTestOn g) = gradLin D g := by
  obtain ⟨Ω, _, P, h, _, hh⟩ := GFFExist.exists_wholePlaneGFF
  exact Subtype.ext (zbRiesz_cmTestOn hh hD g)

lemma denseRange_R (hD : ZBAdmissible D) : DenseRange (R hD) :=
  (denseRange_gradLin D).mono (range_subset_iff.2 fun g => ⟨cmTestOn g, R_cmTestOn hD g⟩)

lemma cov_eq_inner_R (hD : ZBAdmissible D) (φ ψ : TestOn D) :
    zeroGFFTestCov D φ ψ = ⟪R hD φ, R hD ψ⟫ :=
  zeroGFFTestCov_eq_inner hD φ ψ

lemma inner_grad_grad (hD : ZBAdmissible D) (g k : zsSub (D : Set ℂ)) :
    ⟪gradLin D g, gradLin D k⟫ = ∫ x, g.1 x * cmTestOn k x := by
  rw [← R_cmTestOn hD k, inner_grad_R]

/-- `H₀¹(V)` inside `H₀¹(D)`. -/
def incl {V : Set ℂ} (hVD : V ⊆ D) : zsSub V →ₗ[ℝ] H D :=
  (gradLin D).comp
    { toFun := InteractingSLE.GFF.zsSubIncl hVD
      map_add' := fun _ _ => rfl
      map_smul' := fun a g => by rw [RingHom.id_apply]; exact Subtype.ext rfl }

def sub {V : Set ℂ} (hVD : V ⊆ D) : Submodule ℝ (H D) := (LinearMap.range (incl hVD)).topologicalClosure

/-- The tests whose support misses `K`. -/
def offTests (D : Opens ℂ) (K : Set ℂ) := {ψ : TestOn D // Disjoint (tsupport (ψ : ℂ → ℝ)) K}

def off (hD : ZBAdmissible D) (K : Set ℂ) : Submodule ℝ (H D) :=
  (Submodule.span ℝ (range fun ψ : offTests D K => R hD ψ.1)).topologicalClosure

instance {V : Set ℂ} (hVD : V ⊆ D) : CompleteSpace (sub hVD) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance (hD : ZBAdmissible D) (K : Set ℂ) : CompleteSpace (off hD K) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- A vector of `H₀¹(D)` orthogonal to all tests off `K` lies in `H₀¹(V)` for every open `V ⊇ K`. -/
theorem mem_sub_of_orth (hD : ZBAdmissible D) {K : Set ℂ} (hK : IsCompact K) {V : Set ℂ} (hV : IsOpen V)
    (hKV : K ⊆ V) (hVD : V ⊆ D) {v : H D} (hv : ∀ ψ : offTests D K, ⟪v, R hD ψ.1⟫ = 0) : v ∈ sub hVD := by
  obtain ⟨χ, O, hχ, hχc, hχV, hO, hKO, hχ1, hχI⟩ := exists_cutoff hK hV hKV
  have hmul : ∀ g : zsSub (D : Set ℂ), (fun z => χ z * g.1 z) ∈ zeroSpace V := fun g =>
    ⟨hχ.mul g.2.1, g.2.2.1.mul_left, (tsupport_mul_subset_left).trans hχV⟩
  let m : zsSub (D : Set ℂ) →ₗ[ℝ] zsSub V :=
    { toFun := fun g => ⟨fun z => χ z * g.1 z, hmul g⟩
      map_add' := fun g k => Subtype.ext (funext fun z => mul_add _ _ _)
      map_smul' := fun a g => Subtype.ext (funext fun z => by
        change χ z * (a * g.1 z) = a * (χ z * g.1 z); ring) }
  set M := (incl hVD).comp m with hM
  obtain ⟨C, hC0, hC⟩ := l2_bound hD hχc.isCompact (hχV.trans hVD)
  have hfχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous hfχ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbound : ∀ g : zsSub (D : Set ℂ),
      ‖M g‖ ≤ Real.sqrt (2 + (2 * π)⁻¹ * (2 * B ^ 2 * C)) * ‖gradLin D g‖ := by
    intro g
    have hg := g.2
    have hMg : (m g).1 ∈ zeroSpace (D : Set ℂ) := (InteractingSLE.GFF.zsSubIncl hVD (m g)).2
    change ‖gradFeat (D : Set ℂ) (m g).1‖ ≤ _ * ‖gradFeat (D : Set ℂ) g.1‖
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_norm_gradFeat hMg]
    set T := tsupport χ
    have hTm : MeasurableSet T := (isClosed_tsupport _).measurableSet
    have hg2 : Integrable (T.indicator fun z => g.1 z ^ 2) :=
      ((g.2.1.continuous.pow 2).continuousOn.integrableOn_compact hχc.isCompact).integrable_indicator hTm
    have hpt : ∀ z, ‖fderiv ℝ (m g).1 z‖ ^ 2 ≤
        2 * ‖fderiv ℝ g.1 z‖ ^ 2 + 2 * B ^ 2 * T.indicator (fun z => g.1 z ^ 2) z := by
      intro z
      have hd : fderiv ℝ (m g).1 z = χ z • fderiv ℝ g.1 z + g.1 z • fderiv ℝ χ z :=
        fderiv_mul (hχ.differentiable (by simp) z) (g.2.1.differentiable (by simp) z)
      have h1 : ‖χ z • fderiv ℝ g.1 z‖ ≤ ‖fderiv ℝ g.1 z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχI z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχI z).2
      have h2 : ‖g.1 z • fderiv ℝ χ z‖ ^ 2 ≤ B ^ 2 * T.indicator (fun z => g.1 z ^ 2) z := by
        by_cases hz : z ∈ T
        · rw [indicator_of_mem hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB z) 2) (sq_nonneg _)
        · rw [fderiv_of_notMem_tsupport ℝ hz, smul_zero, norm_zero, indicator_of_notMem hz, mul_zero,
            zero_pow two_ne_zero]
      have h3 : ‖fderiv ℝ (m g).1 z‖ ≤ ‖fderiv ℝ g.1 z‖ + ‖g.1 z • fderiv ℝ χ z‖ :=
        hd ▸ (norm_add_le _ _).trans (add_le_add h1 le_rfl)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2,
        sq_nonneg (‖fderiv ℝ g.1 z‖ - ‖g.1 z • fderiv ℝ χ z‖)]
    have hI : ∫ z, ‖fderiv ℝ (m g).1 z‖ ^ 2 ≤
        2 * (∫ z, ‖fderiv ℝ g.1 z‖ ^ 2) + 2 * B ^ 2 * ∫ z in T, g.1 z ^ 2 := by
      rw [← integral_indicator hTm, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrable_sq_fderiv g.2).const_mul 2) (hg2.const_mul _)]
      exact integral_mono (integrable_sq_fderiv hMg)
        (((integrable_sq_fderiv g.2).const_mul 2).add (hg2.const_mul _)) hpt
    have h2π : ∫ z, ‖fderiv ℝ g.1 z‖ ^ 2 = 2 * π * ‖gradFeat (D : Set ℂ) g.1‖ ^ 2 := by
      rw [sq_norm_gradFeat g.2, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hC g.1 g.2) (by positivity))) (by positivity)).trans (le_of_eq ?_)
    rw [h2π]
    have : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
  set E := M.extendOfNorm (gradLin D) with hE
  have hEg : ∀ g, E (gradLin D g) = M g := fun g =>
    LinearMap.extendOfNorm_eq (denseRange_gradLin D) ⟨_, hbound⟩ g
  have hEsub : ∀ x, E x ∈ sub hVD := by
    refine fun x => (denseRange_gradLin D).induction_on (p := fun x => E x ∈ sub hVD) x
      ((Submodule.isClosed_topologicalClosure _).preimage E.continuous) fun g => ?_
    rw [hEg]
    exact Submodule.le_topologicalClosure _ ⟨m g, rfl⟩
  suffices E v = v from this ▸ hEsub v
  refine ext_inner_right ℝ fun w => ?_
  refine (denseRange_gradLin D).induction_on (p := fun w => ⟪E v, w⟫ = ⟪v, w⟫) w
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) fun φ => ?_
  set χφ : zsSub (D : Set ℂ) := InteractingSLE.GFF.zsSubIncl hVD (m φ) with hχφ
  have hi : ∀ a : zsSub (D : Set ℂ), ∀ t : TestOn D, Integrable fun x => a.1 x * t x := fun a t =>
    (a.2.1.continuous.mul (TestFunction.contDiff _).continuous).integrable_of_hasCompactSupport
      a.2.2.1.mul_right
  have hχt : ContDiff ℝ (⊤ : ℕ∞) fun x => χ x * cmTestOn φ x := hχ.mul (cmTestOn φ).contDiff
  set t : TestOn D := ⟨fun x => χ x * cmTestOn φ x, hχt, (cmTestOn φ).hasCompactSupport.mul_left,
    (tsupport_mul_subset_right).trans (cmTestOn φ).tsupport_subset⟩ with ht
  set ρ : TestOn D := t - cmTestOn χφ with hρ
  have key : ∀ x : H D, ⟪E x, gradLin D φ⟫ = ⟪x, gradLin D χφ⟫ + ⟪x, R hD ρ⟫ := by
    intro x
    refine (denseRange_gradLin D).induction_on
      (p := fun x => ⟪E x, gradLin D φ⟫ = ⟪x, gradLin D χφ⟫ + ⟪x, R hD ρ⟫) x
      (isClosed_eq (E.continuous.inner continuous_const)
        ((continuous_id.inner continuous_const).add (continuous_id.inner continuous_const))) fun g => ?_
    rw [hEg, show M g = gradLin D (InteractingSLE.GFF.zsSubIncl hVD (m g)) from rfl, hρ,
      map_sub, inner_sub_right, R_cmTestOn, add_sub_cancel, inner_grad_grad hD, inner_grad_R]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change (χ x * g.1 x) * cmTestOn φ x = g.1 x * (χ x * cmTestOn φ x); ring)
  have hoff : ∀ s : TestOn D, (∀ x ∈ O, s x = 0) → ⟪v, R hD s⟫ = 0 := fun s hs => by
    refine hv ⟨s, Disjoint.mono_right hKO ?_⟩
    have hsub : Function.support (s : ℂ → ℝ) ⊆ Oᶜ := fun x hx h => hx (hs x h)
    exact disjoint_compl_left.mono_left (closure_minimal hsub hO.isClosed_compl)
  have hlap : ∀ (a b : ℂ → ℝ) (x : ℂ), a =ᶠ[𝓝 x] b → Laplacian.laplacian a x = Laplacian.laplacian b x :=
    fun a b x h => (laplacian_congr_nhds h).eq_of_nhds
  have hcm : ∀ (a : zsSub (D : Set ℂ)) x, cmTestOn a x = -(2 * π)⁻¹ * Laplacian.laplacian a.1 x :=
    fun a x => rfl
  have h1 : ⟪v, R hD ρ⟫ = 0 := by
    refine hoff ρ fun x hx => ?_
    have he : χφ.1 =ᶠ[𝓝 x] φ.1 := by
      filter_upwards [hO.mem_nhds hx] with y hy
      change χ y * φ.1 y = φ.1 y
      rw [hχ1 hy, Pi.one_apply, one_mul]
    change χ x * cmTestOn φ x - cmTestOn χφ x = 0
    rw [hχ1 hx, Pi.one_apply, one_mul, hcm, hcm, hlap _ _ x he, sub_self]
  have h2 : ⟪v, gradLin D (φ - χφ)⟫ = 0 := by
    rw [← R_cmTestOn hD]
    refine hoff _ fun x hx => ?_
    have he : (φ - χφ).1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      change φ.1 y - χ y * φ.1 y = 0
      rw [hχ1 hy, Pi.one_apply, one_mul, sub_self]
    rw [hcm, hlap _ _ x he]
    simp [laplacian_const]
  rw [key v, h1, add_zero]
  rw [map_sub, inner_sub_right, sub_eq_zero] at h2
  exact h2.symm

/-! ### Variances -/

lemma eq_norm_of_pairings {M E F : Type*} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (a : M →ₗ[ℝ] E) (b : M →ₗ[ℝ] F) (hab : ∀ g, ‖a g‖ = ‖b g‖) {x : E} {y : F}
    (hx : x ∈ closure (range a)) (hy : y ∈ closure (range b)) (h : ∀ g, ⟪a g, x⟫ = ⟪b g, y⟫) :
    ‖x‖ = ‖y‖ := by
  have hin : ∀ g k, ⟪a g, a k⟫ = ⟪b g, b k⟫ := fun g k => by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
      ← map_add, hab, hab, hab]
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hx
  choose g hg using hu
  have hax : Tendsto (fun n => a (g n)) atTop (𝓝 x) := by simpa only [hg] using hux
  have hbc : CauchySeq fun n => b (g n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hax.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub, ← hab, map_sub, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨y', hy'⟩ := cauchySeq_tendsto_of_complete hbc
  have hpair : ∀ k, ⟪b k, y'⟫ = ⟪b k, y⟫ := fun k => by
    refine tendsto_nhds_unique (tendsto_const_nhds.inner hy') ?_
    rw [← h k]
    simpa only [← hin] using tendsto_const_nhds (x := a k).inner hax
  have hyy : y = y' := by
    have hy'c : y' ∈ closure (range b) :=
      mem_closure_of_tendsto hy' (Eventually.of_forall fun n => mem_range_self _)
    have hmem : y - y' ∈ (LinearMap.range b).topologicalClosure := by
      refine sub_mem ?_ ?_
      all_goals
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range]
        assumption
    have horth : y - y' ∈ (LinearMap.range b).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      rintro _ ⟨k, rfl⟩
      rw [inner_sub_right, hpair, sub_self]
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem horth
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  rw [hyy]
  refine tendsto_nhds_unique hax.norm ?_
  simpa only [hab] using hy'.norm

/-- The part of the representer of `f` in `H₀¹(V)` has the variance of the zero-boundary field of `V`. -/
theorem norm_proj_sq (hD : ZBAdmissible D) {V : Opens ℂ} (hVD : (V : Set ℂ) ⊆ D) (f : TestOn D)
    (hf : tsupport (f : ℂ → ℝ) ⊆ V) :
    ‖(sub (D := D) (V := V) hVD).starProjection (R hD f)‖ ^ 2 = zeroGFFTestCov V f f := by
  have hV : ZBAdmissible V := InteractingSLE.GFF.zbAdmissible_mono hVD hD
  set f' : TestOn V := ⟨f, f.contDiff, f.hasCompactSupport, hf⟩
  have hff : zeroGFFTestCov V f f = ⟪R hV f', R hV f'⟫ := cov_eq_inner_R hV f' f'
  rw [hff, real_inner_self_eq_norm_sq]
  congr 1
  refine eq_norm_of_pairings (incl (D := D) (V := V) hVD) (gradLin V) (fun g => ?_) ?_
    (denseRange_gradLin V _) fun g => ?_
  · change ‖gradFeat (D : Set ℂ) g.1‖ = ‖gradFeat (V : Set ℂ) g.1‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h1 : g.1 ∈ zeroSpace (D : Set ℂ) := (InteractingSLE.GFF.zsSubIncl hVD g).2
    rw [sq_norm_gradFeat h1, sq_norm_gradFeat g.2]
  · have h := (sub (D := D) (V := V) hVD).starProjection_apply_mem (R hD f)
    rwa [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
  · rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (show incl hVD g ∈ sub hVD from
        Submodule.le_topologicalClosure _ ⟨g, rfl⟩), inner_grad_R]
    exact (show ⟪incl hVD g, R hD f⟫ = ∫ x, g.1 x * f x from
      inner_grad_R hD (InteractingSLE.GFF.zsSubIncl hVD g) f)

/-- The squared distance of the representer of `f` to the span of the tests off `K`. -/
def condVar (hD : ZBAdmissible D) (K : Set ℂ) (f : TestOn D) : ℝ :=
  ‖R hD f - (off hD K).starProjection (R hD f)‖ ^ 2

theorem cov_le_condVar (hD : ZBAdmissible D) {K : Set ℂ} {W : Opens ℂ} (hWD : (W : Set ℂ) ⊆ D) (hWK : (W : Set ℂ) ⊆ K)
    (f : TestOn D) (hf : tsupport (f : ℂ → ℝ) ⊆ W) : zeroGFFTestCov W f f ≤ condVar hD K f := by
  rw [← norm_proj_sq hD hWD f hf, condVar]
  set r := R hD f
  set z := (sub (D := D) (V := W) hWD).starProjection r with hz
  have hzm : z ∈ sub (D := D) (V := W) hWD := Submodule.starProjection_apply_mem _ _
  have hzoff : z ∈ (off hD K)ᗮ := by
    rw [off, Submodule.orthogonal_closure]
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ψ, rfl⟩ := hy
      have hcl : IsClosed {x : H D | ⟪x, R hD ψ.1⟫ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      refine closure_minimal (s := range (incl (D := D) (V := W) hWD)) (t := {x : H D | ⟪x, R hD ψ.1⟫ = 0})
        ?_ hcl ?_
      · rintro _ ⟨g, rfl⟩
        change ⟪gradLin D (InteractingSLE.GFF.zsSubIncl hWD g), R hD ψ.1⟫ = 0
        rw [inner_grad_R]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        change g.1 x * ψ.1 x = 0
        by_cases hx : x ∈ tsupport g.1
        · rw [image_eq_zero_of_notMem_tsupport (f := (ψ.1 : ℂ → ℝ)) fun h =>
            Set.disjoint_left.1 ψ.2 h (hWK (g.2.2.2 hx)), mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      · rwa [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
    | zero => exact inner_zero_right _
    | add y w _ _ hy hw => rw [inner_add_right, hy, hw, add_zero]
    | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
  have h1 : ⟪r, z⟫ = ‖z‖ ^ 2 := by
    have h := Submodule.starProjection_inner_eq_zero (K := sub (D := D) (V := W) hWD) r z hzm
    rw [inner_sub_left, sub_eq_zero] at h
    rw [← real_inner_self_eq_norm_sq]
    exact h
  have h2 : ⟪(off hD K).starProjection r, z⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) hzoff
  have h3 : ‖z‖ ^ 2 ≤ ‖r - (off hD K).starProjection r‖ * ‖z‖ := by
    rw [← h1, show ⟪r, z⟫ = ⟪r - (off hD K).starProjection r, z⟫ by rw [inner_sub_left, h2, sub_zero]]
    exact real_inner_le_norm _ _
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rcases (norm_nonneg z).eq_or_lt with h | h
  · exact h ▸ norm_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [sq] at h3) h

theorem condVar_le_cov (hD : ZBAdmissible D) {K : Set ℂ} (hK : IsCompact K) {V : Opens ℂ} (hKV : K ⊆ V)
    (hVD : (V : Set ℂ) ⊆ D) (f : TestOn D) (hf : tsupport (f : ℂ → ℝ) ⊆ V) : condVar hD K f ≤ zeroGFFTestCov V f f := by
  rw [← norm_proj_sq hD hVD f hf, condVar]
  set r := R hD f
  set z := (sub (D := D) (V := V) hVD).starProjection r
  have hmem : r - z ∈ off hD K := by
    rw [← Submodule.orthogonal_orthogonal (off hD K), Submodule.mem_orthogonal]
    intro v hv
    have hvs : v ∈ sub (D := D) (V := V) hVD := mem_sub_of_orth hD hK V.isOpen hKV hVD fun ψ => by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self ψ))) hv
    exact Submodule.inner_right_of_mem_orthogonal hvs
      ((sub (D := D) (V := V) hVD).sub_starProjection_mem_orthogonal r)
  have h := (off hD K).starProjection_minimal r
  have hle : ‖r - (off hD K).starProjection r‖ ≤ ‖z‖ := by
    refine h ▸ ciInf_le_of_le ⟨0, ?_⟩ ⟨r - z, hmem⟩ (by rw [sub_sub_cancel])
    rintro _ ⟨w, rfl⟩
    exact norm_nonneg _
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-! ### The field -/

lemma covariance_of_ae {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {a b c d : Ω → ℝ}
    (h1 : a =ᵐ[P] b) (h2 : c =ᵐ[P] d) : cov[a, c; P] = cov[b, d; P] := by
  unfold covariance
  rw [integral_congr_ae h1, integral_congr_ae h2]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with ω e1 e2
  rw [e1, e2]

theorem condExp_zero (hD : ZBAdmissible D) {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistOn D} (hh : IsZeroBoundaryGFF D h P) (K : Set ℂ) (f : TestOn D) :
    ∃ Y Z : Ω → ℝ,
      StronglyMeasurable[MeasurableSpace.comap (fun ω (ψ : offTests D K) => h ω ψ.1) inferInstance] Y ∧
      (fun ω => h ω f) =ᵐ[P] Y + Z ∧
      Indep (MeasurableSpace.comap Z inferInstance)
        (MeasurableSpace.comap (fun ω (ψ : offTests D K) => h ω ψ.1) inferInstance) P ∧
      AEMeasurable Z P ∧ P.map Z = gaussianReal 0 (Real.toNNReal (condVar hD K f)) := by
  set G := MeasurableSpace.comap (fun ω (ψ : offTests D K) => h ω ψ.1) inferInstance with hG
  letI : MeasurableSpace Ω := m0
  set X : TestOn D → Ω → ℝ := fun φ ω => h ω φ with hX
  have hp := hh.process
  have hX2 : ∀ φ, MemLp (X φ) 2 P := fun φ => (hp.gaussian.hasGaussianLaw_eval φ).memLp_two
  let E : TestOn D →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun φ => (hX2 φ).toLp (X φ)
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_add (h ω) a b)
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_smul (h ω) c a) }
  have hEae : ∀ φ, (E φ : Ω → ℝ) =ᵐ[P] X φ := fun φ => (hX2 φ).coeFn_toLp
  have hcov : ∀ a b : Lp ℝ 2 P, (∫ ω, a ω ∂P) = 0 → cov[a, b; P] = ⟪a, b⟫ := fun a b ha => by
    rw [covariance, ha, L2.inner_def]
    simp only [sub_zero]
    have hb : Integrable b P := (Lp.memLp b).integrable one_le_two
    have ha' : Integrable a P := (Lp.memLp a).integrable one_le_two
    have hab : Integrable (fun ω => a ω * b ω) P := (Lp.memLp a).integrable_mul (Lp.memLp b)
    rw [show (fun ω => a ω * (b ω - ∫ x, b x ∂P)) = fun ω => a ω * b ω - a ω * ∫ x, b x ∂P by
      funext ω; ring, integral_sub hab (ha'.mul_const _), integral_mul_const, ha, zero_mul, sub_zero]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [mul_comm])
  have hE0 : ∀ φ, ∫ ω, E φ ω ∂P = 0 := fun φ => (integral_congr_ae (hEae φ)).trans (hp.centered φ)
  have hEin : ∀ a b, ⟪E a, E b⟫ = ⟪R hD a, R hD b⟫ := fun a b => by
    rw [← hcov _ _ (hE0 a), ← cov_eq_inner_R hD, ← hp.covariance_eq]
    exact covariance_of_ae (hEae a) (hEae b)
  have hEn : ∀ a, ‖E a‖ = ‖R hD a‖ := fun a => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hEin]
  set J := E.extendOfNorm (R hD) with hJ
  have hJR : ∀ a, J (R hD a) = E a := fun a =>
    LinearMap.extendOfNorm_eq (denseRange_R hD) ⟨1, fun b => by rw [one_mul, hEn]⟩ a
  have hJn : ∀ x, ‖J x‖ = ‖x‖ := fun x =>
    (denseRange_R hD).induction_on (p := fun x => ‖J x‖ = ‖x‖) x
      (isClosed_eq J.continuous.norm continuous_norm) fun a => by rw [hJR, hEn]
  have hJin : ∀ x y, ⟪J x, J y⟫ = ⟪x, y⟫ := fun x y =>
    (LinearIsometry.inner_map_map ⟨J.toLinearMap, hJn⟩ x y)
  have hJg : ∀ x, J x ∈ gaussSpace X hX2 := fun x =>
    (denseRange_R hD).induction_on (p := fun x => J x ∈ gaussSpace X hX2) x
      ((Submodule.isClosed_topologicalClosure _).preimage J.continuous) fun a => by
        rw [hJR]; exact toLp_mem_gaussSpace hX2 a
  have hgauss : ∀ x, IsCGauss P (J x) := fun x =>
    isCGauss_of_mem_gaussSpace hp.gaussian hp.centered hX2 (hJg x)
  set r := R hD f
  set s := (off hD K).starProjection r with hs
  have hGle : G ≤ m0 := by
    refine Measurable.comap_le (measurable_pi_iff.2 fun ψ => ?_)
    exact (measurable_distOn_apply _).comp hh.measurable
  have hsm : AEStronglyMeasurable[G] (J s : Ω → ℝ) P := by
    have hcl : IsClosed {x : H D | J x ∈ lpMeas ℝ ℝ G 2 P} := by
      have := Fact.mk hGle
      exact (isClosed_aestronglyMeasurable hGle).preimage J.continuous
    have hsub : (off hD K : Set (H D)) ⊆ {x : H D | J x ∈ lpMeas ℝ ℝ G 2 P} := by
      rw [off, Submodule.topologicalClosure_coe]
      refine closure_minimal (fun x hx => ?_) hcl
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨ψ, rfl⟩ := hy
        change J (R hD ψ.1) ∈ lpMeas ℝ ℝ G 2 P
        rw [mem_lpMeas_iff_aestronglyMeasurable, hJR]
        refine AEStronglyMeasurable.congr ?_ (hEae ψ.1).symm
        exact ⟨X ψ.1, ((measurable_pi_apply ψ).comp
          (comap_measurable fun ω (ψ : offTests D K) => h ω ψ.1)).stronglyMeasurable, Filter.EventuallyEq.rfl⟩
      | zero => change J 0 ∈ lpMeas ℝ ℝ G 2 P; rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz =>
        change J (y + z) ∈ lpMeas ℝ ℝ G 2 P; rw [map_add]; exact add_mem hy hz
      | smul c y _ hy =>
        change J (c • y) ∈ lpMeas ℝ ℝ G 2 P; rw [map_smul]; exact Submodule.smul_mem _ _ hy
    have h' : J s ∈ lpMeas ℝ ℝ G 2 P := hsub (Submodule.starProjection_apply_mem _ _)
    exact mem_lpMeas_iff_aestronglyMeasurable.1 h'
  set Z : Ω → ℝ := ⇑(J (r - s)) with hZ
  have hZm : AEMeasurable Z P := (Lp.aestronglyMeasurable _).aemeasurable
  refine ⟨hsm.mk _, Z, hsm.stronglyMeasurable_mk, ?_, ?_, hZm, ?_⟩
  · have hsum : E f = J s + J (r - s) := by rw [← map_add, add_sub_cancel, hJR]
    filter_upwards [hEae f, Lp.coeFn_add (J s) (J (r - s)), hsm.ae_eq_mk] with ω h1 h2 h3
    change X f ω = hsm.mk _ ω + Z ω
    rw [← h1, hsum, h2, Pi.add_apply, h3]
  · set W : Unit ⊕ offTests D K → Lp ℝ 2 P := Sum.elim (fun _ => J (r - s)) fun ψ => E ψ.1 with hW
    have hWg : ∀ i, W i ∈ gaussSpace X hX2 := by
      rintro (u | ψ)
      · exact hJg _
      · exact toLp_mem_gaussSpace hX2 ψ.1
    have hG1 := isGaussianProcess_of_mem_gaussSpace hp.gaussian hp.centered hX2 W hWg
    have hG2 : IsGaussianProcess (Sum.elim (fun _ : Unit => Z) fun ψ : offTests D K => X ψ.1) P := by
      refine hG1.congr ?_
      rintro (u | ψ)
      · exact Filter.EventuallyEq.rfl
      · exact hEae ψ.1
    have hindep := hG2.indepFun_of_covariance_eq_zero (fun _ => hZm) (fun ψ => (hX2 ψ.1).aemeasurable)
      fun _ ψ => by
        have h0 : ⟪r - s, R hD ψ.1⟫ = 0 := by
          rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal
            (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self ψ)))
            ((off hD K).sub_starProjection_mem_orthogonal r)
        have hZ0 : ∫ ω, J (r - s) ω ∂P = 0 := (hgauss _).2
        rw [covariance_of_ae (Filter.EventuallyEq.rfl (f := Z)) (hEae ψ.1).symm, hZ, hcov _ _ hZ0,
          ← hJR, hJin, h0]
    have h := hindep.comp (measurable_pi_apply (X := fun _ : Unit => ℝ) ()) measurable_id
    exact h
  · obtain ⟨v, hv⟩ := (hgauss (r - s)).map_eq
    have hvar : (v : ℝ) = condVar hD K f := by
      have h1 : Var[Z; P] = v := by
        have h2 := variance_id_gaussianReal (μ := 0) (v := v)
        rw [← hv, variance_map aemeasurable_id hZm] at h2
        exact h2
      rw [← h1, ← covariance_self hZm, hZ, hcov _ _ (hgauss _).2, real_inner_self_eq_norm_sq, hJn]
      rfl
    rw [hv, ← hvar, Real.toNNReal_coe]

/-- **Markov property off a compact set**, for a Gaussian field with mean `m`. -/
theorem condExp_cis (U : Opens ℂ) (hU : ZBAdmissible U) {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistOn U} (hh : IsZeroBoundaryGFF U h P) (T : Ω → DistOn U)
    (c : TestOn U → ℝ) (hT : ∀ ω φ, T ω φ = h ω φ + c φ) (K : Set ℂ) (hK : IsCompact K) (f : TestOn U) :
    ∃ v : ℝ,
      (P[fun ω => cis (T ω f) |
          MeasurableSpace.comap (fun ω (ψ : offTests U K) => T ω ψ.1) inferInstance])
        =ᵐ[P] (fun ω => cis ((P[fun ω' => T ω' f |
          MeasurableSpace.comap (fun ω (ψ : offTests U K) => T ω ψ.1) inferInstance]) ω) *
            Complex.exp (-(v : ℂ) / 2)) ∧
      (∀ W : Opens ℂ, W ≤ U → (W : Set ℂ) ⊆ K → tsupport (f : ℂ → ℝ) ⊆ W → zeroGFFTestCov W f f ≤ v) ∧
      (∀ V : Opens ℂ, K ⊆ V → V ≤ U → tsupport (f : ℂ → ℝ) ⊆ V → v ≤ zeroGFFTestCov V f f) := by
  refine ⟨condVar hU K f, ?_, fun W h1 h2 h3 => cov_le_condVar hU h1 h2 f h3,
    fun V h1 h2 h3 => condVar_le_cov hU hK h1 h2 f h3⟩
  obtain ⟨Y, Z, hY, hsum, hind, hZm, hZ⟩ := condExp_zero hU hh K f
  have hv0 : 0 ≤ condVar hU K f := sq_nonneg _
  set v := condVar hU K f
  have hcomap : MeasurableSpace.comap (fun ω (ψ : offTests U K) => T ω ψ.1) inferInstance =
      MeasurableSpace.comap (fun ω (ψ : offTests U K) => h ω ψ.1) inferInstance := by
    have key : ∀ (a b : Ω → offTests U K → ℝ) (d : offTests U K → ℝ), (∀ ω ψ, a ω ψ = b ω ψ + d ψ) →
        MeasurableSpace.comap a inferInstance ≤ MeasurableSpace.comap b inferInstance := by
      intro a b d hab
      have e : a = (fun x ψ => x ψ + d ψ) ∘ b := by funext ω ψ; exact hab ω ψ
      have hm : Measurable fun (x : offTests U K → ℝ) ψ => x ψ + d ψ :=
        measurable_pi_iff.2 fun ψ => (measurable_pi_apply ψ).add_const _
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm.comap_le
    refine le_antisymm (key _ _ (fun ψ => c ψ.1) fun ω ψ => hT ω ψ.1)
      (key _ _ (fun ψ => -c ψ.1) fun ω ψ => ?_)
    rw [hT]
    ring
  rw [hcomap]
  set G := MeasurableSpace.comap (fun ω (ψ : offTests U K) => h ω ψ.1) inferInstance with hG
  letI : MeasurableSpace Ω := m0
  have hGle : G ≤ m0 := by
    refine Measurable.comap_le (measurable_pi_iff.2 fun ψ => ?_)
    exact (measurable_distOn_apply _).comp hh.measurable
  have hZm' : Measurable[MeasurableSpace.comap Z inferInstance] Z := comap_measurable Z
  have hZle : MeasurableSpace.comap Z inferInstance ≤ m0 ⊔ MeasurableSpace.comap Z inferInstance :=
    le_sup_right
  set Z' := hZm.mk Z with hZ'
  have hZ'm : Measurable Z' := hZm.measurable_mk
  have hind' : Indep (MeasurableSpace.comap Z' inferInstance) G P := by
    have h1 : IndepFun Z' (fun ω (ψ : offTests U K) => h ω ψ.1) P :=
      (show IndepFun Z (fun ω (ψ : offTests U K) => h ω ψ.1) P from hind).congr hZm.ae_eq_mk
        Filter.EventuallyEq.rfl
    exact h1
  have hce : ∀ F : ℝ → ℂ, Measurable F → P[fun ω => F (Z' ω) | G] =ᵐ[P] fun _ => ∫ x, F x ∂gaussianReal 0 v.toNNReal := by
    intro F hF
    have h1 := condExp_indep_eq (μ := P) hZ'm.comap_le hGle
      (f := fun ω => F (Z' ω)) (hF.comp (comap_measurable Z')).stronglyMeasurable hind'
    refine h1.trans (Eventually.of_forall fun _ => ?_)
    change ∫ ω, F (Z' ω) ∂P = ∫ x, F x ∂gaussianReal 0 v.toNNReal
    rw [← hZ, Measure.map_congr hZm.ae_eq_mk]
    exact (integral_map hZ'm.aemeasurable hF.aestronglyMeasurable).symm
  have hTae : (fun ω => T ω f) =ᵐ[P] fun ω => (Y ω + c f) + Z' ω := by
    filter_upwards [hsum, hZm.ae_eq_mk] with ω h1 h2
    have h1' : h ω f = Y ω + Z ω := h1
    rw [hT, h1', h2, hZ']
    ring
  have hZint : Integrable Z' P := by
    have h1 : Integrable id (P.map Z') := by
      rw [← Measure.map_congr hZm.ae_eq_mk, hZ]
      exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact h1.comp_measurable hZ'm
  have hYint : Integrable (fun ω => Y ω + c f) P := by
    have h1 : Integrable (fun ω => h ω f) P :=
      (hh.process.gaussian.hasGaussianLaw_eval f).integrable
    have h2 : Integrable Y P := (h1.sub hZint).congr (by
      filter_upwards [hsum, hZm.ae_eq_mk] with ω h3 h4
      have h3' : h ω f = Y ω + Z ω := h3
      rw [Pi.sub_apply, h3', hZ', ← h4, add_sub_cancel_right])
    exact h2.add (integrable_const _)
  have hYm : StronglyMeasurable[G] fun ω => Y ω + c f := hY.add stronglyMeasurable_const
  have hmean : P[fun ω => T ω f | G] =ᵐ[P] fun ω => Y ω + c f := by
    have h1 := condExp_add (μ := P) hYint hZint G
    have h2 := hce (fun x => (x : ℂ)) Complex.measurable_ofReal
    have h3 : P[Z' | G] =ᵐ[P] fun _ => (0 : ℝ) := by
      have h4 := condExp_indep_eq (μ := P) hZ'm.comap_le hGle (f := Z')
        (comap_measurable Z').stronglyMeasurable hind'
      refine h4.trans (Eventually.of_forall fun _ => ?_)
      have h5 : ∫ ω, Z' ω ∂P = ∫ x, x ∂gaussianReal 0 v.toNNReal := by
        rw [← hZ, Measure.map_congr hZm.ae_eq_mk]
        exact (integral_map (f := id) hZ'm.aemeasurable aestronglyMeasurable_id).symm
      rw [h5, integral_id_gaussianReal]
    refine (condExp_congr_ae hTae).trans (h1.trans ?_)
    rw [condExp_of_stronglyMeasurable hGle hYm hYint]
    filter_upwards [h3] with ω h4
    rw [Pi.add_apply, h4, add_zero]
  have hcm : Measurable cis := by unfold cis; fun_prop
  have hb : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => by rw [cis, Complex.norm_exp_ofReal_mul_I]
  have hsplit : (fun ω => cis (T ω f)) =ᵐ[P] (fun ω => cis (Y ω + c f)) * fun ω => cis (Z' ω) := by
    filter_upwards [hTae] with ω h1
    rw [h1, Pi.mul_apply, cis, cis, cis, ← Complex.exp_add]
    push_cast
    ring_nf
  have hcisY : StronglyMeasurable[G] fun ω => cis (Y ω + c f) :=
    (hcm.comp hYm.measurable).stronglyMeasurable
  have hcisZ : Integrable (fun ω => cis (Z' ω)) P :=
    Integrable.of_bound (hcm.comp hZ'm).aestronglyMeasurable 1 (Eventually.of_forall fun ω => (hb _).le)
  have hprod : Integrable ((fun ω => cis (Y ω + c f)) * fun ω => cis (Z' ω)) P :=
    hcisZ.bdd_mul (c := 1) (hcisY.mono hGle).aestronglyMeasurable (Eventually.of_forall fun ω => (hb _).le)
  have hchar : ∫ x, cis x ∂gaussianReal 0 v.toNNReal = Complex.exp (-(v : ℂ) / 2) := by
    have h1 := charFun_gaussianReal (μ := 0) (v := v.toNNReal) 1
    rw [charFun_apply_real] at h1
    simp only [Complex.ofReal_one, one_mul, one_pow, mul_one, Complex.ofReal_zero, mul_zero, zero_mul,
      zero_sub] at h1
    unfold cis
    rw [h1, Real.coe_toNNReal v hv0, neg_div]
  refine (condExp_congr_ae hsplit).trans ((condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hcisY.aestronglyMeasurable hprod hcisZ).trans ?_)
  filter_upwards [hce cis hcm, hmean] with ω h1 h2
  rw [ContinuousLinearMap.mul_apply', h1, h2, hchar]

end IGBlueprint.Lib.N79_1Markov
