import IGBlueprint.Lib.N80_2FinDefs
import QuantumZipper.Proofs.GFF.K3.Polar
import QuantumZipper.Proofs.GFF.K3.MixedM7D2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import QuantumZipper.Proofs.GFF.K3.Conformal
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Node 80.2: `pieceVar`, part 1: vectors in the Dirichlet space

The proofs are those of the other group (`80.2/P26_pieceVar.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-! ### Helpers for the variance piece -/

alias pvChart := chart
alias pvBounded := bounded_diskWin
alias pvSphere := sphere_sub
alias pvAdm := adm_diskWin

/-- In a Hilbert space, vectors of a closed subspace that test like `F` on a dense part converge to the
part of `F` orthogonal to `Q`, whose squared norm is `L - L^2/s`. -/
theorem pv_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (R : ℕ → E) (F Q : E) (L s : ℝ)
    (hR : ∀ n, R n ∈ S.topologicalClosure) (hQ : ∀ x ∈ S, inner ℝ x Q = 0)
    (hP : F - L • Q ∈ S.topologicalClosure) (hF : ‖F‖ ^ 2 = L) (hQn : ‖Q‖ ^ 2 = 1 / s)
    (hc : ∀ η > 0, ∀ᶠ n in atTop, ∀ x ∈ S, |inner ℝ (R n) x - inner ℝ F x| ≤ η * ‖x‖) :
    Tendsto (fun n => ‖R n‖ ^ 2) atTop (𝓝 (L - L ^ 2 / s)) := by
  have hQc : ∀ x ∈ S.topologicalClosure, inner ℝ x Q = 0 := by
    intro x hx
    have hcl : IsClosed {x : E | inner ℝ x Q = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hx' : x ∈ closure (S : Set E) := by rw [← Submodule.topologicalClosure_coe]; exact hx
    exact closure_minimal (fun y hy => hQ y hy) hcl hx'
  have hPQ := hQc _ hP
  have hFQ : inner ℝ F Q = L * (1 / s) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hQn] at hPQ
    linarith
  have hQF : inner ℝ Q F = L * (1 / s) := by rw [real_inner_comm]; exact hFQ
  have hPn : ‖F - L • Q‖ ^ 2 = L - L ^ 2 / s := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hFQ, hQF, hF, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hQn]
    ring
  have hcP : ∀ η > 0, ∀ᶠ n in atTop, ∀ x ∈ S.topologicalClosure,
      |inner ℝ (R n) x - inner ℝ F x| ≤ η * ‖x‖ := by
    intro η hη
    filter_upwards [hc η hη] with n hn x hx
    have hcl : IsClosed {x : E | |inner ℝ (R n) x - inner ℝ F x| ≤ η * ‖x‖} :=
      isClosed_le (((continuous_const.inner continuous_id).sub
        (continuous_const.inner continuous_id)).abs) (continuous_const.mul continuous_norm)
    have hx' : x ∈ closure (S : Set E) := by rw [← Submodule.topologicalClosure_coe]; exact hx
    exact closure_minimal (fun y hy => hn y hy) hcl hx'
  have hconv : Tendsto R atTop (𝓝 (F - L • Q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcP (ε / 2) (half_pos hε)] with n hn
    have hx : R n - (F - L • Q) ∈ S.topologicalClosure := sub_mem (hR n) hP
    have h1 := hn _ hx
    have h2 : inner ℝ F (R n - (F - L • Q)) = inner ℝ (F - L • Q) (R n - (F - L • Q)) := by
      rw [inner_sub_left, real_inner_smul_left, ← real_inner_comm Q, hQc _ hx, mul_zero,
        sub_zero]
    rw [h2, ← inner_sub_left, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
    rw [dist_eq_norm]
    have h3 := norm_nonneg (R n - (F - L • Q))
    nlinarith
  have h := hconv.norm.pow 2
  rwa [hPn] at h

/-- Inside the unit disk, the disk window misses only points of norm less than `a`. -/
theorem pv_geom (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    (∀ z ∈ points (diskWin J), z ∈ D) ∧ (∀ z ∈ D, z ∉ points (diskWin J) → ‖z‖ < a) := by
  obtain ⟨hmem, hinj, -, -⟩ := pvChart J hJ
  refine ⟨fun z hz => ((hmem z).1 hz).1, fun z hzD hz => ?_⟩
  by_contra hza
  have hbij : J.outer.diskChart (pt z) ∈ J.outer.region :=
    hJ.1.2.2.2.1.1.2.2.1.mapsTo ⟨z, hzD, rfl⟩
  refine hz ((hmem z).2 ⟨hzD, hbij, fun h => ?_⟩)
  obtain ⟨x, ⟨w, hw, rfl⟩, hx⟩ := ht h
  have hwa : ‖w‖ < a := by simpa using hw
  have hwD : w ∈ D := by
    show w ∈ Metric.ball (0:ℂ) 1
    simpa using hwa.trans ha.2
  have := OnePoint.coe_injective (hinj ⟨w, hwD, rfl⟩ ⟨z, hzD, rfl⟩ hx)
  rw [this] at hwa
  exact hza hwa

/-- The gradient values of any function are measurable. -/
theorem pv_meas_gradVal (f : ℂ → ℝ) : Measurable (QuantumZipper.K3.gradVal f) := by
  have h1 : Measurable fun p : ℂ × Fin 2 => fderiv ℝ f p.1 1 :=
    (measurable_fderiv_apply_const ℝ f 1).comp measurable_fst
  have hI : Measurable fun p : ℂ × Fin 2 => fderiv ℝ f p.1 Complex.I :=
    (measurable_fderiv_apply_const ℝ f Complex.I).comp measurable_fst
  have : QuantumZipper.K3.gradVal f = fun p => (Real.sqrt (2 * Real.pi))⁻¹ *
      (if p.2 = 0 then fderiv ℝ f p.1 1 else fderiv ℝ f p.1 Complex.I) := by
    funext p; simp only [QuantumZipper.K3.gradVal, QuantumZipper.K3.gradVec]; split_ifs <;> rfl
  rw [this]
  exact measurable_const.mul (Measurable.ite (measurable_snd (measurableSet_singleton 0)) h1 hI)

/-- A Lipschitz function has square integrable gradient values on a bounded set. -/
theorem pv_memLp_lip {U : Set ℂ} (hU : Bornology.IsBounded U) {f : ℂ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    MemLp (QuantumZipper.K3.gradVal f) 2 (QuantumZipper.K3.gradMeasure U) := by
  have hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) U := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
    refine Integrable.of_bound ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable
      ((K:ℝ) ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2
  rw [memLp_two_iff_integrable_sq (pv_meas_gradVal f).aestronglyMeasurable]
  refine Integrable.mono' ((hE.const_mul (2 * Real.pi)⁻¹).comp_fst
    (Measure.count : Measure (Fin 2))) ((pv_meas_gradVal f).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← QuantumZipper.K3.sum_gradVal_sq]
  exact Finset.single_le_sum (f := fun i => QuantumZipper.K3.gradVal f (p.1, i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ p.2)

/-- The pointwise pairing of gradient values. -/
theorem pv_sum_mul (f h : ℂ → ℝ) (z : ℂ) :
    ∑ i : Fin 2, QuantumZipper.K3.gradVal f (z, i) * QuantumZipper.K3.gradVal h (z, i) =
      (2 * Real.pi)⁻¹ * QuantumZipper.K3.gradInner f h z := by
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have e0 : QuantumZipper.K3.gradVec 0 = 1 := rfl
  have e1 : QuantumZipper.K3.gradVec 1 = Complex.I := rfl
  rw [Fin.sum_univ_two]
  simp only [QuantumZipper.K3.gradVal, QuantumZipper.K3.gradInner, e0, e1]
  rw [← hc]; ring

/-- The inner product of two gradient features is the integral of the pointwise pairing. -/
theorem pv_inner_feat {U : Set ℂ} {f h : ℂ → ℝ}
    (hf : MemLp (QuantumZipper.K3.gradVal f) 2 (QuantumZipper.K3.gradMeasure U))
    (hh : MemLp (QuantumZipper.K3.gradVal h) 2 (QuantumZipper.K3.gradMeasure U)) :
    inner ℝ (QuantumZipper.K3.gradFeat U f) (QuantumZipper.K3.gradFeat U h) =
      (2 * Real.pi)⁻¹ * ∫ z in U, QuantumZipper.K3.gradInner f h z := by
  rw [QuantumZipper.K3.gradFeat, QuantumZipper.K3.gradFeat, dif_pos hf, dif_pos hh, L2.inner_def]
  have hae : (fun p => inner ℝ (hf.toLp _ p) (hh.toLp _ p)) =ᵐ[QuantumZipper.K3.gradMeasure U]
      fun p => QuantumZipper.K3.gradVal f p * QuantumZipper.K3.gradVal h p := by
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with p hp hq
    rw [hp, hq]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have hint : Integrable (fun p => QuantumZipper.K3.gradVal f p * QuantumZipper.K3.gradVal h p)
      (QuantumZipper.K3.gradMeasure U) :=
    (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hh.toLp _)).congr hae
  rw [integral_congr_ae hae, integral_prod _ hint]
  simp only [integral_count, pv_sum_mul]
  rw [integral_const_mul]

/-- The truncated logarithm is differentiable off its circle. -/
theorem pv_trunc_diff {a : ℝ} (ha : 0 < a) {c z : ℂ} (hz : ‖z - c‖ ≠ a) :
    DifferentiableAt ℝ (QuantumZipper.K3.truncLog c a) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hloc : QuantumZipper.K3.truncLog c a =ᶠ[𝓝 z] fun _ => Real.log a := by
      have hopen : IsOpen {y : ℂ | ‖y - c‖ < a} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      have hy' : ‖y - c‖ < a := hy
      simp only [QuantumZipper.K3.truncLog, max_eq_left hy'.le]
    exact ((hasFDerivAt_const _ _).congr_of_eventuallyEq hloc).differentiableAt
  · exact (QuantumZipper.K3.hasFDerivAt_truncLog_of_lt c ha hgt).differentiableAt

/-- The truncated logarithm is locally constant inside its circle. -/
theorem pv_trunc_fd0 {a : ℝ} {c z : ℂ} (hz : ‖z - c‖ < a) :
    fderiv ℝ (QuantumZipper.K3.truncLog c a) z = 0 := by
  have hloc : QuantumZipper.K3.truncLog c a =ᶠ[𝓝 z] fun _ => Real.log a := by
    have hopen : IsOpen {y : ℂ | ‖y - c‖ < a} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hz] with y hy
    have hy' : ‖y - c‖ < a := hy
    simp only [QuantumZipper.K3.truncLog, max_eq_left hy'.le]
  exact ((hasFDerivAt_const _ _).congr_of_eventuallyEq hloc).fderiv

/-- Outside its circle the truncated logarithm has an explicit derivative. -/
theorem pv_trunc_apply {a : ℝ} (ha : 0 < a) {c z : ℂ} (hz : a < ‖z - c‖) (v : ℂ) :
    fderiv ℝ (QuantumZipper.K3.truncLog c a) z v =
      (‖z - c‖ ^ 2)⁻¹ * ((z - c).re * v.re + (z - c).im * v.im) := by
  rw [(QuantumZipper.K3.hasFDerivAt_truncLog_of_lt c ha hz).fderiv]
  simp [Complex.inner] <;> ring

/-- Outside its circle the truncated logarithm has squared gradient `1/|z|^2`. -/
theorem pv_trunc_sq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : a < ‖z - 0‖) :
    QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog 0 a) (QuantumZipper.K3.truncLog 0 a) z =
      (‖z‖ ^ 2)⁻¹ := by
  have hd := QuantumZipper.K3.hasFDerivAt_truncLog_of_lt 0 ha hz
  have hpos : 0 < ‖z‖ := by rw [sub_zero] at hz; exact ha.trans hz
  have h1 : fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z 1 = (‖z‖ ^ 2)⁻¹ * z.re := by
    rw [hd.fderiv]; simp [Complex.inner] <;> ring
  have hI : fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z Complex.I = (‖z‖ ^ 2)⁻¹ * z.im := by
    rw [hd.fderiv]; simp [Complex.inner] <;> ring
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hz2 : ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [QuantumZipper.K3.gradInner, h1, hI,
    show (‖z‖ ^ 2)⁻¹ * z.re * ((‖z‖ ^ 2)⁻¹ * z.re) + (‖z‖ ^ 2)⁻¹ * z.im * ((‖z‖ ^ 2)⁻¹ * z.im) =
      ((‖z‖ ^ 2)⁻¹) ^ 2 * (z.re ^ 2 + z.im ^ 2) by ring, hn, sq ((‖z‖ ^ 2)⁻¹), mul_assoc,
    inv_mul_cancel₀ hz2, mul_one]

/-- The integral of `1/|z|^2` over the annulus between radii `a` and `1`. -/
theorem pv_ring_int {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ∫ z : ℂ, (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) ‖z‖ = 2 * Real.pi * Real.log a⁻¹ := by
  rw [integral_fun_norm_addHaar volume (fun t => (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) t),
    Complex.finrank_real_complex]
  have hball : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]; simp
  have h2 : ∫ y in Ioi (0:ℝ), y ^ (2 - 1) • (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) y =
      Real.log a⁻¹ := by
    have e : ∫ y in Ioi (0:ℝ), y ^ (2 - 1) • (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) y =
        ∫ y in Ioo a 1, y⁻¹ := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      congr 1; funext y
      simp only [Set.indicator_apply, mem_Ioo, mem_Ioi, smul_eq_mul]
      by_cases h2 : a < y ∧ y < 1
      · have h1 : 0 < y := ha.1.trans h2.1
        simp only [h1, h2, and_self, ↓reduceIte]
        show y ^ 1 * (y ^ 2)⁻¹ = y⁻¹
        rw [pow_one, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1.ne', one_mul]
      · simp only [h2, ↓reduceIte, mul_zero, ite_self]
    rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.2.le,
      integral_inv_of_pos ha.1 one_pos, one_div]
  rw [hball, h2, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The truncated logarithm has energy `log (1/a)` on the disk window. -/
theorem pv_trunc_norm (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    ‖QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog 0 a)‖ ^ 2 =
      Real.log a⁻¹ := by
  have hU := pvBounded J hJ
  obtain ⟨hgD, hgA⟩ := pv_geom J hJ ha ht
  have hL := pv_memLp_lip (U := (diskWin J : Set ℂ)) hU
    (QuantumZipper.K3.lipschitzWith_truncLog 0 ha.1)
  rw [← real_inner_self_eq_norm_sq, pv_inner_feat hL hL]
  have hmeas : MeasurableSet (diskWin J : Set ℂ) := (diskWin J).isOpen.measurableSet
  rw [← integral_indicator hmeas]
  have hae : (diskWin J : Set ℂ).indicator
      (QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog 0 a) (QuantumZipper.K3.truncLog 0 a))
      =ᵐ[volume] fun z => (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) ‖z‖ := by
    have hs : volume (sphere (0:ℂ) a) = 0 := Measure.addHaar_sphere volume 0 a
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with z hz
    have hz' : ‖z - 0‖ ≠ a := by simpa [mem_sphere, dist_eq_norm] using hz
    rcases lt_or_gt_of_ne hz' with hlt | hgt
    · have h0 : QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog 0 a)
          (QuantumZipper.K3.truncLog 0 a) z = 0 := by
        simp [QuantumZipper.K3.gradInner, pv_trunc_fd0 hlt]
      have hlt' : ‖z‖ < a := by rwa [sub_zero] at hlt
      have hn : ‖z‖ ∉ Ioo a 1 := fun h => lt_asymm hlt' h.1
      rw [indicator_of_notMem hn]
      by_cases hzU : z ∈ (diskWin J : Set ℂ)
      · rw [indicator_of_mem hzU, h0]
      · rw [indicator_of_notMem hzU]
    · have hz0 : a < ‖z‖ := by rwa [sub_zero] at hgt
      by_cases hzU : z ∈ (diskWin J : Set ℂ)
      · have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hgD z hzU)
        rw [indicator_of_mem hzU, indicator_of_mem (show ‖z‖ ∈ Ioo a 1 from ⟨hz0, h1⟩),
          pv_trunc_sq ha.1 hgt]
      · have hn : ‖z‖ ∉ Ioo a 1 := fun h => (hgA z (mem_ball_zero_iff.2 h.2) hzU).not_gt hz0
        rw [indicator_of_notMem hzU, indicator_of_notMem hn]
  rw [integral_congr_ae hae, pv_ring_int ha, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The truncated logarithm represents minus the circle average on smooth compactly supported
functions of a bounded open set. -/
theorem pv_trunc_pair {U : Set ℂ} (hU : Bornology.IsBounded U) {a : ℝ} (ha : 0 < a) {c : ℂ}
    {g : ℂ → ℝ} (hg : g ∈ QuantumZipper.zeroSpace U) :
    inner ℝ (QuantumZipper.K3.gradFeat U g) (QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog c a)) =
      -∫ w, g w ∂QuantumZipper.circleUnif c a := by
  have hV := QuantumZipper.K3.isDNSpace_zeroSpace U
  have hg1 : ContDiff ℝ 1 g := hV.smooth g hg
  rw [pv_inner_feat (QuantumZipper.K3.memLp_gradVal hg1 (hV.energy g hg))
    (pv_memLp_lip hU (QuantumZipper.K3.lipschitzWith_truncLog c ha))]
  have h0 : ∫ z in U, QuantumZipper.K3.gradInner g (QuantumZipper.K3.truncLog c a) z =
      ∫ z, QuantumZipper.K3.gradInner g (QuantumZipper.K3.truncLog c a) z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : fderiv ℝ g z = 0 := by
      by_contra hne
      exact hz (hg.2.2 (support_fderiv_subset (𝕜 := ℝ) (f := g) hne))
    simp [QuantumZipper.K3.gradInner, this]
  have hae : (fun z => QuantumZipper.K3.gradInner g (QuantumZipper.K3.truncLog c a) z) =ᵐ[volume]
      fun z => if a < ‖z - c‖ then fderiv ℝ g z ((z - c) / ((‖z - c‖ ^ 2 : ℝ) : ℂ)) else 0 := by
    have hs : volume (sphere c a) = 0 := Measure.addHaar_sphere volume c a
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with z hz
    have hz' : ‖z - c‖ ≠ a := by simpa [mem_sphere, dist_eq_norm] using hz
    have hd := pv_trunc_diff ha hz'
    rw [← QuantumZipper.K3.truncLog_lineDeriv_combo c ha (fderiv ℝ g z) hz',
      QuantumZipper.K3.gradInner, hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv]
    ring
  rw [h0, integral_congr_ae hae,
    QuantumZipper.K3.integral_fderiv_radial_eq_circle hg1 hg.2.1 c ha.le, neg_mul, mul_neg,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The pointwise pairing of two Lipschitz functions is bounded. -/
theorem pv_gradInner_bound {f h : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hh : LipschitzWith K h) (z : ℂ) :
    ‖QuantumZipper.K3.gradInner f h z‖ ≤ 2 * (K:ℝ) ^ 2 := by
  have hv : ∀ {k : ℂ → ℝ}, LipschitzWith K k → ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ k z v| ≤ K := by
    intro k hk v hv1
    have h1 := (fderiv ℝ k z).le_opNorm v
    rw [hv1, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans (norm_fderiv_le_of_lipschitz ℝ hk)
  have hf1 := hv hf 1 norm_one
  have hfI := hv hf Complex.I Complex.norm_I
  have hh1 := hv hh 1 norm_one
  have hhI := hv hh Complex.I Complex.norm_I
  rw [QuantumZipper.K3.gradInner, Real.norm_eq_abs]
  calc _ ≤ |fderiv ℝ f z 1 * fderiv ℝ h z 1| +
        |fderiv ℝ f z Complex.I * fderiv ℝ h z Complex.I| := abs_add_le _ _
    _ = |fderiv ℝ f z 1| * |fderiv ℝ h z 1| +
        |fderiv ℝ f z Complex.I| * |fderiv ℝ h z Complex.I| := by rw [abs_mul, abs_mul]
    _ ≤ (K:ℝ) * K + (K:ℝ) * K :=
        add_le_add (mul_le_mul hf1 hh1 (abs_nonneg _) (NNReal.coe_nonneg K))
          (mul_le_mul hfI hhI (abs_nonneg _) (NNReal.coe_nonneg K))
    _ = 2 * (K:ℝ) ^ 2 := by ring

/-- The pointwise pairing of gradients is measurable. -/
theorem pv_meas_gradInner (f h : ℂ → ℝ) : Measurable (QuantumZipper.K3.gradInner f h) := by
  have e : QuantumZipper.K3.gradInner f h = fun z => fderiv ℝ f z 1 * fderiv ℝ h z 1 +
      fderiv ℝ f z Complex.I * fderiv ℝ h z Complex.I := by
    funext z; rfl
  rw [e]
  exact ((measurable_fderiv_apply_const ℝ f 1).mul (measurable_fderiv_apply_const ℝ h 1)).add
    ((measurable_fderiv_apply_const ℝ f Complex.I).mul (measurable_fderiv_apply_const ℝ h Complex.I))

/-- Off the circle, the derivative of the truncated logarithm moves continuously with the center. -/
theorem pv_fd_tendsto {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≠ a) (v : ℂ) :
    Tendsto (fun c : ℂ => fderiv ℝ (QuantumZipper.K3.truncLog c a) z v) (𝓝 0)
      (𝓝 (fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z v)) := by
  have hcont : Continuous fun c : ℂ => ‖z - c‖ := by fun_prop
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hev : ∀ᶠ c in 𝓝 (0:ℂ), ‖z - c‖ < a :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
    rw [pv_trunc_fd0 (a := a) (c := 0) (z := z) (by simpa using hlt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with c hc
    rw [pv_trunc_fd0 hc]
  · have hev : ∀ᶠ c in 𝓝 (0:ℂ), a < ‖z - c‖ :=
      continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hgt)
    have hne : ‖z - 0‖ ^ 2 ≠ 0 := by rw [sub_zero]; exact pow_ne_zero 2 (ha.trans hgt).ne'
    have hf : ContinuousAt (fun c : ℂ =>
        (‖z - c‖ ^ 2)⁻¹ * ((z - c).re * v.re + (z - c).im * v.im)) 0 :=
      ((hcont.pow 2).continuousAt.inv₀ hne).mul (by fun_prop)
    rw [pv_trunc_apply ha (c := 0) (z := z) (by simpa using hgt)]
    refine hf.tendsto.congr' ?_
    filter_upwards [hev] with c hc
    rw [pv_trunc_apply ha hc]

/-- The energy pairing of two truncated logarithms on a set. -/
def pvI (U : Set ℂ) (a : ℝ) (c d : ℂ) : ℝ :=
  ∫ z in U, QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog c a)
    (QuantumZipper.K3.truncLog d a) z

/-- The energy pairing of truncated logarithms is continuous in the centers. -/
theorem pv_dct {U : Set ℂ} (hU : Bornology.IsBounded U) {a : ℝ} (ha : 0 < a) {p q : ℂ → ℂ}
    (hp : Tendsto p (𝓝 0) (𝓝 0)) (hq : Tendsto q (𝓝 0) (𝓝 0)) :
    Tendsto (fun c => pvI U a (p c) (q c)) (𝓝 0) (𝓝 (pvI U a 0 0)) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  unfold pvI
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * ((Real.toNNReal a⁻¹ : ℝ≥0) : ℝ) ^ 2)
    (Eventually.of_forall fun c => (pv_meas_gradInner _ _).aestronglyMeasurable)
    (Eventually.of_forall fun c => ae_of_all _ fun z =>
      pv_gradInner_bound (QuantumZipper.K3.lipschitzWith_truncLog _ ha)
        (QuantumZipper.K3.lipschitzWith_truncLog _ ha) z)
    (integrable_const _) ?_
  have hs : volume (sphere (0:ℂ) a) = 0 := Measure.addHaar_sphere volume 0 a
  refine ae_restrict_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with z hz
  have hz' : ‖z‖ ≠ a := by simpa [mem_sphere, dist_eq_norm] using hz
  simp only [QuantumZipper.K3.gradInner]
  exact (((pv_fd_tendsto ha hz' 1).comp hp).mul ((pv_fd_tendsto ha hz' 1).comp hq)).add
    (((pv_fd_tendsto ha hz' Complex.I).comp hp).mul ((pv_fd_tendsto ha hz' Complex.I).comp hq))

/-- The gradient feature of a truncated logarithm moves continuously with the center. -/
theorem pv_feat_cont {U : Set ℂ} (hU : Bornology.IsBounded U) {a : ℝ} (ha : 0 < a) :
    ∀ η > 0, ∃ δ > 0, ∀ x : ℂ, ‖x‖ < δ →
      ‖QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog x a) -
        QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a)‖ ≤ η := by
  have hL : ∀ c : ℂ, MemLp (QuantumZipper.K3.gradVal (QuantumZipper.K3.truncLog c a)) 2
      (QuantumZipper.K3.gradMeasure U) :=
    fun c => pv_memLp_lip hU (QuantumZipper.K3.lipschitzWith_truncLog c ha)
  have he : ∀ c : ℂ, ‖QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog c a) -
      QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a)‖ ^ 2 =
      (2 * Real.pi)⁻¹ * pvI U a c c - 2 * (2 * Real.pi)⁻¹ * pvI U a c 0 +
        (2 * Real.pi)⁻¹ * pvI U a 0 0 := by
    intro c
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      pv_inner_feat (hL c) (hL c), pv_inner_feat (hL c) (hL 0), pv_inner_feat (hL 0) (hL 0)]
    unfold pvI
    ring
  have h : Tendsto (fun c : ℂ => (2 * Real.pi)⁻¹ * pvI U a c c -
      2 * (2 * Real.pi)⁻¹ * pvI U a c 0 + (2 * Real.pi)⁻¹ * pvI U a 0 0) (𝓝 0)
      (𝓝 ((2 * Real.pi)⁻¹ * pvI U a 0 0 - 2 * (2 * Real.pi)⁻¹ * pvI U a 0 0 +
        (2 * Real.pi)⁻¹ * pvI U a 0 0)) :=
    ((tendsto_const_nhds.mul (pv_dct hU ha tendsto_id tendsto_id)).sub
      (tendsto_const_nhds.mul (pv_dct hU ha tendsto_id tendsto_const_nhds))).add tendsto_const_nhds
  rw [show (2 * Real.pi)⁻¹ * pvI U a 0 0 - 2 * (2 * Real.pi)⁻¹ * pvI U a 0 0 +
      (2 * Real.pi)⁻¹ * pvI U a 0 0 = 0 by ring] at h
  have h3 := h.congr fun c => (he c).symm
  intro η hη
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhds_nhds.1 h3 (η ^ 2) (by positivity)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have h4 : ‖QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog x a) -
      QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a)‖ ^ 2 < η ^ 2 := by
    have := hδ' (show dist x 0 < δ by rwa [dist_zero_right])
    simpa [Real.dist_eq] using this
  by_contra hc
  have hc' := not_le.1 hc
  nlinarith [norm_nonneg (QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog x a) -
      QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a))]

alias pvScaleLim := scale_lim
alias pvAnnulusNear := annulus_near
alias pvKernelZero := kernel_zero
alias pvCircleApply := circle_apply

/-- A real bilinear identity for the two coordinate directions turned by a complex number. -/
theorem pv_bilin (L M : ℂ →L[ℝ] ℝ) (c : ℂ) :
    L c * M c + L (Complex.I * c) * M (Complex.I * c) =
      (L 1 * M 1 + L Complex.I * M Complex.I) * ‖c‖ ^ 2 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, c = x • (1:ℂ) + y • Complex.I :=
    ⟨c.re, c.im, by apply Complex.ext <;> simp⟩
  have he : Complex.I * (x • (1:ℂ) + y • Complex.I) = (-y) • (1:ℂ) + x • Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hn : ‖x • (1:ℂ) + y • Complex.I‖ ^ 2 = x * x + y * y := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  rw [he, hn, QuantumZipper.K3.apply_eq_smul L, QuantumZipper.K3.apply_eq_smul M,
    QuantumZipper.K3.apply_eq_smul L, QuantumZipper.K3.apply_eq_smul M]
  ring

/-- The pointwise pairing of gradients transforms under a holomorphic map by the squared derivative. -/
theorem pv_ginner_comp {u v : ℂ → ℝ} {G : ℂ → ℂ} {w : ℂ} (hG : DifferentiableAt ℂ G w)
    (hu : DifferentiableAt ℝ u (G w)) (hv : DifferentiableAt ℝ v (G w)) :
    QuantumZipper.K3.gradInner (u ∘ G) (v ∘ G) w =
      ‖deriv G w‖ ^ 2 * QuantumZipper.K3.gradInner u v (G w) := by
  have hfu : fderiv ℝ (u ∘ G) w = (fderiv ℝ u (G w)).comp (fderiv ℝ G w) :=
    (hu.hasFDerivAt.comp w (hG.restrictScalars ℝ).hasFDerivAt).fderiv
  have hfv : fderiv ℝ (v ∘ G) w = (fderiv ℝ v (G w)).comp (fderiv ℝ G w) :=
    (hv.hasFDerivAt.comp w (hG.restrictScalars ℝ).hasFDerivAt).fderiv
  simp only [QuantumZipper.K3.gradInner, hfu, hfv, ContinuousLinearMap.comp_apply]
  rw [QuantumZipper.K3.fderiv_real_apply_one hG, QuantumZipper.K3.fderiv_real_apply_I hG, pv_bilin]
  ring

/-- The energy pairing is invariant under a conformal map. -/
theorem pv_transport {G : ℂ → ℂ} {R U : Set ℂ} (hG : QuantumZipper.K3.IsConformalOnto G R U)
    {u v : ℂ → ℝ} (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) (hv : ∀ z ∈ U, DifferentiableAt ℝ v z) :
    (IntegrableOn (QuantumZipper.K3.gradInner u v) U ↔
      IntegrableOn (QuantumZipper.K3.gradInner (u ∘ G) (v ∘ G)) R) ∧
    ∫ z in U, QuantumZipper.K3.gradInner u v z =
      ∫ w in R, QuantumZipper.K3.gradInner (u ∘ G) (v ∘ G) w := by
  have hm : MeasurableSet R := hG.isOpen.measurableSet
  have hd : ∀ w ∈ R, DifferentiableAt ℂ G w :=
    fun w hw => hG.diffOn.differentiableAt (hG.isOpen.mem_nhds hw)
  have hf' : ∀ w ∈ R, HasFDerivWithinAt G (fderiv ℝ G w) R w :=
    fun w hw => ((hd w hw).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hGU : ∀ w ∈ R, G w ∈ U := fun w hw => by rw [← hG.image_eq]; exact mem_image_of_mem G hw
  have hpt : EqOn (fun w => |(fderiv ℝ G w).det| • QuantumZipper.K3.gradInner u v (G w))
      (QuantumZipper.K3.gradInner (u ∘ G) (v ∘ G)) R := by
    intro w hw
    show |(fderiv ℝ G w).det| • QuantumZipper.K3.gradInner u v (G w) = _
    rw [QuantumZipper.abs_det_fderiv_eq_normSq (hd w hw), smul_eq_mul,
      pv_ginner_comp (hd w hw) (hu _ (hGU w hw)) (hv _ (hGU w hw))]
  have h1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hf' hG.injOn
    (QuantumZipper.K3.gradInner u v)
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume hm hf' hG.injOn
    (QuantumZipper.K3.gradInner u v)
  rw [hG.image_eq] at h1 h2
  exact ⟨h1.trans ⟨fun h => h.congr_fun hpt hm, fun h => h.congr_fun hpt.symm hm⟩,
    by rw [h2]; exact setIntegral_congr_fun hm hpt⟩

/-- Finite energy gives square integrable gradient values. -/
theorem pv_memLp_of {U : Set ℂ} {f : ℂ → ℝ} (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) U) :
    MemLp (QuantumZipper.K3.gradVal f) 2 (QuantumZipper.K3.gradMeasure U) := by
  rw [memLp_two_iff_integrable_sq (pv_meas_gradVal f).aestronglyMeasurable]
  refine Integrable.mono' ((hE.const_mul (2 * Real.pi)⁻¹).comp_fst
    (Measure.count : Measure (Fin 2))) ((pv_meas_gradVal f).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← QuantumZipper.K3.sum_gradVal_sq]
  exact Finset.single_le_sum (f := fun i => QuantumZipper.K3.gradVal f (p.1, i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ p.2)

/-- Gradient features are linear in functions whose derivatives combine linearly almost everywhere. -/
theorem pv_feat_lin {U : Set ℂ} {f h k : ℂ → ℝ} (c₁ c₂ : ℝ)
    (hf : MemLp (QuantumZipper.K3.gradVal f) 2 (QuantumZipper.K3.gradMeasure U))
    (hh : MemLp (QuantumZipper.K3.gradVal h) 2 (QuantumZipper.K3.gradMeasure U))
    (hk : ∀ᵐ z ∂volume.restrict U, fderiv ℝ k z = c₁ • fderiv ℝ f z + c₂ • fderiv ℝ h z) :
    MemLp (QuantumZipper.K3.gradVal k) 2 (QuantumZipper.K3.gradMeasure U) ∧
      QuantumZipper.K3.gradFeat U k =
        c₁ • QuantumZipper.K3.gradFeat U f + c₂ • QuantumZipper.K3.gradFeat U h := by
  have hae : (c₁ • QuantumZipper.K3.gradVal f + c₂ • QuantumZipper.K3.gradVal h)
      =ᵐ[QuantumZipper.K3.gradMeasure U] QuantumZipper.K3.gradVal k := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hk] with p hp
    simp only [QuantumZipper.K3.gradVal, hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    ring
  have hs := (hf.const_smul c₁).add (hh.const_smul c₂)
  have hm := hs.ae_eq hae
  refine ⟨hm, ?_⟩
  rw [QuantumZipper.K3.gradFeat, QuantumZipper.K3.gradFeat, QuantumZipper.K3.gradFeat,
    dif_pos hm, dif_pos hf, dif_pos hh]
  exact MemLp.toLp_congr hm hs hae.symm

/-- Gradient features tend to zero when the derivatives do, under a dominating energy. -/
theorem pv_feat_tendsto {U : Set ℂ} {d : ℕ → ℂ → ℝ} {B : ℂ → ℝ} (hB : IntegrableOn B U)
    (hb : ∀ n, ∀ᵐ z ∂volume.restrict U, ‖fderiv ℝ (d n) z‖ ^ 2 ≤ B z)
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun n => fderiv ℝ (d n) z) atTop (𝓝 0)) :
    Tendsto (fun n => QuantumZipper.K3.gradFeat U (d n)) atTop (𝓝 0) := by
  have hb' : ∀ n, ∀ᵐ z ∂volume.restrict U, ‖‖fderiv ℝ (d n) z‖ ^ 2‖ ≤ B z := fun n => by
    filter_upwards [hb n] with z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hE : ∀ n, IntegrableOn (fun z => ‖fderiv ℝ (d n) z‖ ^ 2) U := fun n =>
    Integrable.mono' hB ((measurable_fderiv ℝ (d n)).norm.pow_const 2).aestronglyMeasurable (hb' n)
  have hM : ∀ n, MemLp (QuantumZipper.K3.gradVal (d n)) 2 (QuantumZipper.K3.gradMeasure U) :=
    fun n => pv_memLp_of (hE n)
  have hn : ∀ n, ‖QuantumZipper.K3.gradFeat U (d n)‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ z in U, ‖fderiv ℝ (d n) z‖ ^ 2 := by
    intro n
    rw [← real_inner_self_eq_norm_sq, pv_inner_feat (hM n) (hM n)]
    simp only [QuantumZipper.K3.norm_fderiv_sq_eq_gradInner]
  have hI : Tendsto (fun n => ∫ z in U, ‖fderiv ℝ (d n) z‖ ^ 2) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n z => ‖fderiv ℝ (d n) z‖ ^ 2) (f := fun _ => (0:ℝ)) (μ := volume.restrict U) B
      (fun n => (hE n).aestronglyMeasurable) hB hb'
      (by filter_upwards [hlim] with z hz; simpa using hz.norm.pow 2)
    simpa using h
  have hsq : Tendsto (fun n => ‖QuantumZipper.K3.gradFeat U (d n)‖ ^ 2) atTop (𝓝 0) := by
    simp only [hn]
    simpa using hI.const_mul (2 * Real.pi)⁻¹
  have hnorm : Tendsto (fun n => ‖QuantumZipper.K3.gradFeat U (d n)‖) atTop (𝓝 0) := by
    have h := hsq.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
    exact h
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm

/-- A property holding on a set off a circle holds almost everywhere on the set. -/
theorem pv_ae_off {U : Set ℂ} {a : ℝ} {P : ℂ → Prop} (hU : MeasurableSet U)
    (h : ∀ z ∈ U, ‖z‖ ≠ a → P z) : ∀ᵐ z ∂volume.restrict U, P z := by
  have hs : volume (sphere (0:ℂ) a) = 0 := Measure.addHaar_sphere volume 0 a
  filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hs)]
    with z hz hz'
  exact h z hz (fun e => hz' (mem_sphere_zero_iff_norm.2 e))

end IGBlueprint.Root802
