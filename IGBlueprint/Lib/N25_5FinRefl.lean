import IGBlueprint.Lib.N26_6O
import LQGMetric.Field.MarkovAsmA

/-! The weak reflection of 26.6 with local integrability in place of the pointwise chart bound, and
from countably many transverse readings only (Lib for node 25.5). The three `_loc` statements
repeat the proofs of `N26_6O` with that weaker hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N25_5Fin

open IGBlueprint IGBlueprint.Lib.N26_2 IGBlueprint.Lib.N26_6
open QuantumZipper.K3 (gradInner laplacian_eq_fderiv_fderiv contDiff_fderiv_apply_K3
  laplacian_eq_zero_of_notMem_tsupport)

/-! ### Green's identity -/

theorem harm_step_loc {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f) (hF : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r))
    {β : ℝ → ℝ} (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hn : ∀ t, 0 ≤ β t) (hi : ∫ t, β t = 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Metric.ball (0 : ℂ) r) {c : ℝ}
    (hc0 : 0 < c) :
    Integrable (Rf β ψ (oddExt f) c) ∧
      ∫ z, Th β c z * (Δ ψ z * oddExt f z) = -∫ z, Rf β ψ (oddExt f) c z := by
  have hT := contDiff_Th hc hs c
  have hP : ContDiff ℝ 2 (fun z => ψ z * Th β c z) := hψ.mul hT
  have hPc : HasCompactSupport (fun z => ψ z * Th β c z) := hψc.mul_right
  have hPs : tsupport (fun z => ψ z * Th β c z) ⊆ halfDisk r := by
    have hcl : IsClosed (tsupport ψ ∩ {z : ℂ | 1 / (2 * c) ≤ z.im}) :=
      (isClosed_tsupport ψ).inter (isClosed_le continuous_const Complex.continuous_im)
    have hsub : Function.support (fun z => ψ z * Th β c z) ⊆
        tsupport ψ ∩ {z : ℂ | 1 / (2 * c) ≤ z.im} := by
      intro z hz
      refine ⟨subset_tsupport _ fun h => hz ?_, ?_⟩
      · show ψ z * Th β c z = 0
        rw [h, zero_mul]
      · by_contra hlt
        apply hz
        have h1 : z.im < 1 / (2 * c) := not_le.1 hlt
        rw [lt_div_iff₀ (by linarith)] at h1
        show ψ z * th β (c * z.im) = 0
        rw [th_zero hs (by nlinarith), mul_zero]
    refine (closure_minimal hsub hcl).trans ?_
    rintro z ⟨h1, h2⟩
    exact mem_halfDisk.2 ⟨lt_of_lt_of_le (div_pos one_pos (by linarith)) h2, hψs h1⟩
  have h0 : ∫ z, f z * Δ (fun z => ψ z * Th β c z) z = 0 :=
    LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic (isOpen_halfDisk r) hf hP hPc hPs
  have e1 : ∀ z, Δ (fun z => ψ z * Th β c z) z * oddExt f z =
      f z * Δ (fun z => ψ z * Th β c z) z := by
    intro z
    by_cases hz : z ∈ tsupport (fun z => ψ z * Th β c z)
    · rw [oddExt_of_pos (mem_halfDisk.1 (hPs hz)).1, mul_comm]
    · rw [laplacian_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]
  have e2 : ∀ z, Rf β ψ (oddExt f) c z = Δ (fun z => ψ z * Th β c z) z * oddExt f z -
      Th β c z * (Δ ψ z * oddExt f z) := by
    intro z
    rw [laplacian_mul' hψ hT z, laplacian_Th hc hs c z]
    simp only [Rf, gradInner, fderiv_Th hc hs, Complex.one_im, Complex.I_im]
    ring
  have hI1 : Integrable (fun z => Δ (fun z => ψ z * Th β c z) z * oddExt f z) :=
    integrable_lap_mul hF hP hPc (hPs.trans (halfDisk_subset_ball r))
  have hI2 : Integrable (fun z => Th β c z * (Δ ψ z * oddExt f z)) :=
    (integrable_lap_mul hF hψ hψc hψs).bdd_mul (c := 1) hT.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        have h0 : 0 ≤ Th β c z := th_nonneg hs hn (c * z.im)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact th_le_one hc hs hn hi _)
  have hRe : Rf β ψ (oddExt f) c = fun z => Δ (fun z => ψ z * Th β c z) z * oddExt f z -
      Th β c z * (Δ ψ z * oddExt f z) := funext e2
  refine ⟨by rw [hRe]; exact hI1.sub hI2, ?_⟩
  rw [hRe, integral_sub hI1 hI2, integral_congr_ae (Eventually.of_forall e1), h0]
  ring

theorem bank_eq_loc {r ρ : ℝ} {f : ℂ → ℝ} (hF : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r))
    {ψ₁ : ℝ → ℝ} (h1 : smoothReal ψ₁) (h1s : ∀ x, ρ ≤ |x| → ψ₁ x = 0) {n : ℕ}
    (hn : ρ + ((2 : ℝ) ^ n)⁻¹ < r) :
    Integrable (Mf bb ψ₁ (oddExt f) (2 ^ n)) ∧
      against f (bankTest (hCap r) ψ₁ n) = ∫ z, Mf bb ψ₁ (oddExt f) (2 ^ n) z := by
  obtain ⟨hβs, hβ0, -, -⟩ := bb_spec
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  have hcl : IsClosed (Metric.closedBall (0 : ℂ) (ρ + ((2 : ℝ) ^ n)⁻¹) ∩
      {z : ℂ | 1 / (2 * 2 ^ n) ≤ z.im}) :=
    Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (ρ + ((2 : ℝ) ^ n)⁻¹) ∩
      {z : ℂ | 1 / (2 * 2 ^ n) ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hgK : tsupport (gb bb ψ₁ (2 ^ n)) ⊆ Metric.closedBall (0 : ℂ) (ρ + ((2 : ℝ) ^ n)⁻¹) ∩
      {z : ℂ | 1 / (2 * 2 ^ n) ≤ z.im} :=
    closure_minimal (fun z hz => by
      obtain ⟨h1, h2⟩ := supp_bank hβ0 h1s hd hz
      exact ⟨mem_closedBall_zero_iff.2 h1, h2⟩) hcl
  have hKr : Metric.closedBall (0 : ℂ) (ρ + ((2 : ℝ) ^ n)⁻¹) ∩
      {z : ℂ | 1 / (2 * 2 ^ n) ≤ z.im} ⊆ halfDisk r := fun z hz =>
    mem_halfDisk.2 ⟨lt_of_lt_of_le (by positivity) hz.2,
      mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz.1) hn)⟩
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gb bb ψ₁ (2 ^ n)) :=
    ((h1.comp Complex.reCLM.contDiff).mul contDiff_const).mul
      (hβs.comp (contDiff_const.mul Complex.imCLM.contDiff))
  have hgc : HasCompactSupport (gb bb ψ₁ (2 ^ n)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hgK
  have hgU : tsupport (gb bb ψ₁ (2 ^ n)) ⊆ (hCap r : Set ℂ) := by
    show _ ⊆ interior (halfDisk r)
    rw [(isOpen_halfDisk r).interior_eq]
    exact hgK.trans hKr
  have hspec : ∀ z, (asTest (hCap r) (gb bb ψ₁ (2 ^ n)) : ℂ → ℝ) z = gb bb ψ₁ (2 ^ n) z :=
    Classical.epsilon_spec (p := fun φ : Test (hCap r) => ∀ z, φ z = gb bb ψ₁ (2 ^ n) z)
      ⟨⟨gb bb ψ₁ (2 ^ n), hgs, hgc, hgU⟩, fun z => rfl⟩
  refine ⟨integrable_mul_test hF hgs.continuous hgc
    ((hgK.trans hKr).trans (halfDisk_subset_ball r)), ?_⟩
  show ∫ z, f z * (asTest (hCap r) (gb bb ψ₁ (2 ^ n)) : ℂ → ℝ) z =
    ∫ z, oddExt f z * gb bb ψ₁ (2 ^ n) z
  congr 1
  funext z
  rw [hspec]
  by_cases hz : gb bb ψ₁ (2 ^ n) z = 0
  · rw [hz, mul_zero, mul_zero]
  · rw [oddExt_of_pos (lt_of_lt_of_le (by positivity) (supp_bank hβ0 h1s hd hz).2)]

theorem odd_case_loc {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f)
    (hF : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r)) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball (0 : ℂ) r) (hodd : ∀ z, ψ (conj z) = -ψ z)
    (hw : Tendsto (fun n => against f (bankTest (hCap r) (dI ψ) n)) atTop (𝓝 0)) :
    ∫ z, Δ ψ z * oddExt f z = 0 := by
  obtain ⟨hβs, hβ0, hβn, hβi⟩ := bb_spec
  have hβc : Continuous bb := hβs.continuous
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hG : Integrable (fun z => Δ ψ z * oddExt f z) := integrable_lap_mul hF hψ2 hψc hψs
  have hGe : ∀ z, Δ ψ (conj z) * oddExt f (conj z) = Δ ψ z * oddExt f z := fun z => by
    have h1 := laplacian_comp_conj' hψ2 z
    have h2 : (fun y => ψ (conj y)) = -ψ := funext fun y => by simp [hodd]
    rw [h2, InnerProductSpace.laplacian_neg, Pi.neg_apply] at h1
    rw [oddExt_conj, ← h1]
    ring
  have hc_top : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  -- the cutoff tends to the indicator of the upper half plane
  have hA : Tendsto (fun n : ℕ => ∫ z, Th bb (2 ^ n) z * (Δ ψ z * oddExt f z)) atTop
      (𝓝 (∫ z, {w : ℂ | 0 < w.im}.indicator (fun z => Δ ψ z * oddExt f z) z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖Δ ψ z * oddExt f z‖)
      (fun n => ((contDiff_Th hβc hβ0 _).continuous.aestronglyMeasurable).mul
        hG.aestronglyMeasurable)
      hG.norm (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have h0 : 0 ≤ Th bb (2 ^ n) z := th_nonneg hβ0 hβn _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact th_le_one hβc hβ0 hβn hβi _
    · by_cases hz : 0 < z.im
      · rw [indicator_of_mem (show z ∈ {w : ℂ | 0 < w.im} from hz)]
        have h := ((tendsto_th hβc hβ0 hβi).comp (hc_top.atTop_mul_const hz)).mul_const
          (Δ ψ z * oddExt f z)
        rw [one_mul] at h
        exact h
      · rw [indicator_of_notMem (show z ∉ {w : ℂ | 0 < w.im} from hz)]
        refine tendsto_const_nhds.congr fun n => ?_
        have h : (2 : ℝ) ^ n * z.im ≤ 1 / 2 := by
          have : (2 : ℝ) ^ n * z.im ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hz)
          linarith
        show 0 = th bb ((2 : ℝ) ^ n * z.im) * _
        rw [th_zero hβ0 h, zero_mul]
  -- Green's identity
  have hR : ∀ n : ℕ, Integrable (Rf bb ψ (oddExt f) (2 ^ n)) ∧
      ∫ z, Th bb (2 ^ n) z * (Δ ψ z * oddExt f z) = -∫ z, Rf bb ψ (oddExt f) (2 ^ n) z :=
    fun n => harm_step_loc hf hF hβc hβ0 hβn hβi hψ2 hψc hψs (by positivity)
  -- constants
  obtain ⟨M, hM0, hM⟩ := odd_taylor hψ2 hψc hodd
  obtain ⟨K, hK0, hK⟩ := exists_bound_mul hβc hβ0
  obtain ⟨ρ, hρr, hρ⟩ := exists_lt_subset_ball (isClosed_tsupport ψ) hψs
  obtain ⟨ρ', hρρ', hρ'r⟩ := exists_between hρr
  have hsmall : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ n)⁻¹ < ρ' - ρ := by
    have h := tendsto_inv_atTop_zero.comp hc_top
    exact h.eventually (gt_mem_nhds (by linarith))
  -- the transverse trace
  have h1 : smoothReal (dI ψ) :=
    ((contDiff_infty_iff_fderiv.1 hψ).2.comp Complex.ofRealCLM.contDiff).clm_apply contDiff_const
  have h1s : ∀ x : ℝ, ρ ≤ |x| → dI ψ x = 0 := fun x hx => by
    have hxt : (x : ℂ) ∉ tsupport ψ := fun h => by
      have := mem_ball_zero_iff.1 (hρ h)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    show fderiv ℝ ψ (x : ℂ) Complex.I = 0
    rw [fderiv_of_notMem_tsupport ℝ hxt, ContinuousLinearMap.zero_apply]
  -- the remainder tends to zero
  have hblim : ∀ z : ℂ, Tendsto (fun n : ℕ => |oddExt f z| *
      (M * |((2 : ℝ) ^ n * z.im) ^ 2 * Gd bb ((2 : ℝ) ^ n * z.im)| +
        2 * (M * |(2 : ℝ) ^ n * z.im * Gp bb ((2 : ℝ) ^ n * z.im)|))) atTop (𝓝 0) := by
    intro z
    rcases lt_or_ge 0 z.im with hy | hy
    · have hT := hc_top.atTop_mul_const hy
      have t1 := ((tendsto_sq_mul_Gd hβc hβ0).comp hT).abs
      have t2 := ((tendsto_mul_Gp hβc hβ0).comp hT).abs
      have h := ((t1.const_mul M).add ((t2.const_mul M).const_mul 2)).const_mul |oddExt f z|
      simp only [abs_zero, mul_zero, add_zero] at h
      exact h
    · refine tendsto_const_nhds.congr fun n => ?_
      have h : (2 : ℝ) ^ n * z.im ≤ 1 / 2 := by
        have : (2 : ℝ) ^ n * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy
        linarith
      rw [Gd_zero hβ0 h, Gp_zero hβ0 h]
      simp
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
      (fun z => Rf bb ψ (oddExt f) (2 ^ n) z - Mf bb (dI ψ) (oddExt f) (2 ^ n) z) := by
    filter_upwards [hsmall] with n hn
    exact ((hR n).1.sub (bank_eq_loc hF h1 h1s (n := n) (by linarith)).1).aestronglyMeasurable
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂(volume : Measure ℂ),
      ‖Rf bb ψ (oddExt f) (2 ^ n) z - Mf bb (dI ψ) (oddExt f) (2 ^ n) z‖ ≤
        (Metric.closedBall (0 : ℂ) ρ').indicator
          (fun z => (M * (K + 4 * Bm bb 1) + 2 * (M * (2 * Bm bb 1))) * |oddExt f z|) z := by
    filter_upwards [hsmall] with n hn
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) ρ'
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      refine (E_bound hβ0 hM (oddExt f) (2 ^ n) z).trans ?_
      have k1 := mul_le_mul_of_nonneg_left
        (abs_sq_mul_Gd_le hβc hβ0 hβn hK0 hK ((2 : ℝ) ^ n * z.im)) hM0
      have k2 := mul_le_mul_of_nonneg_left (abs_mul_Gp_le hβc hβ0 hβn ((2 : ℝ) ^ n * z.im)) hM0
      rw [mul_comm _ (|oddExt f z|)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    · rw [indicator_of_notMem hz]
      have hz' : ρ' < ‖z‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        exact hz
      have hzt : z ∉ tsupport ψ := fun h => by
        have := mem_ball_zero_iff.1 (hρ h)
        linarith
      have hR0 : Rf bb ψ (oddExt f) (2 ^ n) z = 0 := by
        simp only [Rf, image_eq_zero_of_notMem_tsupport hzt, fderiv_of_notMem_tsupport ℝ hzt,
          ContinuousLinearMap.zero_apply]
        ring
      have hM0' : Mf bb (dI ψ) (oddExt f) (2 ^ n) z = 0 := by
        by_contra hne
        have hg : gb bb (dI ψ) (2 ^ n) z ≠ 0 := right_ne_zero_of_mul hne
        have := (supp_bank hβ0 h1s (by positivity) hg).1
        linarith
      simp [hR0, hM0']
  have hbint : Integrable ((Metric.closedBall (0 : ℂ) ρ').indicator
      (fun z => (M * (K + 4 * Bm bb 1) + 2 * (M * (2 * Bm bb 1))) * |oddExt f z|)) :=
    IntegrableOn.integrable_indicator
      ((Integrable.abs (hF.integrableOn_compact_subset (Metric.closedBall_subset_ball hρ'r)
        (isCompact_closedBall _ _))).const_mul _)
      Metric.isClosed_closedBall.measurableSet
  have hlim : ∀ᵐ z ∂(volume : Measure ℂ), Tendsto
      (fun n : ℕ => Rf bb ψ (oddExt f) (2 ^ n) z - Mf bb (dI ψ) (oddExt f) (2 ^ n) z) atTop
        (𝓝 0) := by
    refine Eventually.of_forall fun z => squeeze_zero_norm (fun n => ?_) (hblim z)
    rw [Real.norm_eq_abs]
    exact E_bound hβ0 hM (oddExt f) _ z
  have hE := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hbint hlim
  simp only [integral_zero] at hE
  -- the main term tends to zero by the weak boundary condition
  have hRlim : Tendsto (fun n : ℕ => ∫ z, Rf bb ψ (oddExt f) (2 ^ n) z) atTop (𝓝 0) := by
    have h := hw.add hE
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hsmall] with n hn
    have hb' := bank_eq_loc hF h1 h1s (n := n) (by linarith)
    rw [hb'.2, integral_sub (hR n).1 hb'.1]
    ring
  have hThG : Tendsto (fun n : ℕ => ∫ z, Th bb (2 ^ n) z * (Δ ψ z * oddExt f z)) atTop
      (𝓝 0) := by
    have h := hRlim.neg
    rw [neg_zero] at h
    exact h.congr fun n => ((hR n).2).symm
  have hL := tendsto_nhds_unique hA hThG
  rw [integral_even hG hGe, hL, mul_zero]

/-- The odd part of a test (without the factor one half). -/
def oddPart (φ : ℂ → ℝ) : ℂ → ℝ := φ - fun y => φ (conj y)

theorem oddPart_conj (φ : ℂ → ℝ) (z : ℂ) : oddPart φ (conj z) = -oddPart φ z := by
  simp only [oddPart, Pi.sub_apply, Complex.conj_conj]
  ring

theorem oddPart_mem {r : ℝ} {φ : ℂ → ℝ} (hφ : φ ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r)) :
    oddPart φ ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r) := by
  obtain ⟨hφs, hc, hs⟩ := hφ
  have hφ2 : ContDiff ℝ 2 φ := hφs.of_le (by simp)
  have hφcs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => φ (conj y)) :=
    hφs.comp Complex.conjCLE.contDiff
  have hφc : ContDiff ℝ 2 (fun y => φ (conj y)) := hφ2.comp Complex.conjCLE.contDiff
  have hcc : HasCompactSupport (fun y => φ (conj y)) :=
    hc.comp_homeomorph Complex.conjLIE.toHomeomorph
  have hev : ∀ z, z ∉ Metric.ball (0 : ℂ) r → φ =ᶠ[𝓝 z] 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (hs h')
  have hevc : ∀ z, z ∉ Metric.ball (0 : ℂ) r → (fun y => φ (conj y)) =ᶠ[𝓝 z] 0 := by
    intro z hz
    have h1 : conj z ∉ Metric.ball (0 : ℂ) r := fun h' => hz (by
      have := star_mem_ball h'
      rwa [show star (conj z) = z from Complex.conj_conj z] at this)
    exact (Complex.continuous_conj.tendsto z).eventually (hev _ h1)
  have hsc : tsupport (fun y => φ (conj y)) ⊆ Metric.ball (0 : ℂ) r :=
    tsupport_subset_of_eventually hevc
  have hψs : tsupport (φ - fun y => φ (conj y)) ⊆ Metric.ball (0 : ℂ) r :=
    tsupport_subset_of_eventually fun z hz => by simpa using (hev z hz).sub (hevc z hz)
  have hψc : HasCompactSupport (φ - fun y => φ (conj y)) := by
    refine IsCompact.of_isClosed_subset (IsCompact.union hc hcc) (isClosed_tsupport _)
      (tsupport_subset_of_eventually fun z hz => ?_)
    have h1 : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (Or.inl h')
    have h2 : (fun y => φ (conj y)) =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (Or.inr h')
    simpa using h1.sub h2
  exact ⟨hφs.sub hφcs, hψc, hψs⟩

theorem weak_of_odd_part {r : ℝ} {F : ℂ → ℝ}
    (hF : LocallyIntegrableOn F (Metric.ball (0 : ℂ) r)) (hodd : ∀ z, F (conj z) = -F z)
    {φ : ℂ → ℝ} (hφ : φ ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r))
    (h0 : ∫ z, Δ (oddPart φ) z * F z = 0) :
    ∫ z, Δ φ z * F z = 0 := by
  obtain ⟨hφs, hc, hs⟩ := hφ
  have hφ2 : ContDiff ℝ 2 φ := hφs.of_le (by simp)
  have hφcs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => φ (conj y)) :=
    hφs.comp Complex.conjCLE.contDiff
  have hφc : ContDiff ℝ 2 (fun y => φ (conj y)) := hφ2.comp Complex.conjCLE.contDiff
  have hcc : HasCompactSupport (fun y => φ (conj y)) :=
    hc.comp_homeomorph Complex.conjLIE.toHomeomorph
  have hev : ∀ z, z ∉ Metric.ball (0 : ℂ) r → φ =ᶠ[𝓝 z] 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (hs h')
  have hevc : ∀ z, z ∉ Metric.ball (0 : ℂ) r → (fun y => φ (conj y)) =ᶠ[𝓝 z] 0 := by
    intro z hz
    have h1 : conj z ∉ Metric.ball (0 : ℂ) r := fun h' => hz (by
      have := star_mem_ball h'
      rwa [show star (conj z) = z from Complex.conj_conj z] at this)
    exact (Complex.continuous_conj.tendsto z).eventually (hev _ h1)
  have hsc : tsupport (fun y => φ (conj y)) ⊆ Metric.ball (0 : ℂ) r :=
    tsupport_subset_of_eventually hevc
  have hlap : ∀ z, Δ (φ - fun y => φ (conj y)) z = Δ φ z - Δ (fun y => φ (conj y)) z :=
    fun z => hφ2.contDiffAt.laplacian_sub hφc.contDiffAt
  have h0' : ∫ z, (Δ φ z * F z - Δ (fun y => φ (conj y)) z * F z) = 0 :=
    (integral_congr_ae (Eventually.of_forall fun z => by
      show Δ φ z * F z - Δ (fun y => φ (conj y)) z * F z =
        Δ (φ - fun y => φ (conj y)) z * F z
      rw [hlap, sub_mul])).trans h0
  rw [integral_sub (integrable_lap_mul hF hφ2 hc hs) (integrable_lap_mul hF hφc hcc hsc),
    integral_lap_conj hodd hφ2] at h0'
  linarith

/-- **Odd reflection from countably many transverse readings.** -/
theorem oddAcross_of_countable {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f)
    (hF : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r))
    (hw : ∀ j : ℕ × ℕ, Tendsto (fun n => against f (bankTest (hCap r)
      (dI (oddPart (LQGMetric.distGen ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ j))) n)) atTop (𝓝 0)) :
    oddAcross r f := by
  let V : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hFV : LocallyIntegrableOn (oddExt f) (V : Set ℂ) volume := hF
  have hval : ∀ ψ : LQGMetric.TestOn V, (Distribution.ofFun V (oddExt f) volume ⊤)
      (LQGMetric.MarkovAsm.lapV V ψ) = -(2 * π)⁻¹ * ∫ z, Δ (ψ : ℂ → ℝ) z * oddExt f z := fun ψ => by
    rw [Distribution.ofFun_apply hFV, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show LQGMetric.MarkovAsm.lapV V ψ z • oddExt f z = _
    rw [LQGMetric.MarkovAsm.lapV_apply, smul_eq_mul, mul_assoc]
  have hzero : (LQGMetric.MarkovAsm.lapV V).precompCompactConvergenceCLM ℝ
      (Distribution.ofFun V (oddExt f) volume ⊤) = 0 := by
    refine LQGMetric.injective_distOn_pairings V (funext fun j => ?_)
    show (Distribution.ofFun V (oddExt f) volume ⊤) (LQGMetric.MarkovAsm.lapV V (LQGMetric.distGen V j)) = 0
    have hj : (LQGMetric.distGen V j : ℂ → ℝ) ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r) :=
      ⟨(LQGMetric.distGen V j).contDiff, (LQGMetric.distGen V j).hasCompactSupport,
        (LQGMetric.distGen V j).tsupport_subset⟩
    obtain ⟨h1, h2, h3⟩ := oddPart_mem hj
    rw [hval, weak_of_odd_part hF (oddExt_conj f) hj
      (odd_case_loc hr hf hF h1 h2 h3 (oddPart_conj _) (hw j)), mul_zero]
  refine (removable_of_weak hf hF fun φ hφ => ?_).1
  have h := congrArg (fun T : LQGMetric.DistOn V => T ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩) hzero
  have h' : -(2 * π)⁻¹ * ∫ z, Δ φ z * oddExt f z = 0 := (hval ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩).symm.trans h
  exact (mul_eq_zero.1 h').resolve_left (neg_ne_zero.2 (by positivity))

end IGBlueprint.Lib.N25_5Fin
