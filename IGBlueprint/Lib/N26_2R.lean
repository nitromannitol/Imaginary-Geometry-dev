import IGBlueprint.Lib.N26_2
import InteractingSLE.Spec.Analysis.SchwarzHarmonic
import InteractingSLE.Spec.Supplement.FlowDilateCov
import LQGMetric.Field.HarmLocA
import QuantumZipper.Proofs.GFF.K3.HalfDiscTV

/-!
# Node 26.2, the removable access

The odd reflection `oddExt f` is harmonic on the punctured disk (Schwarz reflection away from
the exceptional point `a`, through `SchwarzHarmonic.harmonicOnNhd_oddExtension`). At `a` it is
weakly harmonic: only the odd part of a test function matters, an odd test function is
`O(|Im z|)`, and cutting it off at scale `ε` around `a` costs `O(1/ε)` in the Laplacian on
`B(a, 2ε)`, where the chart bound gives `∫ |oddExt f| = O(ε² (1 + |log ε|))`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N26_2

open IGBlueprint
open QuantumZipper.K3 (gradInner laplacian_eq_fderiv_fderiv contDiff_fderiv_apply_K3
  continuous_laplacian_K3 hasCompactSupport_laplacian_K3 laplacian_eq_zero_of_notMem_tsupport)
open InteractingSLE.FlowDilate (aff aff_im laplacian_comp_aff norm_fderiv_comp_aff
  setIntegral_comp_aff contDiff_comp_aff)

/-! ### The reflection is harmonic off the exceptional point -/

theorem oddExt_eq_oddExtension (f : ℂ → ℝ) :
    oddExt f = InteractingSLE.Analysis.SchwarzHarmonic.oddExtension f := by
  funext z
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [oddExt_of_neg h, InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_neg h]
    rfl
  · rw [InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_im_eq_zero h]
    simp [oddExt, h]
  · rw [oddExt_of_pos h, InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_pos h]

theorem oddExt_conj (f : ℂ → ℝ) (z : ℂ) : oddExt f (conj z) = -oddExt f z := by
  rw [oddExt_eq_oddExtension]
  exact InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_conj f z

theorem harmonic_oddExt_punct {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f) {a : ℝ}
    (hbd : ∀ x ∈ Ioo (-r) r, x ≠ a → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) :
    InnerProductSpace.HarmonicOnNhd (oddExt f) (Metric.ball (0 : ℂ) r \ {(a : ℂ)}) := by
  rw [oddExt_eq_oddExtension]
  apply InteractingSLE.Analysis.SchwarzHarmonic.harmonicOnNhd_oddExtension
    (Metric.isOpen_ball.sdiff isClosed_singleton)
  · intro z hz
    refine ⟨star_mem_ball hz.1, fun h => hz.2 ?_⟩
    have h' : conj z = (a : ℂ) := h
    show z = (a : ℂ)
    rw [← Complex.conj_conj z, h', Complex.conj_ofReal]
  · exact fun z hz => hf z ⟨hz.2, hz.1.1⟩
  · intro x hx
    have hx1 := hx.1
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hx1
    have hxa : x ≠ a := fun h => hx.2 (by rw [h]; exact mem_singleton _)
    exact (hbd x ⟨(abs_lt.1 hx1).1, (abs_lt.1 hx1).2⟩ hxa).mono_left
      (nhdsWithin_mono _ inter_subset_right)

/-! ### Calculus helpers -/

theorem laplacian_comp_conj' {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    Δ (fun y => f (conj y)) z = Δ f (conj z) := by
  have hL : (fun y => f (conj y)) = f ∘ (Complex.conjCLE : ℂ →L[ℝ] ℂ) := rfl
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hL]
  simp only
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf z le_rfl]
  have hc : ∀ u, (Complex.conjCLE : ℂ →L[ℝ] ℂ) u = conj u := fun u => rfl
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hc]
  have h1 : (fun i : Fin 2 => conj (![(1 : ℂ), 1] i)) = ![1, 1] := by
    funext i; fin_cases i <;> simp
  have h2 : (fun i : Fin 2 => conj (![Complex.I, Complex.I] i)) =
      fun i : Fin 2 => (-1 : ℝ) • ![Complex.I, Complex.I] i := by
    funext i; fin_cases i <;> simp
  rw [h1, h2, ContinuousMultilinearMap.map_smul_univ]
  simp

/-- The product rule for the Laplacian. -/
theorem laplacian_mul' {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (z : ℂ) :
    Δ (fun x => u x * v x) z = u z * Δ v z + v z * Δ u z + 2 * gradInner u v z := by
  have hu1 : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hv1 : Differentiable ℝ v := hv.differentiable two_ne_zero
  have hd : ∀ w : ℂ, (fun y => fderiv ℝ (fun x => u x * v x) y w) =
      fun y => u y * fderiv ℝ v y w + v y * fderiv ℝ u y w := by
    intro w; funext y
    rw [fderiv_fun_mul (hu1 y) (hv1 y)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hgu : ∀ w : ℂ, Differentiable ℝ (fun y => fderiv ℝ u y w) := fun w =>
    (contDiff_fderiv_apply_K3 hu w).differentiable one_ne_zero
  have hgv : ∀ w : ℂ, Differentiable ℝ (fun y => fderiv ℝ v y w) := fun w =>
    (contDiff_fderiv_apply_K3 hv w).differentiable one_ne_zero
  have he : ∀ w : ℂ, fderiv ℝ (fun y => fderiv ℝ (fun x => u x * v x) y w) z w =
      u z * fderiv ℝ (fun y => fderiv ℝ v y w) z w + 2 * (fderiv ℝ u z w * fderiv ℝ v z w) +
        v z * fderiv ℝ (fun y => fderiv ℝ u y w) z w := by
    intro w
    have d1 : DifferentiableAt ℝ (fun y => u y * fderiv ℝ v y w) z := (hu1 z).mul (hgv w z)
    have d2 : DifferentiableAt ℝ (fun y => v y * fderiv ℝ u y w) z := (hv1 z).mul (hgu w z)
    rw [hd w, fderiv_fun_add d1 d2,
      fderiv_fun_mul (hu1 z) (hgv w z), fderiv_fun_mul (hv1 z) (hgu w z)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_fderiv_fderiv (hu.mul hv), laplacian_eq_fderiv_fderiv hu,
    laplacian_eq_fderiv_fderiv hv, he, he]
  simp only [gradInner]
  ring

theorem abs_gradInner_le (u v : ℂ → ℝ) (z : ℂ) :
    |gradInner u v z| ≤ 2 * (‖fderiv ℝ u z‖ * ‖fderiv ℝ v z‖) := by
  have h1 : ∀ (L : ℂ →L[ℝ] ℝ) (w : ℂ), ‖w‖ = 1 → |L w| ≤ ‖L‖ := fun L w hw => by
    have := L.le_opNorm w
    rwa [hw, mul_one, Real.norm_eq_abs] at this
  have a1 := h1 (fderiv ℝ u z) 1 (by simp)
  have a2 := h1 (fderiv ℝ v z) 1 (by simp)
  have a3 := h1 (fderiv ℝ u z) Complex.I (by simp)
  have a4 := h1 (fderiv ℝ v z) Complex.I (by simp)
  simp only [gradInner]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have b1 := mul_le_mul a1 a2 (abs_nonneg _) (norm_nonneg _)
  have b2 := mul_le_mul a3 a4 (abs_nonneg _) (norm_nonneg _)
  linarith

/-- A smooth bump: `1` on the closed unit disk, `0` off the disk of radius `2`. -/
theorem exists_bump : ∃ χ : ℂ → ℝ, ContDiff ℝ 2 χ ∧ (∀ w, ‖w‖ ≤ 1 → χ w = 1) ∧
    (∀ w, 2 ≤ ‖w‖ → χ w = 0) ∧ (∀ w, |χ w| ≤ 1) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w, ‖fderiv ℝ χ w‖ ≤ K ∧ |Δ χ w| ≤ K := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb2 : ContDiff ℝ 2 b := b.contDiff
  obtain ⟨K1, hK1⟩ := (hb2.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨K2, hK2⟩ := (continuous_laplacian_K3 hb2).bounded_above_of_compact_support
    (hasCompactSupport_laplacian_K3 b.hasCompactSupport)
  refine ⟨b, hb2, fun w hw => b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw),
    fun w hw => b.zero_of_le_dist (by show (2 : ℝ) ≤ dist w 0; rw [dist_zero_right]; exact hw),
    fun w => ?_, max K1 K2, ((norm_nonneg _).trans (hK1 0)).trans (le_max_left _ _),
    fun w => ⟨(hK1 w).trans (le_max_left _ _), ?_⟩⟩
  · rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  · have := hK2 w
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)

theorem aff_shift {ε : ℝ} (hε : 0 < ε) (a : ℝ) (z : ℂ) :
    ‖aff ε⁻¹ (-a / ε) z‖ = ‖z - a‖ / ε := by
  have e : aff ε⁻¹ (-a / ε) z = ((ε⁻¹ : ℝ) : ℂ) * (z - a) := by
    simp only [aff, Complex.real_smul]
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_eq_div]

theorem aff_image_closedBall {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    aff ε a '' Metric.closedBall (0 : ℂ) 2 = Metric.closedBall (a : ℂ) (2 * ε) := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  ext y
  simp only [mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have e : aff ε a w - a = (ε : ℂ) * w := by simp [aff, Complex.real_smul]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    nlinarith
  · intro hy
    refine ⟨((ε⁻¹ : ℝ) : ℂ) * (y - a), ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hε.le),
        inv_mul_le_iff₀ hε]
      linarith
    · simp only [aff, Complex.real_smul]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ hε', one_mul, sub_add_cancel]

/-- The logarithmic majorant of the chart bound. -/
def logIm (z : ℂ) : ℝ := 1 + |Real.log z.im|

theorem logIm_nonneg (z : ℂ) : 0 ≤ logIm z := by
  unfold logIm
  positivity

theorem integrableOn_logIm' {u : ℝ} (hu : 0 < u) : IntegrableOn logIm (Metric.ball 0 u) := by
  have h := integrableOn_logIm 1 hu
  simp only [one_mul] at h
  exact h

theorem abs_oddExt_le {r u : ℝ} {f : ℂ → ℝ} (hb : chartBound f r) (hu : u ∈ Ioo 0 r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : ℂ) u, |oddExt f z| ≤ C * logIm z := by
  obtain ⟨C, hC, hbd⟩ := hb u hu
  have key : ∀ w ∈ halfDisk u, |f w| ≤ C * (1 + |Real.log w.im|) := fun w hw =>
    (hbd w hw).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (1 : ℝ)) (max_le (abs_nonneg _) (neg_le_abs _))) hC.le)
  refine ⟨C, hC, fun z hz => ?_⟩
  unfold logIm
  rcases lt_trichotomy z.im 0 with hneg | h0 | hpos
  · rw [oddExt_of_neg hneg, abs_neg]
    have hs : star z ∈ halfDisk u :=
      ⟨by show 0 < (star z).im; rw [im_star]; linarith, star_mem_ball hz⟩
    have h1 := key _ hs
    rwa [im_star, Real.log_neg_eq_log] at h1
  · have h2 : oddExt f z = 0 := by simp [oddExt, h0]
    rw [h2, abs_zero]
    exact mul_nonneg hC.le (by positivity)
  · rw [oddExt_of_pos hpos]
    exact key z ⟨hpos, hz⟩

theorem integrable_lap_mul {r : ℝ} {F : ℂ → ℝ} (hF : LocallyIntegrableOn F (Metric.ball (0 : ℂ) r))
    {θ : ℂ → ℝ} (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ Metric.ball (0 : ℂ) r) : Integrable (fun z => Δ θ z * F z) := by
  have hK : IsCompact (tsupport θ) := hc
  have h1 : IntegrableOn (fun z => Δ θ z * F z) (tsupport θ) :=
    (hF.integrableOn_compact_subset hs hK).continuousOn_mul
      (continuous_laplacian_K3 hθ).continuousOn hK
  refine h1.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [laplacian_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem tsupport_subset_of_eventually {g : ℂ → ℝ} {s : Set ℂ}
    (h : ∀ z, z ∉ s → g =ᶠ[𝓝 z] 0) : tsupport g ⊆ s :=
  fun z hz => by_contra fun hzs => (notMem_tsupport_iff_eventuallyEq.2 (h z hzs)) hz

/-! ### Reduction to odd test functions -/

theorem integral_lap_conj {F : ℂ → ℝ} (hodd : ∀ z, F (conj z) = -F z) {θ : ℂ → ℝ}
    (hθ : ContDiff ℝ 2 θ) :
    ∫ z, Δ (fun y => θ (conj y)) z * F z = -∫ z, Δ θ z * F z := by
  simp_rw [laplacian_comp_conj' hθ]
  rw [← integral_neg]
  have h := (Complex.conjLIE.measurePreserving).integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding (fun w => -(Δ θ w * F w))
  simp only [Complex.conjLIE_apply] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show Δ θ (conj z) * F z = -(Δ θ (conj z) * F (conj z))
  rw [hodd]
  ring

theorem weak_of_odd {r : ℝ} {F : ℂ → ℝ} (hF : LocallyIntegrableOn F (Metric.ball (0 : ℂ) r))
    (hodd : ∀ z, F (conj z) = -F z)
    (h : ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : ℂ) r → (∀ z, ψ (conj z) = -ψ z) → ∫ z, Δ ψ z * F z = 0)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Metric.ball (0 : ℂ) r) : ∫ z, Δ φ z * F z = 0 := by
  have hφc : ContDiff ℝ 2 (fun y => φ (conj y)) := hφ.comp Complex.conjCLE.contDiff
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
  have hψo : ∀ z, (φ - fun y => φ (conj y)) (conj z) = -(φ - fun y => φ (conj y)) z := by
    intro z
    simp only [Pi.sub_apply, Complex.conj_conj]
    ring
  have h0 := h _ (hφ.sub hφc) hψc hψs hψo
  have hlap : ∀ z, Δ (φ - fun y => φ (conj y)) z = Δ φ z - Δ (fun y => φ (conj y)) z :=
    fun z => hφ.contDiffAt.laplacian_sub hφc.contDiffAt
  have h0' : ∫ z, (Δ φ z * F z - Δ (fun y => φ (conj y)) z * F z) = 0 :=
    (integral_congr_ae (Eventually.of_forall fun z => by
      show Δ φ z * F z - Δ (fun y => φ (conj y)) z * F z =
        Δ (φ - fun y => φ (conj y)) z * F z
      rw [hlap, sub_mul])).trans h0
  rw [integral_sub (integrable_lap_mul hF hφ hc hs) (integrable_lap_mul hF hφc hcc hsc),
    integral_lap_conj hodd hφ] at h0'
  linarith

/-! ### The cutoff at the exceptional point -/

theorem weak_odd_core {r u C : ℝ} {F : ℂ → ℝ} {a : ℝ} (hau : ‖(a : ℂ)‖ < u) (hC : 0 ≤ C)
    (hF : LocallyIntegrableOn F (Metric.ball (0 : ℂ) r))
    (hH : InnerProductSpace.HarmonicOnNhd F (Metric.ball (0 : ℂ) r \ {(a : ℂ)}))
    (hFb : ∀ z ∈ Metric.ball (0 : ℂ) u, |F z| ≤ C * logIm z)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Metric.ball (0 : ℂ) r) (hodd : ∀ z, ψ (conj z) = -ψ z) :
    ∫ z, Δ ψ z * F z = 0 := by
  have hu0 : 0 < u := (norm_nonneg _).trans_lt hau
  obtain ⟨χ, hχ, hχ1, hχ0, hχb, K, hK0, hK⟩ := exists_bump
  obtain ⟨C₁, hC₁⟩ := (hψ.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  obtain ⟨C₀, hC₀⟩ := (continuous_laplacian_K3 hψ).bounded_above_of_compact_support
    (hasCompactSupport_laplacian_K3 hc)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  -- an odd test function is `O(|Im z|)`
  have hψim : ∀ z, |ψ z| ≤ C₁ * |z.im| := by
    intro z
    have h0 : ψ (z.re : ℂ) = 0 := by
      have := hodd (z.re : ℂ)
      rw [Complex.conj_ofReal] at this
      linarith
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hψ.differentiable two_ne_zero) x) (fun x _ => hC₁ x) convex_univ
      (mem_univ (z.re : ℂ)) (mem_univ z)
    rw [h0, sub_zero, Real.norm_eq_abs] at hmv
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hC₁0)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp
  set J := ∫ w in Metric.closedBall (0 : ℂ) 2, logIm w with hJdef
  have hJ0 : 0 ≤ J := setIntegral_nonneg Metric.isClosed_closedBall.measurableSet
    fun w _ => logIm_nonneg w
  set M := 6 * C₁ * K + C₀ with hMdef
  have hM0 : 0 ≤ M := by positivity
  set I := ∫ z, Δ ψ z * F z with hIdef
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 2 * ε < u - ‖(a : ℂ)‖ →
      |I| ≤ M * C * J * (ε + |ε * Real.log ε|) := by
    intro ε hε hε1 hεu
    set χε : ℂ → ℝ := fun z => χ (aff ε⁻¹ (-a / ε) z) with hχεdef
    have hχεd : ContDiff ℝ 2 χε := contDiff_comp_aff hχ
    set θ : ℂ → ℝ := fun z => ψ z * χε z with hθdef
    have hθ : ContDiff ℝ 2 θ := hψ.mul hχεd
    have hθc : HasCompactSupport θ := hc.mul_right
    have hθs : tsupport θ ⊆ Metric.ball (0 : ℂ) r := tsupport_mul_subset_left.trans hs
    -- the part of `ψ` away from `a` does not see the singularity
    have hI : I = ∫ z, Δ θ z * F z := by
      have hsupp : Function.support (ψ - θ) ⊆ Function.support ψ := fun z hz h0 =>
        hz (by show ψ z - ψ z * χε z = 0; rw [show ψ z = 0 from h0]; ring)
      have hnot : (a : ℂ) ∉ tsupport (ψ - θ) := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [Metric.ball_mem_nhds (a : ℂ) hε] with z hz
        have hz' : ‖z - a‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hz
        have h1 : χε z = 1 := hχ1 _ (by
          rw [aff_shift hε, div_le_iff₀ hε, one_mul]; exact hz'.le)
        show ψ z - ψ z * χε z = 0
        rw [h1, mul_one, sub_self]
      have hU : tsupport (ψ - θ) ⊆ Metric.ball (0 : ℂ) r \ {(a : ℂ)} := fun z hz =>
        ⟨hs (closure_mono hsupp hz), fun h => hnot (by rw [mem_singleton_iff] at h; rw [← h]; exact hz)⟩
      have h0 := LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic
        (Metric.isOpen_ball.sdiff isClosed_singleton) hH (hψ.sub hθ) (hc.mono hsupp) hU
      have e : ∀ z, F z * Δ (ψ - θ) z = Δ ψ z * F z - Δ θ z * F z := fun z => by
        rw [hψ.contDiffAt.laplacian_sub hθ.contDiffAt]; ring
      have h0' : ∫ z, (Δ ψ z * F z - Δ θ z * F z) = 0 :=
        (integral_congr_ae (Eventually.of_forall fun z => (e z).symm)).trans h0
      rw [integral_sub (integrable_lap_mul hF hψ hc hs) (integrable_lap_mul hF hθ hθc hθs)] at h0'
      linarith
    -- `θ` vanishes off `B(a, 2ε)`
    have hθ0 : ∀ z : ℂ, 2 * ε < ‖z - (a : ℂ)‖ → Δ θ z = 0 := by
      intro z hz
      apply laplacian_eq_zero_of_notMem_tsupport
      rw [notMem_tsupport_iff_eventuallyEq]
      have hopen : IsOpen {w : ℂ | 2 * ε < ‖w - a‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      filter_upwards [hopen.mem_nhds hz] with w hw
      have hw' : 2 * ε < ‖w - a‖ := hw
      have h1 : χε w = 0 := hχ0 _ (by rw [aff_shift hε, le_div_iff₀ hε]; linarith)
      show ψ w * χε w = 0
      rw [h1, mul_zero]
    -- the Laplacian of `θ` is `O(1/ε)` on `B(a, 2ε)`
    have hbound : ∀ z : ℂ, ‖z - (a : ℂ)‖ ≤ 2 * ε → |Δ θ z| ≤ M / ε := by
      intro z hz
      have hΔχε : Δ χε z = (ε⁻¹) ^ 2 * Δ χ (aff ε⁻¹ (-a / ε) z) :=
        congrFun (laplacian_comp_aff (m := -a / ε) (inv_ne_zero hε.ne') χ) z
      rw [laplacian_mul' hψ hχεd z, hΔχε]
      have him : |z.im| ≤ ‖z - a‖ := by
        have := Complex.abs_im_le_norm (z - a)
        simpa using this
      have hψz : |ψ z| ≤ C₁ * (2 * ε) :=
        (hψim z).trans (mul_le_mul_of_nonneg_left (him.trans hz) hC₁0)
      have hΔψ : |Δ ψ z| ≤ C₀ := by
        have := hC₀ z
        rwa [Real.norm_eq_abs] at this
      have hdχ : ‖fderiv ℝ χε z‖ ≤ ε⁻¹ * K := by
        rw [norm_fderiv_comp_aff (inv_pos.2 hε)]
        exact mul_le_mul_of_nonneg_left (hK _).1 (inv_nonneg.2 hε.le)
      have e1 : |ψ z * ((ε⁻¹) ^ 2 * Δ χ (aff ε⁻¹ (-a / ε) z))| ≤ C₁ * (2 * ε) * ((ε⁻¹) ^ 2 * K) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ε⁻¹) ^ 2)]
        exact mul_le_mul hψz (mul_le_mul_of_nonneg_left (hK _).2 (by positivity))
          (by positivity) (mul_nonneg hC₁0 (by positivity))
      have e2 : |χε z * Δ ψ z| ≤ 1 * C₀ := by
        rw [abs_mul]
        exact mul_le_mul (hχb _) hΔψ (abs_nonneg _) zero_le_one
      have e3 : |2 * gradInner ψ χε z| ≤ 2 * (2 * (C₁ * (ε⁻¹ * K))) := by
        rw [abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left ((abs_gradInner_le ψ χε z).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul (hC₁ z) hdχ (norm_nonneg _) hC₁0)
            zero_le_two)) zero_le_two
      have e4 : C₁ * (2 * ε) * ((ε⁻¹) ^ 2 * K) + 2 * (2 * (C₁ * (ε⁻¹ * K))) =
          6 * C₁ * K / ε := by
        field_simp
        ring
      have e5 : C₀ ≤ C₀ / ε := le_div_self hC₀0 hε hε1
      have e6 : M / ε = 6 * C₁ * K / ε + C₀ / ε := by rw [hMdef, add_div]
      calc _ ≤ |ψ z * ((ε⁻¹) ^ 2 * Δ χ (aff ε⁻¹ (-a / ε) z)) + χε z * Δ ψ z| +
            |2 * gradInner ψ χε z| := abs_add_le _ _
        _ ≤ |ψ z * ((ε⁻¹) ^ 2 * Δ χ (aff ε⁻¹ (-a / ε) z))| + |χε z * Δ ψ z| +
            |2 * gradInner ψ χε z| := by gcongr; exact abs_add_le _ _
        _ ≤ M / ε := by linarith
    -- pointwise majorant
    have hsub : Metric.closedBall (a : ℂ) (2 * ε) ⊆ Metric.ball (0 : ℂ) u := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have := norm_sub_norm_le z (a : ℂ)
      linarith
    have hpt : ∀ z, ‖Δ θ z * F z‖ ≤
        (Metric.closedBall (a : ℂ) (2 * ε)).indicator (fun z => M / ε * C * logIm z) z := by
      intro z
      by_cases hz : z ∈ Metric.closedBall (a : ℂ) (2 * ε)
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, mul_assoc]
        have hz' : ‖z - a‖ ≤ 2 * ε := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
        exact mul_le_mul (hbound z hz') (hFb z (hsub hz)) (abs_nonneg _) (div_nonneg hM0 hε.le)
      · rw [indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
        rw [hθ0 z hz, zero_mul, norm_zero]
    have hint : Integrable
        ((Metric.closedBall (a : ℂ) (2 * ε)).indicator (fun z => M / ε * C * logIm z)) :=
      IntegrableOn.integrable_indicator
        (((integrableOn_logIm' hu0).mono_set hsub).const_mul (M / ε * C))
        Metric.isClosed_closedBall.measurableSet
    have h3 : |I| ≤ M / ε * C * ∫ z in Metric.closedBall (a : ℂ) (2 * ε), logIm z := by
      rw [hI]
      have := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
      rwa [integral_indicator Metric.isClosed_closedBall.measurableSet, integral_const_mul,
        Real.norm_eq_abs] at this
    -- scaling `z = a + ε w`
    have hscale : ∫ z in Metric.closedBall (a : ℂ) (2 * ε), logIm z =
        ε ^ 2 * ∫ w in Metric.closedBall (0 : ℂ) 2, logIm (aff ε a w) := by
      rw [setIntegral_comp_aff (m := a) hε logIm (Metric.closedBall 0 2),
        aff_image_closedBall hε a, smul_eq_mul]
      field_simp
    have hcmp : ∫ w in Metric.closedBall (0 : ℂ) 2, logIm (aff ε a w) ≤
        (1 + |Real.log ε|) * J := by
      rw [hJdef, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun w => logIm_nonneg _)
        (((integrableOn_logIm' three_pos).mono_set
          (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3))).const_mul _)
        (Eventually.of_forall fun w => ?_)
      show 1 + |Real.log (aff ε a w).im| ≤ (1 + |Real.log ε|) * (1 + |Real.log w.im|)
      rw [aff_im]
      have hl : |Real.log (ε * w.im)| ≤ |Real.log ε| + |Real.log w.im| := by
        by_cases hw : w.im = 0
        · rw [hw, mul_zero, Real.log_zero, abs_zero]
          positivity
        · rw [Real.log_mul hε.ne' hw]
          exact abs_add_le _ _
      nlinarith [abs_nonneg (Real.log ε), abs_nonneg (Real.log w.im)]
    have hX0 : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) 2, logIm (aff ε a w) :=
      setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun w _ => logIm_nonneg _
    have hMC : 0 ≤ M * C * ε := mul_nonneg (mul_nonneg hM0 hC) hε.le
    calc |I| ≤ M / ε * C * (ε ^ 2 * ∫ w in Metric.closedBall (0 : ℂ) 2, logIm (aff ε a w)) := by
          rw [← hscale]; exact h3
      _ = M * C * ε * ∫ w in Metric.closedBall (0 : ℂ) 2, logIm (aff ε a w) := by
          field_simp
      _ ≤ M * C * ε * ((1 + |Real.log ε|) * J) := mul_le_mul_of_nonneg_left hcmp hMC
      _ = M * C * J * (ε + |ε * Real.log ε|) := by
          rw [abs_mul, abs_of_pos hε]
          ring
  -- let `ε → 0`
  have ht : Tendsto (fun ε : ℝ => M * C * J * (ε + |ε * Real.log ε|)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (𝓝 0) := by
      have := Real.continuous_mul_log.tendsto 0
      simpa using this
    have h2 : Tendsto (fun ε : ℝ => M * C * J * (ε + |ε * Real.log ε|)) (𝓝 0)
        (𝓝 (M * C * J * (0 + |0|))) := (tendsto_id.add h1.abs).const_mul _
    rw [abs_zero, add_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hm : 0 < min 1 ((u - ‖(a : ℂ)‖) / 4) := lt_min one_pos (by linarith)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |I| ≤ M * C * J * (ε + |ε * Real.log ε|) := by
    filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
    refine key ε hε.1 (hε.2.le.trans (min_le_left _ _)) ?_
    have := hε.2.trans_le (min_le_right _ _)
    linarith
  exact abs_nonpos_iff.1 (ge_of_tendsto ht hev)

/-! ### Weak harmonicity of the reflection, and the removable access -/

theorem weak_oddExt {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f) (hb : chartBound f r)
    {a : ℝ} (ha : a ∈ Ioo (-r) r)
    (hbd : ∀ x ∈ Ioo (-r) r, x ≠ a → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∀ φ : ℂ → ℝ, φ ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r) →
      ∫ z, Δ φ z * oddExt f z = 0 := by
  intro φ hφ
  have har : ‖(a : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ⟨ha.1, ha.2⟩
  obtain ⟨u, hau, hur⟩ := exists_between har
  have hu0 : 0 < u := (norm_nonneg _).trans_lt hau
  obtain ⟨C, hC, hFb⟩ := abs_oddExt_le hb ⟨hu0, hur⟩
  have hloc := locallyIntegrableOn_oddExt hf hb
  exact weak_of_odd hloc (oddExt_conj f)
    (fun ψ hψ hc hs hψo => weak_odd_core hau hC.le hloc (harmonic_oddExt_punct hf hbd) hFb
      hψ hc hs hψo)
    (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2

/-- **The second conjunct of node 26.2** (removable isolated exceptional access), with the
statement of `IGBlueprint.n26_2`'s second conjunct. -/
theorem removable_access : ∀ r : ℝ, 0 < r → ∀ f, Harmonic (halfDisk r) f → chartBound f r →
    ∀ a ∈ Ioo (-r) r,
      (∀ x ∈ Ioo (-r) r, x ≠ a → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) →
        Tendsto f (𝓝[H] (a : ℂ)) (𝓝 0) ∧ oddAcross r f := by
  intro r _ f hf hb a ha hbd
  have h := removable_of_weak_chart hf hb (weak_oddExt hf hb ha hbd)
  exact ⟨h.2 a ha, h.1⟩

end IGBlueprint.Lib.N26_2
