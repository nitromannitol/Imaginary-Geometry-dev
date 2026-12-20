import IGBlueprint.Lib.N26_2Base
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


end IGBlueprint.Lib.N26_2
