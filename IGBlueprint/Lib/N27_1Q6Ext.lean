import IGBlueprint.Lib.N24_3FinSeq
import IGBlueprint.Lib.N24_3FinLift

/-!
# Node 27.1, piece Q6: logarithms on a taller strip

`log_extend`: a logarithm on a small convex open set extends to a larger one. `exists_im_zero`: the
logarithm of a periodic function on a strip, real on the real line, has a point with imaginary part
zero at every height (its mean over a period does not depend on the height).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q6

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

theorem log_extend {O O' : Set ℂ} (hO : IsOpen O) (hc : Convex ℝ O) (hc' : Convex ℝ O') (hne : O'.Nonempty)
    (hsub : O' ⊆ O) {φ ℓ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ O) (hφ0 : ∀ z ∈ O, φ z ≠ 0)
    (hℓ : ContinuousOn ℓ O') (he : ∀ z ∈ O', Complex.exp (ℓ z) = φ z) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L O ∧ (∀ z ∈ O, Complex.exp (L z) = φ z) ∧ EqOn L ℓ O' := by
  obtain ⟨g, hg, hge⟩ := log_on_convex hO hc (hne.mono hsub) hφ hφ0
  obtain ⟨x, hx⟩ := hne
  refine ⟨fun z => g z + (ℓ x - g x), hg.add_const _, fun z hz => ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_sub, hge z hz, hge x (hsub hx), he x hx,
      div_self (hφ0 x (hsub hx)), mul_one]
  · refine eqOn_of_exp hc'.isPreconnected ((hg.add_const _).continuousOn.mono hsub) hℓ (fun z hz => ?_) hx
      (add_sub_cancel _ _)
    rw [Complex.exp_add, Complex.exp_sub, hge z (hsub hz), hge x (hsub hx), he x hx, he z hz,
      div_self (hφ0 x (hsub hx)), mul_one]

variable {h Y : ℝ} {A A₂ : ℂ → ℂ}

/-- A holomorphic function on a strip with period on a substrip is periodic. -/
theorem periodic_extend (h0 : 0 < h) (hY : h ≤ Y) (hper : ∀ ζ ∈ T h, A (ζ + 2 * π) = A ζ)
    (hA₂ : DifferentiableOn ℂ A₂ (S Y)) (he : EqOn A₂ A (S h)) {ζ : ℂ} (hζ : ζ ∈ S Y) :
    A₂ (ζ + 2 * π) = A₂ ζ := by
  have hcast : ((2 * π : ℝ) : ℂ) = 2 * π := by push_cast; rfl
  have hmem : ∀ {r : ℝ} {z : ℂ}, z ∈ S r → z + 2 * π ∈ S r := fun {r z} hz => by
    rw [← hcast]; exact add_mem_S hz _
  have h1 : AnalyticOnNhd ℂ (fun z => A₂ (z + 2 * π)) (S Y) :=
    (hA₂.comp (by fun_prop) fun z hz => hmem hz).analyticOnNhd (isOpen_S Y)
  have h2 : AnalyticOnNhd ℂ A₂ (S Y) := hA₂.analyticOnNhd (isOpen_S Y)
  obtain ⟨x, hx⟩ := S_nonempty h0
  have hsub : S h ⊆ S Y := fun z hz => ⟨hz.1, hz.2.trans_le hY⟩
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_S Y).isPreconnected (hsub hx) ?_ hζ
  filter_upwards [(isOpen_S h).mem_nhds hx] with z hz
  rw [he (hmem hz), he hz, hper z (S_sub_T hz)]

theorem exists_im_zero (h0 : 0 < h) (hY : h ≤ Y) (hA : DifferentiableOn ℂ A (T h))
    (hreal : ∀ x : ℝ, (A x).im = 0) (hper : ∀ ζ ∈ T h, A (ζ + 2 * π) = A ζ)
    (hA₂ : DifferentiableOn ℂ A₂ (S Y)) (he : EqOn A₂ A (S h)) {y : ℝ} (hy0 : 0 < y) (hyY : y < Y) :
    ∃ x : ℝ, (A₂ (x + y * Complex.I)).im = 0 := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  let B : ℂ → ℂ := fun ζ => if 0 < ζ.im then A₂ ζ else A ζ
  have hBpos : ∀ ζ : ℂ, 0 < ζ.im → B ζ = A₂ ζ := fun ζ hζ => ite_eq_left hζ
  have hBT : ∀ ζ ∈ T h, B ζ = A ζ := fun ζ hζ => by
    by_cases h1 : 0 < ζ.im
    · rw [hBpos ζ h1]
      refine he ⟨h1, ?_⟩
      have h2 : |ζ.im| < h := hζ
      exact (le_abs_self _).trans_lt h2
    · exact ite_eq_right h1
  have hBd : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ y → DifferentiableAt ℂ B ζ := by
    intro ζ h1 h2
    rcases h1.eq_or_lt with h3 | h3
    · have hζ : ζ ∈ T h := by show |ζ.im| < h; rw [← h3]; simpa using h0
      exact (hA.differentiableAt ((isOpen_T h).mem_nhds hζ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem ((isOpen_T h).mem_nhds hζ) hBT)
    · have hζ : ζ ∈ S Y := ⟨h3, h2.trans_lt hyY⟩
      exact (hA₂.differentiableAt ((isOpen_S Y).mem_nhds hζ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem ((isOpen_S Y).mem_nhds hζ) fun z hz => hBpos z hz.1)
  have hBper : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ y → B (ζ + 2 * π) = B ζ := by
    intro ζ h1 h2
    have him : (ζ + 2 * π).im = ζ.im := by simp
    rcases h1.eq_or_lt with h3 | h3
    · have hζ : ζ ∈ T h := by show |ζ.im| < h; rw [← h3]; simpa using h0
      have hζ' : ζ + 2 * π ∈ T h := by show |(ζ + 2 * π).im| < h; rw [him]; exact hζ
      rw [hBT _ hζ', hBT _ hζ, hper ζ hζ]
    · rw [hBpos _ (by rw [him]; exact h3), hBpos _ h3]
      exact periodic_extend h0 hY hper hA₂ he ⟨h3, h2.trans_lt hyY⟩
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn B 0 (((2 * π : ℝ) : ℂ) + y * Complex.I)
    fun ζ hζ => by
      have h1 := hζ.2
      simp only [mem_preimage] at h1
      rw [Complex.zero_im, show (((2 * π : ℝ) : ℂ) + y * Complex.I).im = y by simp, uIcc_of_le hy0.le] at h1
      exact (hBd ζ h1.1 h1.2).differentiableWithinAt
  have hre : (((2 * π : ℝ) : ℂ) + y * Complex.I).re = 2 * π := by simp
  have him : (((2 * π : ℝ) : ℂ) + y * Complex.I).im = y := by simp
  rw [hre, him, Complex.zero_re, Complex.zero_im] at hrect
  have hside : (∫ v : ℝ in (0 : ℝ)..y, B (((2 * π : ℝ) : ℂ) + v * Complex.I)) =
      ∫ v : ℝ in (0 : ℝ)..y, B (((0 : ℝ) : ℂ) + v * Complex.I) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hy0.le] at hv
    have h1 := hBper (((0 : ℝ) : ℂ) + v * Complex.I) (by simpa using hv.1) (by simpa using hv.2)
    rw [← h1]
    congr 1; push_cast; ring
  rw [hside, add_sub_cancel_right, sub_eq_zero] at hrect
  have hline : ∀ v : ℝ, 0 ≤ v → v ≤ y → Continuous fun x : ℝ => B (x + v * Complex.I) := fun v h1 h2 =>
    continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + v * Complex.I) (g := B)
        (hBd _ (by simpa using h1) (by simpa using h2)).continuousAt (by fun_prop)
  have hcy := hline y hy0.le le_rfl
  have hc0 := hline 0 le_rfl hy0.le
  have him2 := congrArg Complex.im hrect
  have hswap : ∀ {φ : ℝ → ℂ}, Continuous φ → (∫ x in (0 : ℝ)..2 * π, φ x).im = ∫ x in (0 : ℝ)..2 * π, (φ x).im :=
    fun {φ} hφ => (Complex.imCLM.intervalIntegral_comp_comm (hφ.intervalIntegrable _ _)).symm
  rw [hswap (by simpa using hc0), hswap hcy] at him2
  have hzero : (∫ x in (0 : ℝ)..2 * π, (B (x + ((0 : ℝ) : ℂ) * Complex.I)).im) = 0 := by
    rw [show (fun x : ℝ => (B (x + ((0 : ℝ) : ℂ) * Complex.I)).im) = fun _ => 0 by
      funext x
      rw [Complex.ofReal_zero, zero_mul, add_zero, hBT _ (ofReal_mem_T h0 x), hreal]]
    simp
  rw [hzero] at him2
  by_contra! hne
  set ψ : ℝ → ℝ := fun x => (B (x + y * Complex.I)).im with hψ
  have hψc : Continuous ψ := Complex.continuous_im.comp hcy
  have hψne : ∀ x, ψ x ≠ 0 := fun x => by
    show (B _).im ≠ 0
    rw [hBpos _ (by simpa using hy0)]; exact hne x
  rcases lt_or_gt_of_ne (hψne 0) with h1 | h1
  · have hneg : ∀ x, ψ x < 0 := fun x => by
      by_contra! h2
      obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hψc ⟨0, h1.le⟩ ⟨x, h2⟩
      exact hψne u hu
    have h3 := intervalIntegral.intervalIntegral_pos_of_pos (f := fun x => -ψ x)
      (hψc.neg.intervalIntegrable 0 (2 * π)) (fun x => neg_pos.2 (hneg x)) h2π
    rw [intervalIntegral.integral_neg, ← him2] at h3
    simp at h3
  · have hpos : ∀ x, 0 < ψ x := fun x => by
      by_contra! h2
      obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hψc ⟨x, h2⟩ ⟨0, h1.le⟩
      exact hψne u hu
    have h3 := intervalIntegral.intervalIntegral_pos_of_pos (f := ψ)
      (hψc.intervalIntegrable 0 (2 * π)) hpos h2π
    rw [← him2] at h3
    exact h3.false

end IGBlueprint.Lib.N27_1Q6
