import IGBlueprint.Lib.N56_7FinNull

/-!
# Node 52.1: null sets seen by a holomorphic map of a half disc

`null_upper`: let `q` map the upper half-plane into itself, holomorphically, and let `N` be a real null set. A compact set of
real points at which `q` has a limit in `N` is a null set. `null_half`: the same for a map of a half disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open InteractingSLE InteractingSLE.YuanCharacterisation
open QuantumZipper (H)
open scoped ENNReal

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N18_1Fin IGBlueprint.Lib.N56_7Fin

theorem null_upper {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q H) (hm : MapsTo q H H) {N K : Set ℝ} (hN : volume N = 0)
    (hK : IsCompact K) (hKN : ∀ t ∈ K, ∃ x ∈ N, Tendsto q (𝓝[H] (t : ℂ)) (𝓝 (x : ℂ))) : volume K = 0 := by
  have hi : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  refine null_of_hmSet hK.isClosed.measurableSet hi (le_antisymm ?_ (hmSet_nonneg _ _))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := hmSet_small _ (hm hi) hε
  obtain ⟨O, hNO, hO, hOv⟩ := N.exists_isOpen_lt_of_lt δ (by rwa [hN])
  have h2 := h1 O hO.measurableSet hOv.le
  have hoH : IsOpen H := QuantumZipper.isOpen_H
  have hKh : InnerProductSpace.HarmonicOnNhd (hmSet K) H :=
    PrimeEnd.harmonicOnNhd_harmonicMeasureH hK.isClosed.measurableSet
  have hOh : InnerProductSpace.HarmonicOnNhd (hmSet O ∘ q) H :=
    LQGMetric.harmonicOnNhd_comp_holo hoH hoH (hmSet_harmonic hO) hq fun z hz => hm hz
  have h3 := le_zero_of_harmonicOnNhd_of_subset_H hoH subset_rfl (hKh.sub hOh) ⟨1, ?_⟩ ?_ _ hi
  · have h4 : hmSet K Complex.I - hmSet O (q Complex.I) ≤ 0 := h3
    linarith
  · rintro _ ⟨z, hz, rfl⟩
    show hmSet K z - hmSet O (q z) ≤ 1
    linarith [hmSet_le_one K hz, hmSet_nonneg O (q z)]
  · intro z hz hzH η hη
    have h5 : z = (z.re : ℂ) := Complex.ext (by simp) (by
      have h6 : 0 ≤ z.im := closure_minimal (t := {w : ℂ | 0 ≤ w.im}) (fun w (hw : 0 < w.im) => hw.le)
        (isClosed_le continuous_const Complex.continuous_im) hz
      have h7 : ¬ 0 < z.im := hzH
      simpa using le_antisymm (not_lt.1 h7) h6)
    rw [h5]
    by_cases hk : z.re ∈ K
    · obtain ⟨x, hx, he⟩ := hKN _ hk
      have he' : Tendsto q (𝓝[H] (z.re : ℂ)) (𝓝[H] (x : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨he, eventually_nhdsWithin_of_forall fun w hw => hm hw⟩
      filter_upwards [he'.eventually (hmSet_near hO (hNO hx) hη), self_mem_nhdsWithin] with w h6 h7
      show hmSet K w - hmSet O (q w) ≤ η
      linarith [hmSet_le_one K h7]
    · filter_upwards [hmSet_far hK.isClosed hk hη] with w h6
      show hmSet K w - hmSet O (q w) ≤ η
      linarith [hmSet_nonneg O (q w)]

/-- The root of a point, by the principal logarithm. -/
def rt (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

/-- The map of the half-plane onto the upper half of the unit disc. -/
def hd (w : ℂ) : ℂ := (rt w - 1) / (rt w + 1)

theorem rt_diff {w : ℂ} (hw : w ∈ Complex.slitPlane) : DifferentiableAt ℂ rt w :=
  ((Complex.differentiableAt_log hw).div_const 2).cexp

theorem rt_pos {w : ℂ} (hw : w ∈ H) : 0 < (rt w).re ∧ 0 < (rt w).im := by
  have hw' : 0 < w.im := hw
  have h0 : w ≠ 0 := by rintro rfl; simp at hw'
  have h1 : 0 < w.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw'.le) fun h => ?_
    exact hw'.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have h2 : w.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) fun h => hw'.ne' (Complex.arg_eq_pi_iff.1 h).2
  have e1 : (Complex.log w / 2).im = w.arg / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  constructor
  · rw [rt, Complex.exp_re, e1]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [rt, Complex.exp_im, e1]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem hd_mem {w : ℂ} (hw : w ∈ H) : hd w ∈ H ∩ ball (0 : ℂ) 1 := by
  obtain ⟨h1, h2⟩ := rt_pos hw
  have h3 : rt w + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h4 : 0 < Complex.normSq (rt w + 1) := Complex.normSq_pos.2 h3
  constructor
  · show 0 < (hd w).im
    rw [hd, Complex.div_im]
    have : (rt w - 1).im * (rt w + 1).re / Complex.normSq (rt w + 1) - (rt w - 1).re * (rt w + 1).im / Complex.normSq (rt w + 1)
        = 2 * (rt w).im / Complex.normSq (rt w + 1) := by
      simp; ring
    rw [this]; positivity
  · rw [mem_ball_zero_iff, hd, norm_div, div_lt_one (norm_pos_iff.2 h3)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith

theorem hd_diff {w : ℂ} (hw : w ∈ Complex.slitPlane) (h : rt w + 1 ≠ 0) : DifferentiableAt ℂ hd w :=
  ((rt_diff hw).sub_const 1).div ((rt_diff hw).add_const 1) h

theorem rt_real {t : ℝ} (ht : 0 < t) : rt (t : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
  rw [rt, ← Complex.ofReal_log ht.le, show (Real.log t : ℂ) / 2 = ((Real.log t / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
  congr 2; ring

theorem null_half {q : ℂ → ℂ} {x₀ r : ℝ} (hr : 0 < r) (hq : DifferentiableOn ℂ q (H ∩ ball (x₀ : ℂ) r))
    (hm : MapsTo q (H ∩ ball (x₀ : ℂ) r) H) {N K : Set ℝ} (hN : volume N = 0) (hK : IsCompact K)
    (hKr : ∀ t ∈ K, |t - x₀| < r)
    (hKN : ∀ t ∈ K, ∃ x ∈ N, Tendsto q (𝓝[H ∩ ball (x₀ : ℂ) r] (t : ℂ)) (𝓝 (x : ℂ))) : volume K = 0 := by
  let g : ℂ → ℂ := fun w => x₀ + r * hd w
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hgm : MapsTo g H (H ∩ ball (x₀ : ℂ) r) := fun w hw => by
    obtain ⟨h1, h2⟩ := hd_mem hw
    constructor
    · show 0 < (x₀ + r * hd w : ℂ).im
      have h1' : 0 < (hd w).im := h1
      simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
      positivity
    · rw [mem_ball, dist_eq_norm, show g w - (x₀ : ℂ) = r * hd w by simp [g], norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
      rw [mem_ball_zero_iff] at h2
      nlinarith
  have hsl : ∀ w ∈ H, w ∈ Complex.slitPlane := fun w (hw : 0 < w.im) => Or.inr hw.ne'
  have hgd : DifferentiableOn ℂ g H := fun w hw =>
    (((hd_diff (hsl w hw) fun h => by
      have := congrArg Complex.re h; have h1 := (rt_pos hw).1; simp at this; linarith).const_mul (r : ℂ)).const_add
        (x₀ : ℂ)).differentiableWithinAt
  -- the inverse on the real line
  let y : ℝ → ℝ := fun t => (t - x₀) / r
  let φ : ℝ → ℝ := fun t => ((1 + y t) / (1 - y t)) ^ 2
  have hy : ∀ t ∈ K, -1 < y t ∧ y t < 1 := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hKr t ht)
    exact ⟨by rw [lt_div_iff₀ hr]; linarith, by rw [div_lt_iff₀ hr]; linarith⟩
  have hφpos : ∀ t ∈ K, 0 < (1 + y t) / (1 - y t) := fun t ht =>
    div_pos (by linarith [(hy t ht).1]) (by linarith [(hy t ht).2])
  have hφc : ContinuousOn φ K := by
    have hyc : Continuous y := (continuous_id.sub continuous_const).div_const _
    exact (((continuous_const.add hyc).continuousOn).div ((continuous_const.sub hyc).continuousOn)
      fun t ht => by have := (hy t ht).2; exact (by linarith : (0 : ℝ) < 1 - y t).ne').pow 2
  let ψ : ℝ → ℝ := fun w => x₀ + r * ((Real.sqrt w - 1) / (Real.sqrt w + 1))
  have hψ : ∀ t ∈ K, ψ (φ t) = t := fun t ht => by
    have h1 := (hy t ht).2
    have h2 : 1 - y t ≠ 0 := by linarith
    show x₀ + r * ((Real.sqrt (((1 + y t) / (1 - y t)) ^ 2) - 1) / (Real.sqrt (((1 + y t) / (1 - y t)) ^ 2) + 1)) = t
    rw [Real.sqrt_sq (hφpos t ht).le]
    have e : ((1 + y t) / (1 - y t) - 1) / ((1 + y t) / (1 - y t) + 1) = y t := by
      field_simp; ring
    rw [e]
    show x₀ + r * ((t - x₀) / r) = t
    field_simp; ring
  have hg : ∀ t ∈ K, g ((φ t : ℝ) : ℂ) = (t : ℂ) := fun t ht => by
    have h0 : 0 < φ t := pow_pos (hφpos t ht) 2
    show (x₀ : ℂ) + r * ((rt (φ t : ℝ) - 1) / (rt (φ t : ℝ) + 1)) = t
    rw [rt_real h0]
    have := hψ t ht
    exact_mod_cast this
  have hK' : volume (φ '' K) = 0 := by
    refine null_upper (q := q ∘ g) (hq.comp hgd hgm) (hm.comp hgm) hN (hK.image_of_continuousOn hφc) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hx, h1⟩ := hKN t ht
    refine ⟨x, hx, h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hgm hw⟩)⟩
    have h0 : 0 < φ t := pow_pos (hφpos t ht) 2
    have h2 : ContinuousAt g ((φ t : ℝ) : ℂ) := by
      have h3 : DifferentiableAt ℂ hd ((φ t : ℝ) : ℂ) := hd_diff (Or.inl (by simpa using h0)) (by
        rw [rt_real h0]
        have := Real.sqrt_nonneg (φ t)
        exact_mod_cast (by linarith : (0 : ℝ) < Real.sqrt (φ t) + 1).ne')
      exact ((h3.const_mul (r : ℂ)).const_add (x₀ : ℂ)).continuousAt
    have h4 := h2.tendsto
    rw [hg t ht] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have e : ψ '' (φ '' K) = K := by
    ext t
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rw [hψ u hu]; exact hu
    · intro ht; exact ⟨φ t, ⟨t, ht, rfl⟩, hψ t ht⟩
  rw [← e]
  refine MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hK'
  rintro _ ⟨t, ht, rfl⟩
  have h0 : 0 < φ t := pow_pos (hφpos t ht) 2
  have h1 : DifferentiableAt ℝ Real.sqrt (φ t) := (Real.hasDerivAt_sqrt h0.ne').differentiableAt
  have h2 : Real.sqrt (φ t) + 1 ≠ 0 := by have := Real.sqrt_nonneg (φ t); linarith
  exact ((((h1.sub_const 1).div (h1.add_const 1) h2).const_mul r).const_add x₀).differentiableWithinAt

end IGBlueprint.Lib.N52_1Fin
