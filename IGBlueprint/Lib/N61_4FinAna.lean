import IGBlueprint.Lib.N61_4FinDefs
import IGBlueprint.Lib.N52_1FinNull

/-!
# Node 61.4: polar sets are null for holomorphic maps of a half disc

`pot_upper`: the real points at which a nonnegative harmonic function of the upper half-plane tends to infinity contain no compact
set of positive length. `pot_half`: the same for a half disc. **`analyticStep : AnalyticStep`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open InteractingSLE InteractingSLE.YuanCharacterisation
open QuantumZipper (H)

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N18_1Fin IGBlueprint.Lib.N56_7Fin IGBlueprint.Lib.N52_1Fin

variable {v : ℂ → ℝ}

theorem real_of_not {z : ℂ} (hz : z ∈ closure H) (hzH : z ∉ H) : z = (z.re : ℂ) := by
  refine Complex.ext (by simp) ?_
  have h6 : 0 ≤ z.im := closure_minimal (t := {w : ℂ | 0 ≤ w.im}) (fun w (hw : 0 < w.im) => hw.le)
    (isClosed_le continuous_const Complex.continuous_im) hz
  have h7 : ¬ 0 < z.im := hzH
  simpa using le_antisymm (not_lt.1 h7) h6

theorem pot_upper (hv : InnerProductSpace.HarmonicOnNhd v H) (h0 : ∀ w ∈ H, 0 ≤ v w) {K : Set ℝ} (hK : IsCompact K)
    (hKN : ∀ t ∈ K, Tendsto v (𝓝[H] (t : ℂ)) atTop) : volume K = 0 := by
  have hi : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  refine null_of_hmSet hK.isClosed.measurableSet hi (le_antisymm ?_ (hmSet_nonneg _ _))
  have key : ∀ ε > 0, hmSet K Complex.I ≤ ε * v Complex.I := fun ε hε => by
    have hoH : IsOpen H := QuantumZipper.isOpen_H
    have hKh : InnerProductSpace.HarmonicOnNhd (hmSet K) H :=
      PrimeEnd.harmonicOnNhd_harmonicMeasureH hK.isClosed.measurableSet
    have h3 := le_zero_of_harmonicOnNhd_of_subset_H hoH subset_rfl (hKh.sub (hv.const_smul (c := ε))) ⟨1, ?_⟩ ?_ _ hi
    · have h4 : hmSet K Complex.I - ε * v Complex.I ≤ 0 := h3
      linarith
    · rintro _ ⟨z, hz, rfl⟩
      show hmSet K z - ε * v z ≤ 1
      linarith [hmSet_le_one K hz, mul_nonneg hε.le (h0 z hz)]
    · intro z hz hzH η hη
      rw [real_of_not hz hzH]
      by_cases hk : z.re ∈ K
      · filter_upwards [(hKN _ hk).eventually (eventually_ge_atTop (1 / ε)), self_mem_nhdsWithin] with w h6 h7
        show hmSet K w - ε * v w ≤ η
        have h8 : 1 ≤ ε * v w := by
          rw [div_le_iff₀ hε] at h6; linarith
        linarith [hmSet_le_one K h7]
      · filter_upwards [hmSet_far hK.isClosed hk hη, self_mem_nhdsWithin] with w h6 h7
        show hmSet K w - ε * v w ≤ η
        linarith [mul_nonneg hε.le (h0 w h7)]
  have h1 : Tendsto (fun ε : ℝ => ε * v Complex.I) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε * v Complex.I) (𝓝 0) (𝓝 (0 * v Complex.I)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall key)

theorem pot_half {x₀ r : ℝ} (hr : 0 < r) (hv : InnerProductSpace.HarmonicOnNhd v (H ∩ ball (x₀ : ℂ) r))
    (h0 : ∀ w ∈ H ∩ ball (x₀ : ℂ) r, 0 ≤ v w) {K : Set ℝ} (hK : IsCompact K) (hKr : ∀ t ∈ K, |t - x₀| < r)
    (hKN : ∀ t ∈ K, Tendsto v (𝓝[H ∩ ball (x₀ : ℂ) r] (t : ℂ)) atTop) : volume K = 0 := by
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
  have hoB : IsOpen (H ∩ ball (x₀ : ℂ) r) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hK' : volume (φ '' K) = 0 := by
    refine pot_upper (v := v ∘ g) (LQGMetric.harmonicOnNhd_comp_holo hoB QuantumZipper.isOpen_H hv hgd fun z hz => hgm hz)
      (fun w hw => h0 _ (hgm hw)) (hK.image_of_continuousOn hφc) ?_
    rintro _ ⟨t, ht, rfl⟩
    refine (hKN t ht).comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hgm hw⟩)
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

/-- **Step 4.** -/
theorem analyticStep : AnalyticStep := by
  rintro D E ⟨hD, v, hv, hv0, hvE⟩ x₀ r q hr hq hqc hqD
  set B := H ∩ ball (x₀ : ℂ) r with hB
  have hoB : IsOpen B := QuantumZipper.isOpen_H.inter isOpen_ball
  set u : ℂ → ℝ := v ∘ q with hu
  have huh : InnerProductSpace.HarmonicOnNhd u B := LQGMetric.harmonicOnNhd_comp_holo hD hoB hv hq fun z hz => hqD hz
  -- the points at which `u` tends to infinity
  set S : Set ℝ := ⋂ n : ℕ, {x : ℝ | |x - x₀| < r ∧ ∀ᶠ w in 𝓝 (x : ℂ), w ∈ B → (n : ℝ) < u w} with hS
  have hSm : MeasurableSet S := MeasurableSet.iInter fun n => by
    refine IsOpen.measurableSet ?_
    have h1 : IsOpen {x : ℝ | |x - x₀| < r} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter ((isOpen_setOfPred_eventually_nhds (p := fun w : ℂ => w ∈ B → (n : ℝ) < u w)).preimage Complex.continuous_ofReal)
  refine measure_mono_null (t := S) ?_ ?_
  · rintro x ⟨hx, hxE⟩
    refine mem_iInter.2 fun n => ⟨hx, ?_⟩
    have hxB : (x : ℂ) ∈ Hc ∩ ball (x₀ : ℂ) r := ⟨by show (0 : ℝ) ≤ (x : ℂ).im; simp, by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hx⟩
    have h1 : Tendsto q (𝓝[B] (x : ℂ)) (𝓝[D] (q x)) := tendsto_nhdsWithin_iff.2
      ⟨(hqc _ hxB).mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ fun w (hw : 0 < w.im) => hw.le)),
        eventually_nhdsWithin_of_forall fun w hw => hqD hw⟩
    exact eventually_nhdsWithin_iff.1 (((hvE _ hxE).comp h1).eventually (eventually_gt_atTop (n : ℝ)))
  · rw [hSm.measure_eq_iSup_isCompact volume]
    simp only [ENNReal.iSup_eq_zero]
    intro K hKS hK
    refine pot_half hr huh (fun w hw => hv0 _ (hqD hw)) hK (fun t ht => (mem_iInter.1 (hKS ht) 0).1) fun t ht => ?_
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge M
    filter_upwards [eventually_nhdsWithin_iff.2 (mem_iInter.1 (hKS ht) n).2] with w hw
    exact hn.trans hw.le

end IGBlueprint.Lib.N61_4Fin
