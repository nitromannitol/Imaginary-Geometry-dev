import IGBlueprint.Lib.N62_2FinRea
import IGBlueprint.Lib.N59_2FinBVa
import IGBlueprint.Lib.N28_3BoundaryCutoffs

/-!
# Node 62.1: a boundary value for all bounded families of tests

`bv_zero`: a field in the good set of 28.3 has the boundary value zero on every set, for all bounded families of tests.
`bv_of_lim`: if the residual of a field in a chart is good and the corrected mean tends to `v` at all points of `I`, then the boundary
value on `I` is `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N28_3 (transverseRescale transverseRescale_apply verticalScale halfPlaneComp)

/-- The property of a good field. -/
def Good (g : HField) : Prop :=
  ∀ (ψ : ℕ → ℂ → ℝ) (hs : ∀ n, ContDiff ℝ ∞ (ψ n)) (K : Set ℂ) (hK : IsCompact K) (hKH : K ⊆ points hWin)
    (hS : ∀ n, tsupport (ψ n) ⊆ K) (B : ℝ≥0∞), B ≠ ⊤ → (∀ n, InteractingSLE.Sobolev.sobolevSq 2 (ψ n) ≤ B) →
    let φ := fun n => (⟨ψ n, hs n, hK.of_isClosed_subset isClosed_closure (hS n), (hS n).trans hKH⟩ : HTest)
    Tendsto (fun n => transverseRescale ((2 : ℝ) ^ n) (by positivity) g (φ n)) atTop (𝓝 0)

theorem sob_two_le (φ : ℂ → ℝ) : InteractingSLE.Sobolev.sobolevSq 2 φ ≤ InteractingSLE.Sobolev.sobolevSq 3 φ := by
  unfold InteractingSLE.Sobolev.sobolevSq
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold InteractingSLE.Sobolev.sobWeight
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg ξ]) (by norm_num)

theorem thin_sub {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) {Φ : PlaneTest} (h : tsupport Φ ⊆ K) (n : ℕ) :
    tsupport (thinTest Φ n) ⊆ points hWin := by
  refine (thin_tsupport hK h).trans ?_
  rintro _ ⟨w, hw, rfl⟩
  show 0 < (sq (tn n) w).im
  rw [sq_im]; exact mul_pos (tn_pos n) (hKH hw)

/-- **A good field is zero at the bank.** -/
theorem bv_zero {g : HField} (hg : Good g) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) {Φ : ℕ → PlaneTest} (hΦ : ∀ n, tsupport (Φ n) ⊆ K)
    (hc : ∃ c, ∀ n, sobolevSq 3 (Φ n) ≤ c) : Tendsto (fun n => g (asTest hWin (thinTest (Φ n) n))) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hc
  have h1 := hg (fun n => Φ n) (fun n => (Φ n).contDiff) K hK hKH hΦ (ENNReal.ofReal c) ENNReal.ofReal_ne_top fun n =>
    (sob_two_le _).trans (sob_le_ofReal (Φ n).contDiff (Φ n).hasCompactSupport (hc n))
  refine h1.congr fun n => ?_
  dsimp only
  rw [transverseRescale_apply, ← smul_eq_mul, ← map_smul]
  congr 1
  refine DFunLike.ext _ _ fun w => ?_
  rw [asTest_thin (thin_sub hK hKH (hΦ n) n)]
  show (2 : ℝ) ^ n * Φ n ((w.re : ℂ) + (((2 : ℝ) ^ n : ℝ) : ℂ) * (w.im : ℂ) * Complex.I) =
    (2 : ℝ) ^ n * Φ n ((w.re : ℂ) + (((2 : ℝ) ^ n * w.im : ℝ) : ℂ) * Complex.I)
  rw [Complex.ofReal_mul]

/-- **The averages of a function with limits at the bank.** -/
theorem mean_lim {u : ℂ → ℝ} {v : ℝ} {I : Set ℝ} (hu : ∀ t ∈ I, Tendsto u (𝓝[H] (t : ℂ)) (𝓝 v)) {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ H) (hKI : Complex.re '' K ⊆ I) {Φ : ℕ → PlaneTest} (hΦ : ∀ n, tsupport (Φ n) ⊆ K) (hc : ∃ c, ∀ n, sobolevSq 3 (Φ n) ≤ c) :
    Tendsto (fun n => ∫ w, (u w - v) * thinTest (Φ n) n w) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨B, hB0, hBb⟩ := integral_abs_bound hK c
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, 0 < t → |u (sq t z) - v| < η / (B + 1) := by
    refine hK.eventually_forall_of_forall_eventually (P := fun t z => 0 < t → |u (sq t z) - v| < η / (B + 1)) fun z hz => ?_
    have hs : Tendsto (fun x : ℝ × ℂ => sq x.1 x.2) (𝓝 (0, z)) (𝓝 (z.re : ℂ)) := by
      have := continuous_sq_pair.tendsto (0, z)
      rwa [show sq (0, z).1 (0, z).2 = (z.re : ℂ) from sq_zero z] at this
    obtain ⟨O, h2, h3, h4⟩ := mem_nhdsWithin.1 ((hu _ (hKI ⟨z, hz, rfl⟩)) (ball_mem_nhds v (show 0 < η / (B + 1) by positivity)))
    have h5 : ∀ᶠ x : ℝ × ℂ in 𝓝 (0, z), x.2 ∈ H :=
      (continuous_snd.tendsto (0, z)).eventually (isOpen_uh.mem_nhds (hKH hz))
    filter_upwards [hs.eventually (h2.mem_nhds h3), h5] with x hx hx2 hx0
    have h6 := h4 ⟨hx, show 0 < (sq x.1 x.2).im by rw [sq_im]; exact mul_pos hx0 hx2⟩
    rwa [mem_preimage, mem_ball, Real.dist_eq] at h6
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_tn.eventually h1)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right, integral_thin_mul (Φ n) n fun w => u w - v]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  have hi1 : Integrable fun z => |Φ n z| := (Φ n).continuous.abs.integrable_of_hasCompactSupport
    ((Φ n).hasCompactSupport.comp_left abs_zero)
  calc ∫ z, ‖(u (sq (tn n) z) - v) * Φ n z‖ ≤ ∫ z, η / (B + 1) * |Φ n z| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
          (hi1.const_mul _) (Eventually.of_forall fun z => ?_)
        simp only [norm_mul, Real.norm_eq_abs]
        by_cases hz : z ∈ K
        · exact mul_le_mul_of_nonneg_right (hN n hn z hz (tn_pos n)).le (abs_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport fun hh => hz (hΦ n hh)]
          simp
    _ = η / (B + 1) * ∫ z, |Φ n z| := integral_const_mul _ _
    _ ≤ η / (B + 1) * B := by gcongr; exact hBb _ (Φ n).contDiff (Φ n).hasCompactSupport (hΦ n) (hc n)
    _ < η := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- **A boundary value from the limits of the mean.** -/
theorem bv_of_lim {F : ℂ → ℂ} {g : ℂ → ℝ} {A : Window} (hAU : A ≤ hWin) (hd : DifferentiableOn ℂ F H)
    (hi : InjOn F H) (hm : MapsTo F H (points A)) (hg : ContinuousOn g H) {h M : HField}
    (hM : HarmonicDist M (points A)) {v : ℝ} {I : Set ℝ}
    (hlim : ∀ t ∈ I, Tendsto (fun w => hvalue M (F w) + g w) (𝓝[H] (t : ℂ)) (𝓝 v))
    (hres : Good (pullAdd hWin F (fun _ => 0) (h - M))) : boundaryValue (pullAdd hWin F g h) I v := by
  intro K hK hKH hKI Φ hΦ hc
  refine ⟨Eventually.of_forall fun n => thin_sub hK hKH (hΦ n) n, ?_⟩
  have h1 := (bv_zero hres hK hKH hΦ hc).add (mean_lim hlim hK hKH hKI hΦ hc)
  rw [add_zero] at h1
  refine h1.congr fun n => ?_
  have hts := thin_sub hK hKH (hΦ n) n
  have hφV : tsupport (asTest hWin (thinTest (Φ n) n) : ℂ → ℝ) ⊆ H := (asTest hWin (thinTest (Φ n) n)).tsupport_subset
  have hc0 : ContinuousOn (fun w => hvalue M (F w)) H :=
    (HD.cont (N30_2Fin.HD.value A.isOpen hAU hM).1).comp hd.continuousOn hm
  have hcv : ContinuousOn (fun w => hvalue M (F w) + g w) H := hc0.add hg
  rw [push_split hAU hd hi hm hg hM (asTest hWin (thinTest (Φ n) n))]
  have i1 := N27_1Fin.integrable_harm hcv (asTest hWin (thinTest (Φ n) n)) hφV
  have i2 := N27_1Fin.integrable_harm (A := H) (g := fun _ => v) continuousOn_const (asTest hWin (thinTest (Φ n) n)) hφV
  have e1 : (∫ w, v * asTest hWin (thinTest (Φ n) n) w) = v * ∫ w, Φ n w := by
    rw [integral_const_mul]
    congr 1
    have h2 := integral_thin_mul (Φ n) n fun _ => 1
    simp only [one_mul] at h2
    rw [← h2]
    exact integral_congr_ae (Eventually.of_forall (asTest_thin hts))
  have e2 : (∫ w, (hvalue M (F w) + g w - v) * thinTest (Φ n) n w) =
      (∫ w, (hvalue M (F w) + g w) * asTest hWin (thinTest (Φ n) n) w) - v * ∫ w, Φ n w := by
    rw [← e1, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [asTest_thin hts]
    ring
  rw [e2]; ring

end IGBlueprint.Lib.N62_1Fin
