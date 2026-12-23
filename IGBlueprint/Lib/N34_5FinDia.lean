import IGBlueprint.Lib.N34_5FinDiaB
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-!
# Node 34.5, step `DiamStep`

`diam_small`: a connected set in the closed disk whose image is close to `p` meets few radii (`rad_meas`) and few circles (`circ_meas`).
So its angles and its moduli lie in short intervals.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N74_1Area
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos norm_sub_le_growth_global)

theorem unit_lip : LipschitzWith 1 (pz 0 1) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun θ => (hasDerivAt_pz 0 1 θ).differentiableAt) fun θ => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, (hasDerivAt_pz 0 1 θ).deriv, norm_deriv_pz]
  simp

theorem unit_arg {z : ℂ} (hz : z ≠ 0) : z / ‖z‖ = pz 0 1 z.arg := by
  have h : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [div_eq_iff h]
  conv_lhs => rw [← pz_polar z]
  unfold pz
  push_cast; ring

/-- A connected set whose moduli and angles are in sets of small measure is small. -/
theorem small_set {E : Set ℂ} {B C : Set ℝ} {x y : ℝ} (hE : IsPreconnected E) (h0 : ∀ z ∈ E, z ≠ 0) (h1 : ∀ z ∈ E, ‖z‖ ≤ 1)
    (hB : ∀ z ∈ E, z.arg ∈ B) (hC : ∀ z ∈ E, ‖z‖ < 1 → ‖z‖ ∈ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (vB : volume B ≤ ENNReal.ofReal x)
    (vC : volume C ≤ ENNReal.ofReal y) {z z' : ℂ} (hz : z ∈ E) (hz' : z' ∈ E) : ‖z - z'‖ ≤ x + y := by
  have key : ∀ u ∈ E, ∀ v ∈ E, ‖v‖ - ‖u‖ ≤ y := fun u hu v hv => by
    have h2 : Ioo ‖u‖ ‖v‖ ⊆ C := fun r hr => by
      obtain ⟨e, he, rfl⟩ := hE.intermediate_value hu hv continuous_norm.continuousOn ⟨hr.1.le, hr.2.le⟩
      exact hC e he (hr.2.trans_le (h1 v hv))
    have h3 := (measure_mono h2).trans vC
    rwa [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff hy] at h3
  have h2 : |‖z‖ - ‖z'‖| ≤ y := abs_le.2 ⟨by linarith [key z hz z' hz'], key z' hz' z hz⟩
  have h3 : ‖z' / ‖z'‖ - z / ‖z‖‖ ≤ x := by
    have hc : ContinuousOn (fun e : ℂ => ‖e / ‖e‖ - z / ‖z‖‖) E := by
      refine ((continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn fun e he => ?_).sub continuousOn_const).norm
      exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 e he))
    have h4 : Icc 0 ‖z' / ‖z'‖ - z / ‖z‖‖ ⊆ (fun θ => ‖pz 0 1 θ - pz 0 1 z.arg‖) '' B := fun r hr => by
      obtain ⟨e, he, h5⟩ := hE.intermediate_value hz hz' hc ⟨by simpa using hr.1, hr.2⟩
      refine ⟨e.arg, hB e he, ?_⟩
      rw [← h5]
      show _ = ‖e / ‖e‖ - z / ‖z‖‖
      rw [unit_arg (h0 e he), unit_arg (h0 z hz)]
    have hl : LipschitzWith 1 fun θ => ‖pz 0 1 θ - pz 0 1 z.arg‖ := LipschitzWith.of_dist_le_mul fun a b => by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact unit_lip.dist_le_mul a b
    have h6 := hl.hausdorffMeasure_image_le zero_le_one B
    rw [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h6
    have h7 := (measure_mono h4).trans (h6.trans vB)
    rwa [Real.volume_Icc, sub_zero, ENNReal.ofReal_le_ofReal_iff hx] at h7
  have n0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 z hz))
  have n0' : (‖z'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 z' hz'))
  have n1 : ‖z / ‖z‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 z hz))]
  have e : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * (z / ‖z‖) + ‖z'‖ * (z / ‖z‖ - z' / ‖z'‖) := by
    push_cast; field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, n1, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, norm_norm, norm_sub_rev, add_comm]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (h1 z' hz')).trans h3) h2

/-- Near the origin the values are small. -/
theorem near_origin (M : ℝ) {c : ℝ} (hc : 0 < c) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D → InjOn f D → f 0 = 0 →
    ‖deriv f 0‖ ≤ M → ∀ z, ‖z‖ ≤ r₀ → ‖f z‖ ≤ c := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 / 2 : ℝ) ^ (-koebeDistExp) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hM : 0 < |M| + 1 := by positivity
  refine ⟨min (1 / 2) (c / ((|M| + 1) * K)), by positivity, (min_le_left _ _).trans_lt (by norm_num), fun f hd hi h0 hM' z hz => ?_⟩
  have h1 : ‖z‖ ≤ 1 / 2 := hz.trans (min_le_left _ _)
  have h2 := norm_sub_le_growth_global (r := 1) hd hi (mem_ball_zero_iff.2 (by linarith) : z ∈ ball (0 : ℂ) 1)
  rw [h0, sub_zero, dist_zero_right, div_one] at h2
  have h3 : (1 - ‖z‖) ^ (-koebeDistExp) ≤ K := by
    rw [hK]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith [koebeDistExp_pos])
  have h4 : 0 ≤ (1 - ‖z‖) ^ (-koebeDistExp) := Real.rpow_nonneg (by linarith) _
  calc ‖f z‖ ≤ _ := h2
    _ ≤ c / ((|M| + 1) * K) * ((|M| + 1) * K) := by
      refine mul_le_mul (hz.trans (min_le_right _ _)) (mul_le_mul (hM'.trans (by linarith [le_abs_self M])) h3 h4 hM.le)
        (by positivity) (by positivity)
    _ = c := div_mul_cancel₀ _ (by positivity)

/-- **Length and area.** -/
theorem diam_small : ∀ M c ε : ℝ, 0 < c → 0 < ε → ∃ ρ > 0, ∀ (f : ℂ → ℂ) (G : ℂ → Sph) (E : Set ℂ) (p : ℂ),
  DifferentiableOn ℂ f D → InjOn f D → f 0 = 0 → ‖deriv f 0‖ ≤ M → c ≤ ‖p‖ → ContinuousOn G (closure D) →
  (∀ z ∈ D, G z = pt (f z)) → E ⊆ closure D → IsPreconnected E → (∀ z ∈ E, ∃ y, G z = pt y ∧ ‖y - p‖ < ρ) →
    ∀ z ∈ E, ∀ z' ∈ E, ‖z - z'‖ ≤ ε := by
  intro M c ε hc hε
  obtain ⟨r₀, hr0, hr1, hnear⟩ := near_origin M (half_pos hc)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 + 48 / ε := ⟨_, rfl⟩
  have hQε : 0 < 48 / ε := by positivity
  have hQ2 : 2 < Q := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Q / r₀ := ⟨_, rfl⟩
  have hLQ : r₀ * L = Q := by rw [hL]; field_simp
  have hL0 : 0 < L := by rw [hL]; positivity
  have hQL : Q ≤ L := by rw [← hLQ]; exact mul_le_of_le_one_left hL0.le hr1.le
  have hπ := Real.pi_pos
  have hexp : Real.exp (-L) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = c / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = β * Real.exp (-L) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαβ : α < β := by rw [hα]; exact mul_lt_of_lt_one_right hβ0 hexp
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = α * Real.exp (-L) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρα : ρ < α := by rw [hρ]; exact mul_lt_of_lt_one_right hα0 hexp
  have l1 : Real.log (β / α) = L := by
    rw [hα, div_mul_cancel_left₀ hβ0.ne', ← Real.exp_neg, neg_neg, Real.log_exp]
  have l2 : Real.log (α / ρ) = L := by
    rw [hρ, div_mul_cancel_left₀ hα0.ne', ← Real.exp_neg, neg_neg, Real.log_exp]
  refine ⟨ρ, hρ0, fun f G E p hd hi h0 hM hp hG hGf hED hE hEG z hz z' hz' => ?_⟩
  have hfar : ∀ z, ‖z‖ ≤ r₀ → β ≤ ‖f z - p‖ := fun z hz => by
    have h1 := hnear f hd hi h0 hM z hz
    have h2 := norm_sub_norm_le p (f z)
    rw [norm_sub_rev] at h2
    rw [hβ]; linarith
  have vB := rad_meas (p := p) hd hi hα0 hαβ hr0 hr1 fun z hz => hfar z hz.le
  rw [l1, hLQ] at vB
  -- a radius which stays away from `p`
  obtain ⟨θ₀, hθ, hθ'⟩ : ∃ θ₀ ∈ Ioc (-π) π, ∀ t ∈ Ico r₀ 1, α ≤ ‖f (pz 0 t θ₀) - p‖ := by
    by_contra hn
    push Not at hn
    have h1 : Ioc (-π) π ⊆ {θ ∈ Ioc (-π) π | ∃ t ∈ Ico r₀ 1, ‖f (pz 0 t θ) - p‖ ≤ α} := fun θ hθ => by
      obtain ⟨t, ht, h⟩ := hn θ hθ
      exact ⟨hθ, t, ht, h.le⟩
    have h2 := (measure_mono h1).trans vB
    rw [Real.volume_Ioc, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ (by linarith)] at h2
    nlinarith
  have vC := circ_meas (p := p) hd hi hρ0 hρα hr0 hθ fun t ht => hθ' t ⟨ht.1.le, ht.2⟩
  rw [l2] at vC
  -- the values near a point of the set
  have hv : ∀ z ∈ E, z ∈ D → ‖f z - p‖ < ρ := fun z hz hzD => by
    obtain ⟨y, h1, h2⟩ := hEG z hz
    rw [hGf z hzD] at h1
    rwa [OnePoint.coe_injective h1]
  have hE1 : ∀ z ∈ E, ‖z‖ ≤ 1 := fun z hz => by
    have h1 := hED hz
    unfold D at h1
    rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h1
  have hE0 : ∀ z ∈ E, r₀ < ‖z‖ := fun z hz => by
    by_contra h
    have h1 := hv z hz (mem_ball_zero_iff.2 ((not_lt.1 h).trans_lt hr1))
    linarith [hfar z (not_lt.1 h)]
  have hrad : ∀ z ∈ E, ∃ t ∈ Ico r₀ 1, ‖f (pz 0 t z.arg) - p‖ ≤ α := fun z hz => by
    obtain ⟨y, h1, h2⟩ := hEG z hz
    have hr := hE0 z hz
    have h3 : Tendsto (fun t : ℝ => pz 0 t z.arg) (𝓝[<] ‖z‖) (𝓝[closure D] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h4 := (radius_diff z.arg).continuous.tendsto ‖z‖
        rw [pz_polar] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hr] with t ht
        exact subset_closure (pz_mem _ (hr0.le.trans ht.1.le) (ht.2.trans_le (hE1 z hz)))
    have h4 : pt '' ball p ρ ∈ 𝓝 (G z) := by
      rw [h1]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_iff_norm.2 h2))
    have h6 : ∀ᶠ t in 𝓝[<] ‖z‖, G (pz 0 t z.arg) ∈ pt '' ball p ρ := ((hG z (hED hz)).tendsto.comp h3).eventually h4
    obtain ⟨t, ⟨w, hw, h5⟩, ht⟩ := (h6.and (Ioo_mem_nhdsLT hr)).exists
    have ht1 := ht.2.trans_le (hE1 z hz)
    rw [hGf _ (pz_mem _ (hr0.le.trans ht.1.le) ht1)] at h5
    refine ⟨t, ⟨ht.1.le, ht1⟩, ?_⟩
    rw [← OnePoint.coe_injective h5]
    exact (mem_ball_iff_norm.1 hw).le.trans hρα.le
  refine (small_set (B := {θ ∈ Ioc (-π) π | ∃ t ∈ Ico r₀ 1, ‖f (pz 0 t θ) - p‖ ≤ α})
    (C := {t ∈ Ioo r₀ 1 | ∃ θ ∈ Ioc (-π) π, ‖f (pz 0 t θ) - p‖ ≤ ρ}) hE (fun z hz h => ?_) hE1 (fun z hz => ⟨Complex.arg_mem_Ioc z, hrad z hz⟩)
    (fun z hz h => ⟨⟨hE0 z hz, h⟩, z.arg, Complex.arg_mem_Ioc z, by rw [pz_polar]; exact (hv z hz (mem_ball_zero_iff.2 h)).le⟩)
    (by positivity) (by positivity) vB vC hz hz').trans ?_
  · have := hE0 z hz
    rw [h, norm_zero] at this; linarith
  · have h1 : 4 * π ^ 2 / L ≤ 4 * π ^ 2 / Q := by gcongr
    have h2 : 2 * π + 4 * π ^ 2 ≤ 48 := by nlinarith [Real.pi_lt_d2]
    calc _ ≤ 2 * π / Q + 4 * π ^ 2 / Q := by linarith
      _ = (2 * π + 4 * π ^ 2) / Q := by ring
      _ ≤ 48 / Q := by gcongr
      _ ≤ ε := by
        rw [div_le_iff₀ (by linarith), hQ, mul_add, mul_div_cancel₀ _ hε.ne']
        linarith

end IGBlueprint.Lib.N34_5Fin
