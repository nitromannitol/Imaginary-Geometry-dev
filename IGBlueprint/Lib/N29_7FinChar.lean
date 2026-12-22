import IGBlueprint.Lib.N29_7FinDense
import IGBlueprint.Lib.N29_7FinRead

/-! For almost every canonical ray, the conditional law of the grounded field has Gaussian characters
for all tests supported where the means converge. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N28_4Fin LQGMetric

variable {p : Seed} {e : PlaneRay}

theorem continuous_mul_test {W : Set ℂ} (hW : IsOpen W) {f : ℂ → ℝ} (hf : ContinuousOn f W) {φ : TestC}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) : Continuous fun z => f z * φ z := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · exact ((hf.continuousAt (hW.mem_nhds (hφ hz))).mul φ.continuous.continuousAt)
  · have h1 : (fun z => f z * φ z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (φ : ℂ → ℝ)).isOpen_compl.mem_nhds hz] with w hw
      show f w * φ w = 0
      rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    exact continuousAt_const.congr h1.symm

theorem integrable_mul {W : Set ℂ} (hW : IsOpen W) {f : ℂ → ℝ} (hf : ContinuousOn f W) {φ : TestC}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) : Integrable fun z => f z * φ z :=
  (continuous_mul_test hW hf hφ).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

/-- Means converging uniformly on compact sets may be paired with a test. -/
theorem pair_tendsto {W : Set ℂ} (hW : IsOpen W) {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hf : ∀ k, ContinuousOn (f k) W)
    (h : TendstoLocallyUniformlyOn f g atTop W) {φ : TestC} (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) :
    Tendsto (fun k => ∫ z, f k z * φ z) atTop (𝓝 (∫ z, g z * φ z)) := by
  have hg : ContinuousOn g W := h.continuousOn (Frequently.of_forall hf)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).1 h _ hφ φ.hasCompactSupport.isCompact
  have hi : Integrable fun z => |φ z| := (φ.continuous.abs).integrable_of_hasCompactSupport φ.hasCompactSupport.abs
  set I := ∫ z, |φ z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu (ε / (I + 1)) (by positivity))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrable_mul hW (hf k) hφ) (integrable_mul hW hg hφ)]
  have h1 : ‖∫ z, (f k z * φ z - g z * φ z)‖ ≤ ∫ z, ε / (I + 1) * |φ z| := by
    refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun z => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := hN k hk z hz
      rw [dist_comm, Real.dist_eq] at this
      exact this.le
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero, mul_zero]
  rw [integral_const_mul, ← hI] at h1
  refine lt_of_le_of_lt h1 ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- A mean may be paired with tests converging uniformly inside a compact set. -/
theorem pair_unif {W K : Set ℂ} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : ContinuousOn f W)
    {χ : ℕ → TestC} {φ : TestC} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hdv : ∀ i z, |χ i z - φ z| ≤ b i)
    (hoff : ∀ i, ∀ z ∉ K, χ i z = 0) (hφ : ∀ z ∉ K, φ z = 0) :
    Tendsto (fun i => ∫ z, f z * χ i z) atTop (𝓝 (∫ z, f z * φ z)) := by
  have hsub : ∀ ψ : TestC, (∀ z ∉ K, ψ z = 0) → tsupport (ψ : ℂ → ℝ) ⊆ W := fun ψ h0 =>
    (closure_minimal (fun z hz => by by_contra hn; exact hz (h0 z hn)) hK.isClosed).trans hKW
  have hi : Integrable (K.indicator fun z => |f z|) :=
    (integrable_indicator_iff hK.measurableSet).2 ((hf.mono hKW).abs.integrableOn_compact hK)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun i => b i * ∫ z, K.indicator (fun z => |f z|) z) (fun i => ?_) (by
    simpa using hb.mul_const (∫ z, K.indicator (fun z => |f z|) z))
  rw [Real.dist_eq, ← integral_sub (integrable_mul hW hf (hsub _ (hoff i))) (integrable_mul hW hf (hsub _ hφ)),
    ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun z => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, mul_comm]
    exact mul_le_mul_of_nonneg_right (hdv i z) (abs_nonneg _)
  · rw [indicator_of_notMem hz, hoff i z hz, hφ z hz, sub_self, abs_zero, mul_zero, mul_zero]

theorem charG_tendsto {m v : ℕ → ℝ} {m₀ v₀ : ℝ} (hm : Tendsto m atTop (𝓝 m₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k => charGaussian (m k) (v k)) atTop (𝓝 (charGaussian m₀ v₀)) := by
  have h1 : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := N4_1Kernel.continuous_charGaussian
  have h2 : Tendsto (fun k => (m k, v k)) atTop (𝓝 (m₀, v₀)) := hm.prodMk_nhds hv
  have h3 := (h1.tendsto (m₀, v₀)).comp h2
  exact h3

/-- **Characters of the conditional law of the grounded field for all tests.** -/
theorem ae_char (hp : p.good) (hk : p.q < 4) {κ : Kernel PlaneRay PlaneField} [IsMarkovKernel κ]
    (hκ : ∀ φ : TestC, ∀ᵐ x ∂entrance p, (∀ k : ℕ, tsupport φ ⊆ x.1.outside k) →
      Tendsto (fun k : ℕ => charGaussian (∫ z, x.1.mean p k z * φ z) (greenCov (x.1.outside k) φ φ)) atTop
        (𝓝 (∫ g : PlaneField, cis (g φ) ∂κ x.1))) :
    ∀ᵐ e ∂p.rayLaw, Clean e → ∀ (W : Set ℂ), IsOpen W → W.Nonempty → W ⊆ slit e →
      TendstoLocallyUniformlyOn (fun (k : ℕ) z => e.mean p k z) (mlim p e) atTop W →
      ∀ φ : TestC, tsupport (φ : ℂ → ℝ) ⊆ W →
        ∫ g : PlaneField, cis (g φ) ∂κ e = charGaussian (∫ z, mlim p e z * φ z) (greenCov (slit e) φ φ) := by
  have h1 : ∀ᵐ e ∂p.rayLaw, ∀ (s : Finset (countableBasis ℂ)) (j : ℕ × ℕ),
      (∀ k : ℕ, tsupport (gen (piece s) j : ℂ → ℝ) ⊆ e.outside k) →
      Tendsto (fun k : ℕ => charGaussian (∫ z, e.mean p k z * gen (piece s) j z)
        (greenCov (e.outside k) (gen (piece s) j) (gen (piece s) j))) atTop
        (𝓝 (∫ g : PlaneField, cis (g (gen (piece s) j)) ∂κ e)) :=
    ae_ray_of_entrance hp hk (ae_all_iff.2 fun s => ae_all_iff.2 fun j => hκ _)
  filter_upwards [h1, ae_banks hp hk] with e he hbk hcl W hW hWne hWs hu φ hφ
  have hSne : (slit e).Nonempty := hWne.mono hWs
  have hS := pit_slit hcl.nice hcl.fine hSne
  have hmc : ∀ k : ℕ, ContinuousOn (e.mean p k) W := fun k z hz =>
    ((hbk k).1 z (slit_sub _ (hWs hz))).1.continuousAt.continuousWithinAt
  have hgc : ContinuousOn (mlim p e) W := hu.continuousOn (Frequently.of_forall hmc)
  obtain ⟨s, hs1, hs2⟩ := exists_piece φ.hasCompactSupport.isCompact hW hφ
  obtain ⟨n, k, b, hb, hφ0, hχ0, hdv, hg⟩ := exists_gen_in (piece s) φ hs1
  set χ : ℕ → TestC := fun i => gen (piece s) (n, k i) with hχ
  have hK : IsCompact (exhaustK (piece s) n : Set ℂ) := (exhaustK (piece s) n).isCompact
  have hKW : (exhaustK (piece s) n : Set ℂ) ⊆ W := (exhaustK_subset _ n).trans hs2
  have hχW : ∀ i, tsupport (χ i : ℂ → ℝ) ⊆ W := fun i =>
    (closure_minimal (fun z hz => by by_contra hn; exact hz (hχ0 i z hn)) hK.isClosed).trans hKW
  -- the formula for the listed tests
  have h2 : ∀ i, ∫ g : PlaneField, cis (g (χ i)) ∂κ e =
      charGaussian (∫ z, mlim p e z * χ i z) (greenCov (slit e) (χ i) (χ i)) := fun i => by
    refine tendsto_nhds_unique (he s (n, k i) fun m => (hχW i).trans (hWs.trans (slit_sub _))) ?_
    exact charG_tendsto (pair_tendsto hW hmc hu (hχW i)) (tendsto_green_slit hcl.nice hcl.fine hcl.adm hSne (χ i))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have h3 := charG_tendsto (pair_unif hW hK hKW hgc hb hdv hχ0 hφ0)
    (green_of_unif hS hb hdv (fun i z hz => hχ0 i z fun h => hz (hR h)) fun z hz => hφ0 z fun h => hz (hR h))
  refine tendsto_nhds_unique ?_ h3
  refine Tendsto.congr h2 ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun i => ?_) (integrable_const _) (fun i => ?_) ?_
  · exact (N22_1Fin.measurable_test measurable_id (χ i)).aestronglyMeasurable
  · exact ae_of_all _ fun g => (norm_cis _).le
  · exact ae_of_all _ fun g => (continuous_cis'.tendsto _).comp (hg g)

end IGBlueprint.Lib.N29_7Fin
