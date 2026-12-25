import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Transfer of a limit through prefixes whose laws are close in total variation.

`x` is the sample on the near side, `D` on the limit side; both have a prefix in `U × C`.  If the
two prefix laws are summably close and every sample `x` with the same prefix as a fixed `D` has
`F x` close to `G D`, then the averages of `F` converge to the average of `G`.  No coupling is
constructed: `F` is replaced by its conditional mean given the prefix. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N76_5Seam

/-- A uniform bound on the two measures of sets bounds the integrals of a bounded function. -/
theorem abs_integral_sub_le {Z : Type*} [MeasurableSpace Z] {μ ν : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {τ : ℝ} (hτ : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ τ)
    {g : Z → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ z, |g z| ≤ K) (hK0 : 0 ≤ K) :
    |∫ z, g z ∂μ - ∫ z, g z ∂ν| ≤ 2 * K * τ := by
  have h0 : ∀ z, 0 ≤ g z + K := fun z => by linarith [(abs_le.1 (hK z)).1]
  have hb : ∀ z, g z + K ≤ 2 * K := fun z => by linarith [(abs_le.1 (hK z)).2]
  have hint : ∀ (m : Measure Z) [IsProbabilityMeasure m], Integrable g m := fun m _ =>
    Integrable.of_bound hg.aestronglyMeasurable K (ae_of_all _ fun z => by
      simpa [Real.norm_eq_abs] using hK z)
  have hlayer : ∀ (m : Measure Z) [IsProbabilityMeasure m],
      ∫ z, g z ∂m + K = ∫ t in Ioc 0 (2 * K), m.real {z | t ≤ g z + K} := by
    intro m _
    have h1 : ∫ z, g z ∂m + K = ∫ z, (g z + K) ∂m := by
      rw [integral_add (hint m) (integrable_const K)]
      simp
    rw [h1]
    exact Integrable.integral_eq_integral_Ioc_meas_le ((hint m).add (integrable_const K))
      (ae_of_all _ h0) (ae_of_all _ hb)
  have hIint : ∀ (m : Measure Z) [IsProbabilityMeasure m],
      IntegrableOn (fun t => m.real {z | t ≤ g z + K}) (Ioc 0 (2 * K)) := by
    intro m _
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun t => ?_)
    · have hanti : Antitone (fun t => m.real {z | t ≤ g z + K}) := fun s t hst =>
        measureReal_mono (fun z hz => le_trans hst hz)
      exact hanti.measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have e : ∫ z, g z ∂μ - ∫ z, g z ∂ν =
      ∫ t in Ioc 0 (2 * K), (μ.real {z | t ≤ g z + K} - ν.real {z | t ≤ g z + K}) := by
    rw [integral_sub (hIint μ) (hIint ν), ← hlayer μ, ← hlayer ν]
    ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := τ) measure_Ioc_lt_top fun t _ => ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact hτ _ (measurableSet_le measurable_const (hg.add_const K))
  · rw [Real.volume_real_Ioc_of_le (by linarith), sub_zero, mul_comm]

/-- **The transfer lemma.** -/
theorem tendsto_of_prefix {X U C Ω : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace C] [MeasurableSpace Ω]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (R : U → Measure Ω)
    (hR : ∀ᵐ p ∂ρ, IsProbabilityMeasure (R p))
    (μ : ℕ → Measure X) [∀ j, IsProbabilityMeasure (μ j)]
    (cX : ℕ → X → U × C) (hcX : ∀ j, Measurable (cX j))
    (cD : ℕ → U → Ω → C) (hcD : ∀ j p, Measurable (cD j p))
    (κ : ℕ → Kernel U C) [∀ j, IsMarkovKernel (κ j)]
    (hκ : ∀ j, ∀ᵐ p ∂ρ, κ j p = (R p).map (cD j p))
    [MeasurableEq (U × C)]
    (τ : ℕ → ℝ) (hτs : Summable τ)
    (hτ : ∀ j A, MeasurableSet A →
      |((μ j).map (cX j)).real A - (ρ ⊗ₘ κ j).real A| ≤ τ j)
    (F : X → ℝ) (hF : Measurable F) (K : ℝ) (hK : ∀ x, |F x| ≤ K)
    (Good : ℕ → Set X) (hGm : ∀ j, MeasurableSet (Good j)) (hGood : ∀ j, ∀ᵐ x ∂μ j, x ∈ Good j)
    (G : U → Ω → ℝ) (hG : ∀ p, Measurable (G p))
    (hdet : ∀ᵐ p ∂ρ, ∀ᵐ D ∂R p, ∀ x : ℕ → X,
      (∀ᶠ j in atTop, x j ∈ Good j ∧ cX j (x j) = (p, cD j p D)) →
      Tendsto (fun j => F (x j)) atTop (𝓝 (G p D))) :
    Tendsto (fun j => ∫ x, F x ∂μ j) atTop (𝓝 (∫ p, ∫ D, G p D ∂R p ∂ρ)) := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK (Classical.arbitrary X))
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => le_trans (abs_nonneg _) (hτ j ∅ MeasurableSet.empty)
  set M : ℕ → Measure (U × C) := fun j => (μ j).map (cX j) with hMdef
  haveI : ∀ j, IsProbabilityMeasure (M j) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hcX j).aemeasurable).2 inferInstance
  set Q : ℕ → Measure ((U × C) × X) := fun j => (μ j).map (fun x => (cX j x, x)) with hQdef
  have hQm : ∀ j, Measurable (fun x => (cX j x, x)) := fun j => (hcX j).prodMk measurable_id
  haveI : ∀ j, IsProbabilityMeasure (Q j) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hQm j).aemeasurable).2 inferInstance
  set ν : ℕ → Kernel (U × C) X := fun j => (Q j).condKernel with hνdef
  have hfst : ∀ j, (Q j).fst = M j := by
    intro j
    show ((μ j).map (fun x => (cX j x, x))).map Prod.fst = (μ j).map (cX j)
    rw [Measure.map_map measurable_fst (hQm j)]
    rfl
  have hdis : ∀ j, M j ⊗ₘ ν j = Q j := by
    intro j
    rw [← hfst j]
    exact (Q j).disintegrate (Q j).condKernel
  set S : ℕ → Set ((U × C) × X) := fun j => {w | cX j w.2 = w.1 ∧ w.2 ∈ Good j} with hSdef
  have hSm : ∀ j, MeasurableSet (S j) := by
    intro j
    have h1 : MeasurableSet {w : (U × C) × X | cX j w.2 = w.1} :=
      measurableSet_eq_fun ((hcX j).comp measurable_snd) measurable_fst
    exact h1.inter (measurable_snd (hGm j))
  have hfib : ∀ j, ∀ᵐ z ∂M j, ∀ᵐ x ∂ν j z, cX j x = z ∧ x ∈ Good j := by
    intro j
    have h1 : ∀ᵐ w ∂Q j, w ∈ S j := by
      refine (ae_map_iff (hQm j).aemeasurable (hSm j)).2 ?_
      filter_upwards [hGood j] with x hx
      exact ⟨rfl, hx⟩
    rw [← hdis j] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  set g : ℕ → U × C → ℝ := fun j z => ∫ x, F x ∂ν j z with hgdef
  have hgm : ∀ j, Measurable (g j) := fun j =>
    (hF.stronglyMeasurable.integral_kernel (κ := ν j)).measurable
  have hgb : ∀ j z, |g j z| ≤ K := by
    intro j z
    have := norm_integral_le_of_norm_le_const (μ := ν j z) (f := F) (C := K)
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hK x)
    simpa [Real.norm_eq_abs, probReal_univ] using this
  have hgF : ∀ j, ∫ z, g j z ∂M j = ∫ x, F x ∂μ j := by
    intro j
    have hFs : Integrable (fun w : (U × C) × X => F w.2) (M j ⊗ₘ ν j) :=
      Integrable.of_bound (hF.comp measurable_snd).aestronglyMeasurable K
        (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hK w.2)
    have h1 := Measure.integral_compProd hFs
    rw [hdis j] at h1
    rw [show (∫ z, g j z ∂M j) = ∫ z, ∫ x, F (z, x).2 ∂ν j z ∂M j from rfl, ← h1]
    exact integral_map (hQm j).aemeasurable (hF.comp measurable_snd).aestronglyMeasurable
  -- the exceptional prefixes
  set N : ℕ → Set (U × C) := fun j =>
    toMeasurable (M j) {z | ¬ ∀ᵐ x ∂ν j z, cX j x = z ∧ x ∈ Good j} with hNdef
  have hNm : ∀ j, MeasurableSet (N j) := fun j => measurableSet_toMeasurable _ _
  have hN0 : ∀ j, M j (N j) = 0 := fun j => by
    rw [hNdef]
    simp only [measure_toMeasurable]
    exact ae_iff.1 (hfib j)
  have hΛN : ∀ j, (ρ ⊗ₘ κ j) (N j) ≤ ENNReal.ofReal (τ j) := by
    intro j
    have h1 := hτ j (N j) (hNm j)
    have h2 : (M j).real (N j) = 0 := by rw [measureReal_def, hN0 j]; rfl
    rw [show ((μ j).map (cX j)) = M j from rfl, h2, zero_sub, abs_neg,
      abs_of_nonneg measureReal_nonneg] at h1
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h1
  have hBC : ∀ᵐ p ∂ρ, ∑' j, κ j p (Prod.mk p ⁻¹' N j) ≠ ∞ := by
    have hm : ∀ j, Measurable fun p => κ j p (Prod.mk p ⁻¹' N j) := fun j =>
      Kernel.measurable_kernel_prodMk_left (hNm j)
    have h1 : ∫⁻ p, ∑' j, κ j p (Prod.mk p ⁻¹' N j) ∂ρ ≠ ∞ := by
      rw [lintegral_tsum fun j => (hm j).aemeasurable]
      refine ne_top_of_le_ne_top (hτs.tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum fun j => ?_)
      rw [← Measure.compProd_apply (hNm j)]
      exact hΛN j
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) h1] with p hp
    exact hp.ne
  set h : ℕ → U → ℝ := fun j p => ∫ c, g j (p, c) ∂κ j p with hhdef
  have hhm : ∀ j, Measurable (h j) := fun j =>
    ((hgm j).stronglyMeasurable.integral_kernel_prod_right' (κ := κ j)).measurable
  have hhb : ∀ j p, |h j p| ≤ K := by
    intro j p
    have := norm_integral_le_of_norm_le_const (μ := κ j p) (f := fun c => g j (p, c)) (C := K)
      (ae_of_all _ fun c => by simpa [Real.norm_eq_abs] using hgb j (p, c))
    simpa [Real.norm_eq_abs, probReal_univ] using this
  have hlim : ∀ᵐ p ∂ρ, Tendsto (fun j => h j p) atTop (𝓝 (∫ D, G p D ∂R p)) := by
    filter_upwards [hR, hdet, hBC, ae_all_iff.2 hκ] with p hRp hdp hbc hκp
    have h1 : ∀ j, h j p = ∫ D, g j (p, cD j p D) ∂R p := by
      intro j
      show ∫ c, g j (p, c) ∂κ j p = _
      rw [hκp j]
      exact integral_map (hcD j p).aemeasurable
        ((hgm j).comp measurable_prodMk_left).aestronglyMeasurable
    have h2 : ∑' j, R p {D | (p, cD j p D) ∈ N j} ≠ ∞ := by
      have e : ∀ j, R p {D | (p, cD j p D) ∈ N j} = κ j p (Prod.mk p ⁻¹' N j) := by
        intro j
        rw [hκp j, Measure.map_apply (hcD j p) (measurable_prodMk_left (hNm j))]
        rfl
      simp only [e]
      exact hbc
    have h3 : ∀ᵐ D ∂R p, Tendsto (fun j => g j (p, cD j p D)) atTop (𝓝 (G p D)) := by
      filter_upwards [ae_eventually_notMem h2, hdp] with D hD hdD
      have hgood : ∀ᶠ j in atTop, ∀ᵐ x ∂ν j (p, cD j p D),
          cX j x = (p, cD j p D) ∧ x ∈ Good j := by
        filter_upwards [hD] with j hj
        by_contra hc
        exact hj (subset_toMeasurable _ _ hc)
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_contra hcon
      push Not at hcon
      -- choose samples in the fibres which stay away from the limit whenever possible
      have hex : ∀ j, ∃ x : X, (∀ᵐ y ∂ν j (p, cD j p D),
            cX j y = (p, cD j p D) ∧ y ∈ Good j) →
          (x ∈ Good j ∧ cX j x = (p, cD j p D)) ∧
          (ε ≤ dist (g j (p, cD j p D)) (G p D) → ε / 2 ≤ dist (F x) (G p D)) := by
        intro j
        by_cases hc : ∀ᵐ y ∂ν j (p, cD j p D), cX j y = (p, cD j p D) ∧ y ∈ Good j
        swap
        · exact ⟨Classical.arbitrary X, fun h => absurd h hc⟩
        by_cases hfar : ε ≤ dist (g j (p, cD j p D)) (G p D)
        swap
        · obtain ⟨x, hx⟩ := hc.exists
          exact ⟨x, fun _ => ⟨⟨hx.2, hx.1⟩, fun h => absurd h hfar⟩⟩
        have : ∃ x, (cX j x = (p, cD j p D) ∧ x ∈ Good j) ∧ ε / 2 ≤ dist (F x) (G p D) := by
          by_contra hno
          push Not at hno
          have hle : ∀ᵐ x ∂ν j (p, cD j p D), ‖F x - G p D‖ ≤ ε / 2 := by
            filter_upwards [hc] with x hx
            rw [← dist_eq_norm]
            exact (hno x hx).le
          have hFi : Integrable F (ν j (p, cD j p D)) :=
            Integrable.of_bound hF.aestronglyMeasurable K
              (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hK x)
          have := norm_integral_le_of_norm_le_const hle
          rw [integral_sub hFi (integrable_const _)] at this
          simp only [integral_const, probReal_univ, one_smul, mul_one] at this
          rw [← dist_eq_norm] at this
          exact absurd (le_trans hfar this) (by linarith)
        obtain ⟨x, hx, hxF⟩ := this
        exact ⟨x, fun _ => ⟨⟨hx.2, hx.1⟩, fun _ => hxF⟩⟩
      choose x hx using hex
      have h4 := hdD x (hgood.mono fun j hj => (hx j hj).1)
      rw [Metric.tendsto_atTop] at h4
      obtain ⟨n1, hn1⟩ := h4 (ε / 2) (by linarith)
      obtain ⟨n2, hn2⟩ := eventually_atTop.1 hgood
      obtain ⟨j, hj, hjfar⟩ := hcon (max n1 n2)
      have h5 := (hx j (hn2 j (le_trans (le_max_right _ _) hj))).2 hjfar
      exact absurd (hn1 j (le_trans (le_max_left _ _) hj)) (not_lt.2 h5)
    simp only [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun j => ((hgm j).comp (measurable_prodMk_left.comp (hcD j p))).aestronglyMeasurable)
      (integrable_const K) (fun j => ae_of_all _ fun D => by
        simpa [Real.norm_eq_abs] using hgb j _) h3
  have hIlim : Tendsto (fun j => ∫ p, h j p ∂ρ) atTop (𝓝 (∫ p, ∫ D, G p D ∂R p ∂ρ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun j => (hhm j).aestronglyMeasurable) (integrable_const K)
      (fun j => ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hhb j p) hlim
  have hΛ : ∀ j, ∫ z, g j z ∂(ρ ⊗ₘ κ j) = ∫ p, h j p ∂ρ := by
    intro j
    exact Measure.integral_compProd (Integrable.of_bound (hgm j).aestronglyMeasurable K
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hgb j z))
  have hdiff : Tendsto (fun j => ∫ x, F x ∂μ j - ∫ p, h j p ∂ρ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j => 2 * K * τ j) atTop (𝓝 0) := by
      simpa using hτs.tendsto_atTop_zero.const_mul (2 * K)
    refine squeeze_zero_norm (fun j => ?_) h0
    rw [Real.norm_eq_abs, ← hgF j, ← hΛ j]
    exact abs_integral_sub_le (hτ j) (hgm j) (hgb j) hK0
  have := hdiff.add hIlim
  simpa using this

end IGBlueprint.Lib.N76_5Seam
