import IGBlueprint.Lib.N25_2Side
import IGBlueprint.Lib.N26_1FinRecover
import LQGMetric.Papers.MQ.HarmGrad

/-!
# Node 22.1, finite weights: cutting off a harmonic field

`exists_probe`: for a compact `K` in a window `W` there are a finite measure `ν` and test functions
`ψ x` (radial bumps), uniformly bounded and supported in one compact subset of `W`, such that every
distribution `k` which is harmonic on `W` agrees on `K` with a smooth compactly supported `u` whose
energy is at most `∫ k(ψ x)² dν(x)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real Distributions

namespace IGBlueprint.Lib.N22_1Weight

open IGBlueprint LQGMetric LQGMetric.GM LQGMetric.MarkovZB QuantumZipper IGBlueprint.Lib.N25_2

variable {W : Window}

/-! ### Bumps with centres in a compact set -/

section Bumps

variable {K₂ : Set ℂ} {K₃ : Compacts ℂ} {δ : ℝ} (hδ : 0 < δ)
  (h23 : ∀ x ∈ K₂, closedBall x δ ⊆ (K₃ : Set ℂ)) (h3 : (K₃ : Set ℂ) ⊆ (W : Set ℂ))

/-- normalized bumps -/
def nb (δ : ℝ) (x : ℂ) (y : ℂ) : ℝ := (∫ z, prof δ z)⁻¹ * prof δ (y - x)

theorem nb_contDiff (x : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (nb δ x) :=
  contDiff_const.mul ((contDiff_prof δ).comp (contDiff_id.sub contDiff_const))

include hδ in
theorem nb_zero {x y : ℂ} (h : y ∉ closedBall x δ) : nb δ x y = 0 := by
  rw [mem_closedBall, dist_eq_norm, not_le] at h
  unfold nb
  rw [prof_eq_zero hδ h.le, mul_zero]

/-- the bumps as tests on `W` -/
def nbT (x : K₂) : Test W :=
  TestFunction.ofSupportedInCLM ℝ h3
    (testFamK K₃ (fun (x : K₂) => nb δ x) (fun x => nb_contDiff x)
      (fun x _ hy => nb_zero hδ fun h => hy (h23 x x.2 h)) x)

theorem nbT_apply (x : K₂) (y : ℂ) : (nbT hδ h23 h3 x : ℂ → ℝ) y = nb δ x y := rfl

theorem continuous_nbT [CompactSpace K₂] : Continuous (nbT hδ h23 h3) := by
  have hD : ∀ i : ℕ, Continuous fun p : K₂ × ℂ => iteratedFDeriv ℝ i (nb δ p.1) p.2 := by
    intro i
    have e : (fun p : K₂ × ℂ => iteratedFDeriv ℝ i (nb δ p.1) p.2) =
        fun p => (∫ z, prof δ z)⁻¹ • iteratedFDeriv ℝ i (prof δ) (p.2 - p.1) := by
      funext p
      have h1 : nb δ p.1 = fun y => (∫ z, prof δ z)⁻¹ • (fun y => prof δ (y - p.1)) y := rfl
      rw [h1, iteratedFDeriv_const_smul_apply' (f := fun y => prof δ (y - p.1))
        (((contDiff_prof δ).comp
        (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by exact_mod_cast le_top)),
        iteratedFDeriv_comp_sub]
    rw [e]
    have hc : Continuous fun p : K₂ × ℂ => iteratedFDeriv ℝ i (prof δ) (p.2 - p.1) :=
      ((contDiff_prof δ).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_snd.sub (continuous_subtype_val.comp continuous_fst))
    exact (continuous_const (y := (∫ z, prof δ z)⁻¹)).smul hc
  exact (TestFunction.ofSupportedInCLM ℝ h3).continuous.comp
    (continuous_testFamK _ _ (fun x : K₂ => nb_contDiff x)
      (fun x _ hy => nb_zero hδ fun h => hy (h23 x x.2 h)) hD)

theorem measurable_pair_nbT [CompactSpace K₂] {Ω : Type} [MeasurableSpace Ω] {k : Ω → Fld W}
    (hk : Measurable k) : Measurable fun p : Ω × K₂ => k p.1 (nbT hδ h23 h3 p.2) := by
  have := measurable_uncurry_of_continuous_of_measurable
    (u := fun (y : K₂) (ω : Ω) => k ω (nbT hδ h23 h3 y))
    (fun ω => (map_continuous (k ω)).comp (continuous_nbT hδ h23 h3))
    (fun y => (measurable_distOn_apply _).comp hk)
  exact this.comp measurable_swap

theorem nbT_eval {k : Fld W} {g : ℂ → ℝ} (hg : Harmonic (points W) g)
    (hrep : Represents k (points W) g) (x : K₂) : k (nbT hδ h23 h3 x) = g x := by
  rw [hrep _ (nbT hδ h23 h3 x).tsupport_subset]
  simp only [nbT_apply]
  have hB : closedBall (x : ℂ) δ ⊆ (W : Set ℂ) := (h23 x x.2).trans h3
  have hmv := integral_mul_radial_of_harmonic W.isOpen hg hB (continuous_prof δ)
    (fun x hx => prof_eq_zero hδ hx.le) (prof_rot δ)
  have hI := integral_prof_pos hδ
  have e : ∫ y, g y * nb δ x y = (∫ z, prof δ z)⁻¹ * ∫ y, g (x + y) * prof δ y := by
    rw [← integral_const_mul]
    rw [← integral_add_left_eq_self (fun y => g y * nb δ x y) (x : ℂ)]
    congr 1; funext y
    unfold nb
    simp only [add_sub_cancel_left]; ring
  rw [e, hmv]
  field_simp

end Bumps

/-- Cauchy–Schwarz on a set of finite measure -/
theorem sq_setIntegral_le {T : Set ℂ} (hT : volume T ≠ ⊤) {f : ℂ → ℝ} (hf : IntegrableOn f T)
    (hf2 : IntegrableOn (fun x => f x ^ 2) T) :
    (∫ x in T, f x) ^ 2 ≤ (volume T).toReal * ∫ x in T, f x ^ 2 := by
  have hq : ∀ t : ℝ, 0 ≤ (volume T).toReal * (t * t) + (-2 * ∫ x in T, f x) * t +
      ∫ x in T, f x ^ 2 := fun t => by
    have h0 : 0 ≤ ∫ x in T, (t - f x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hc : IntegrableOn (fun _ : ℂ => t * t) T := integrableOn_const hT
    have e : ∫ x in T, (t - f x) ^ 2 = ∫ x in T, ((t * t + (-2 * t) * f x) + f x ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        show (t - f x) ^ 2 = (t * t + (-2 * t) * f x) + f x ^ 2
        ring)
    have e2 : ∫ x in T, ((t * t + (-2 * t) * f x) + f x ^ 2) =
        (∫ x in T, (t * t + (-2 * t) * f x)) + ∫ x in T, f x ^ 2 :=
      integral_add (hc.add (hf.const_mul _)) hf2
    have e3 : ∫ x in T, (t * t + (-2 * t) * f x) =
        (∫ x in T, t * t) + ∫ x in T, (-2 * t) * f x := integral_add hc (hf.const_mul _)
    have e4 : ∫ x in T, (-2 * t) * f x = (-2 * t) * ∫ x in T, f x := integral_const_mul _ _
    rw [e, e2, e3, e4, setIntegral_const, smul_eq_mul, measureReal_def] at h0
    linarith
  have h := discrim_le_zero hq
  unfold discrim at h
  nlinarith

/-- **The gradient of the cut-off.** -/
theorem fderiv_cut_le {K₂ : Set ℂ} (hK₂ : IsCompact K₂) (hK₂W : K₂ ⊆ points W) {δ : ℝ} (hδ : 0 < δ)
    {χ : ℂ → ℝ} (hχ : Differentiable ℝ χ) (hχ1 : ∀ z, |χ z| ≤ 1) {C₁ : ℝ}
    (hC₁ : ∀ z, ‖fderiv ℝ χ z‖ ≤ C₁) {g : ℂ → ℝ} (hg : Harmonic (points W) g) {z : ℂ}
    (hz : ∀ y ∈ ball z δ, closedBall y δ ⊆ K₂) :
    ‖fderiv ℝ (fun y => χ y * g y) z‖ ≤
      (8 / δ + C₁) * (oscC δ * ∫ y in K₂, |g y|) := by
  have hgi : IntegrableOn (fun y => |g y|) K₂ :=
    ((hg.continuousOn).mono hK₂W).abs.integrableOn_compact hK₂
  set M := oscC δ * ∫ y in K₂, |g y| with hM
  have hzz : z ∈ ball z δ := mem_ball_self hδ
  have hsup : ∀ y ∈ ball z δ, |g y| ≤ M := fun y hy => by
    have h1 := abs_sub_le_integral_of_harmonic W.isOpen hg hδ ((hz y hy).trans hK₂W) 0
    simp only [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hgi
      (Eventually.of_forall fun y => abs_nonneg _) (Eventually.of_forall (hz y hy)))
      (oscC_nonneg hδ))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hsup z hzz)
  have hbW : ball z δ ⊆ points W := fun y hy =>
    hK₂W (hz y hy (mem_closedBall_self hδ.le))
  have hgrad : ‖fderiv ℝ g z‖ ≤ 8 * M / δ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := MQ.norm_fderiv_le_of_harmonic (g := g) (w := z) (a := 0) hδ
      (show 0 < M + ε * δ / 8 by positivity) (fun y hy => hg y (hbW hy)) (fun y hy => by
        rw [sub_zero]; exact (hsup y hy).trans (le_add_of_nonneg_right (by positivity)))
    refine h.trans (le_of_eq ?_)
    field_simp
  have hgd : DifferentiableAt ℝ g z :=
    (HarmonicAt.analyticAt (hg z (hbW hzz))).differentiableAt
  rw [fderiv_fun_mul (hχ z) hgd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 : |χ z| * ‖fderiv ℝ g z‖ ≤ 1 * (8 * M / δ) :=
    mul_le_mul (hχ1 z) hgrad (norm_nonneg _) zero_le_one
  have a2 : |g z| * ‖fderiv ℝ χ z‖ ≤ M * C₁ :=
    mul_le_mul (hsup z hzz) (hC₁ z) (norm_nonneg _) hM0
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  ring

/-- **Harmonic fields are smooth functions of controlled energy on compact sets.** -/
theorem exists_probe {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ points W) :
    ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (ψ : X → Test W) (M : ℝ) (K' : Set ℂ),
      IsFiniteMeasure ν ∧ IsCompact K' ∧ K' ⊆ points W ∧ (∀ x z, |ψ x z| ≤ M) ∧
      (∀ x, ∀ z ∉ K', ψ x z = 0) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {k : Ω → Fld W}, Measurable k →
        Measurable fun p : Ω × X => k p.1 (ψ p.2)) ∧
      ∀ k : Fld W, HarmonicDist k (points W) → ∃ u : zsSub (W : Set ℂ),
        (∀ φ : Test W, tsupport φ ⊆ K → k φ = regular W u.1 φ) ∧
        ENNReal.ofReal (energy (points W) u.1) ≤ ∫⁻ x, ENNReal.ofReal (k (ψ x) ^ 2) ∂ν := by
  obtain ⟨ε, hε, hεW⟩ := hK.exists_cthickening_subset_open W.isOpen hKW
  set δ := ε / 5 with hδdef
  have hδ : 0 < δ := by positivity
  have h5 : ε = 5 * δ := by rw [hδdef]; ring
  set K₂ := cthickening (4 * δ) K with hK₂def
  have hK₂ : IsCompact K₂ := hK.cthickening
  let K₃ : Compacts ℂ := ⟨cthickening ε K, hK.cthickening⟩
  have h3 : (K₃ : Set ℂ) ⊆ (W : Set ℂ) := hεW
  have hball : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ x ∈ cthickening a K, closedBall x b ⊆
      cthickening (a + b) K := fun {a b} ha hb x hx => by
    rw [add_comm a b]
    exact (closedBall_subset_cthickening hx b).trans (cthickening_cthickening_subset hb ha K)
  have h23 : ∀ x ∈ K₂, closedBall x δ ⊆ (K₃ : Set ℂ) := fun x hx => by
    show closedBall x δ ⊆ cthickening ε K
    rw [h5, show 5 * δ = 4 * δ + δ by ring]
    exact hball (by positivity) hδ.le x hx
  have hK₂W : K₂ ⊆ points W := (cthickening_mono (by linarith) K).trans hεW
  have : CompactSpace K₂ := isCompact_iff_compactSpace.1 hK₂
  -- the cutoff
  obtain ⟨χ, hχ01, hχ1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn
    (D := ⟨thickening δ K, isOpen_thickening⟩) hK (self_subset_thickening hδ K)
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ : ℂ → ℝ) := χ.contDiff
  obtain ⟨C₁, hC₁⟩ := (hχs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hTK : tsupport (χ : ℂ → ℝ) ⊆ cthickening δ K :=
    χ.tsupport_subset.trans (thickening_subset_cthickening δ K)
  have hTf : volume (cthickening δ K) ≠ ⊤ := hK.cthickening.measure_lt_top.ne
  set V := (volume (cthickening δ K)).toReal
  set c := (2 * Real.pi)⁻¹ * (((8 / δ + C₁) * oscC δ) ^ 2 * (volume K₂).toReal * V) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨M, hM⟩ := (continuous_prof δ).bounded_above_of_compact_support (hasCompactSupport_prof hδ)
  refine ⟨K₂, inferInstance, ENNReal.ofReal c • Measure.comap Subtype.val volume,
    nbT hδ h23 h3, (∫ z, prof δ z)⁻¹ * M, K₃, ?_, K₃.isCompact, h3, fun x z => ?_, fun x z hz => ?_,
    fun hk => measurable_pair_nbT hδ h23 h3 hk, fun k hk => ?_⟩
  · refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [(MeasurableEmbedding.subtype_coe hK₂.measurableSet).comap_apply, image_univ,
      Subtype.range_coe]
    exact hK₂.measure_lt_top
  · rw [nbT_apply]
    unfold nb
    rw [abs_mul, abs_of_pos (inv_pos.2 (integral_prof_pos hδ))]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_pos.2 (integral_prof_pos hδ)).le
  · rw [nbT_apply]
    exact nb_zero hδ fun h => hz (h23 x x.2 h)
  · obtain ⟨g, hg, hrep⟩ := hk
    set u : ℂ → ℝ := fun y => χ y * g y with hu
    have hus : tsupport u ⊆ cthickening δ K := (tsupport_mul_subset_left).trans hTK
    have hTW : cthickening δ K ⊆ points W := (cthickening_mono (by linarith) K).trans hεW
    have hud : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := by
      refine contDiff_iff_contDiffAt.2 fun y => ?_
      by_cases hy : y ∈ points W
      · exact hχs.contDiffAt.mul
          ((HarmonicAt.analyticAt (hg y hy)).contDiffAt)
      · have : u =ᶠ[𝓝 y] fun _ => 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hTW (hus h))
        exact contDiffAt_const.congr_of_eventuallyEq this
    have huc : HasCompactSupport u := χ.hasCompactSupport.mul_right
    refine ⟨⟨u, hud, huc, hus.trans hTW⟩, fun φ hφ => ?_, ?_⟩
    · rw [hrep φ φ.tsupport_subset,
        regular_apply (hud.continuous.locallyIntegrable.locallyIntegrableOn _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show g z * φ z = χ z * g z * φ z
      by_cases hz : z ∈ tsupport φ
      · have h1 : χ z = 1 := hχ1 (hφ hz)
        rw [h1, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    · have hgc : ContinuousOn g K₂ := (continuousOn_of_harmonic hg).mono hK₂W
      have hgi : IntegrableOn (fun y => |g y|) K₂ := hgc.abs.integrableOn_compact hK₂
      have hg2 : IntegrableOn (fun y => g y ^ 2) K₂ := (hgc.pow 2).integrableOn_compact hK₂
      have hcs := sq_setIntegral_le hK₂.measure_lt_top.ne hgi (by simpa only [sq_abs] using hg2)
      simp only [sq_abs] at hcs
      set S := ∫ y in K₂, |g y|
      have e1 : ∫⁻ x, ENNReal.ofReal (k (nbT hδ h23 h3 x) ^ 2)
          ∂(ENNReal.ofReal c • Measure.comap Subtype.val volume : Measure K₂) =
          ENNReal.ofReal (c * ∫ y in K₂, g y ^ 2) := by
        rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul hc0,
          ofReal_integral_eq_lintegral_ofReal hg2 (Eventually.of_forall fun _ => sq_nonneg _),
          ← lintegral_subtype_comap hK₂.measurableSet]
        congr 1
        exact lintegral_congr fun x => by rw [nbT_eval hδ h23 h3 hg hrep]
      rw [e1]
      refine ENNReal.ofReal_le_ofReal ?_
      set B := (8 / δ + C₁) * (oscC δ * S) with hB
      have hderiv : ∀ y, ‖fderiv ℝ u y‖ ^ 2 ≤
          (cthickening δ K).indicator (fun _ => B ^ 2) y := by
        intro y
        by_cases hy : y ∈ cthickening δ K
        · rw [indicator_of_mem hy]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine fderiv_cut_le hK₂ hK₂W hδ (hχs.differentiable (by simp))
            (fun z => by rw [abs_of_nonneg (hχ01 z).1]; exact (hχ01 z).2) hC₁ hg fun w hw => ?_
          have h1 := hball hδ.le hδ.le y hy (ball_subset_closedBall hw)
          refine (hball (by positivity) hδ.le w h1).trans (cthickening_mono (by linarith) K)
        · rw [indicator_of_notMem hy]
          have : u =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hus h)
          rw [this.fderiv_eq]
          simp
      have hint : Integrable ((cthickening δ K).indicator (fun _ : ℂ => B ^ 2)) :=
        (integrable_indicator_iff isClosed_cthickening.measurableSet).2 (integrableOn_const hTf)
      have h7 : ∫ y in points W, ‖fderiv ℝ u y‖ ^ 2 ≤ V * B ^ 2 :=
        calc ∫ y in points W, ‖fderiv ℝ u y‖ ^ 2
            ≤ ∫ y in points W, (cthickening δ K).indicator (fun _ => B ^ 2) y :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
                hint.integrableOn (Eventually.of_forall hderiv)
          _ ≤ ∫ y, (cthickening δ K).indicator (fun _ => B ^ 2) y :=
              setIntegral_le_integral hint (Eventually.of_forall fun _ =>
                indicator_nonneg (fun _ _ => sq_nonneg _) _)
          _ = V * B ^ 2 := by
              rw [integral_indicator_const _ isClosed_cthickening.measurableSet, measureReal_def,
                smul_eq_mul]
      show (2 * Real.pi)⁻¹ * ∫ y in points W, ‖fderiv ℝ u y‖ ^ 2 ≤ _
      have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
      have h8 : V * B ^ 2 ≤ ((8 / δ + C₁) * oscC δ) ^ 2 * (volume K₂).toReal * V *
          ∫ y in K₂, g y ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcs
          (show 0 ≤ V * ((8 / δ + C₁) * oscC δ) ^ 2 by positivity)
        rw [hB]
        nlinarith
      calc (2 * Real.pi)⁻¹ * ∫ y in points W, ‖fderiv ℝ u y‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * (((8 / δ + C₁) * oscC δ) ^ 2 * (volume K₂).toReal * V *
              ∫ y in K₂, g y ^ 2) :=
            mul_le_mul_of_nonneg_left (h7.trans h8) (by positivity)
        _ = _ := by rw [hc]; ring

end IGBlueprint.Lib.N22_1Weight
