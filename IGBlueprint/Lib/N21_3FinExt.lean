import IGBlueprint.Lib.N21_3FinRank
import IGBlueprint.Lib.SemimartLoc
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! # The isometry for smooth functions of a stopped Itô process

`ItoData.l2_stop`: `E (F(X_τ) - F(X_0) - ∫₀^τ LF)² = E ∫₀^τ Γ(F)` for `F ∈ C³` and a bounded
stopping time. Also the extension of smooth functions of one variable. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint.Lib.Semimart

/-- A function smooth on an open interval agrees near a smaller closed one with a smooth one. -/
theorem smooth_ext {a a' b' b : ℝ} (h1 : a < a') (h2 : b' < b) {g : ℝ → ℝ}
    (hg : ∀ r ∈ Ioo a b, ContDiffAt ℝ 3 g r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 3 f ∧ ∀ r ∈ Icc a' b', f =ᶠ[𝓝 r] g := by
  obtain ⟨χ, hχ, -, hs, h1'⟩ := exists_contDiff_support_eq_eq_one_iff (n := (3 : ℕ∞))
    (s := Ioo ((3 * a + a') / 4) ((3 * b + b') / 4)) (t := Icc ((a + a') / 2) ((b + b') / 2))
    isOpen_Ioo isClosed_Icc
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨fun r => χ r * g r, contDiff_iff_contDiffAt.2 fun r => ?_, fun r hr => ?_⟩
  · by_cases hr : r ∈ Ioo a b
    · exact hχ.contDiffAt.mul (hg r hr)
    · have hz : (fun r => χ r * g r) =ᶠ[𝓝 r] fun _ => 0 := by
        have ho : IsOpen (Icc ((3 * a + a') / 4) ((3 * b + b') / 4))ᶜ := isClosed_Icc.isOpen_compl
        have hm : r ∈ (Icc ((3 * a + a') / 4) ((3 * b + b') / 4))ᶜ := fun h =>
          hr ⟨by linarith [h.1], by linarith [h.2]⟩
        filter_upwards [ho.mem_nhds hm] with y hy
        have : χ y = 0 := by
          by_contra h
          have h' : y ∈ Function.support χ := h
          rw [hs] at h'
          exact hy (Ioo_subset_Icc_self h')
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hm : r ∈ Ioo ((a + a') / 2) ((b + b') / 2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds hm] with y hy
    rw [(h1' y).1 (Ioo_subset_Icc_self hy), one_mul]

theorem trunc_eq_indicator (T : ℝ≥0) (β : ℝ → ℝ) : trunc T β = (Iic (T : ℝ)).indicator β := by
  funext u; unfold trunc
  by_cases hu : u ≤ T
  · rw [indicator_of_mem (mem_Iic.2 hu), ite_eq_left hu]
  · rw [indicator_of_notMem (by simpa using hu), ite_eq_right hu]

/-- The integral of a cut-off density. -/
theorem integral_trunc_min (T t : ℝ≥0) (β : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..t, trunc T β u = ∫ u in (0 : ℝ)..(min t T : ℝ≥0), β u := by
  rw [trunc_eq_indicator, intervalIntegral.integral_of_le t.coe_nonneg,
    setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg _), NNReal.coe_min]

section Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ}

/-- **The isometry of a coordinate.** -/
theorem l2_coord (h : ItoData P 𝓕 X M b a K) (i : ι) (t : ℝ≥0) :
    ∫ ω, (M i t ω - M i 0 ω) ^ 2 ∂P = ∫ ω, (∫ u in (0 : ℝ)..t, a i i u ω) ∂P := by
  have h1 := integral_mul_cross_increment_sub (h.mart i) (h.mart i) (h.bracket i i)
    (h.bdd i) (h.bdd i) (zero_le : (0 : ℝ≥0) ≤ t) (V := fun _ => 1) stronglyMeasurable_const (C := 1)
    (fun _ => by simp)
  have hm : ∀ r, Measurable (M i r) := fun r =>
    (((h.mart i).stronglyMeasurable r).mono (𝓕.le r)).measurable
  have hA0 : ∀ ω, Semimart.Ab a i i 0 ω = 0 := fun ω => by simp [Semimart.Ab]
  have hAi : Integrable (Semimart.Ab a i i t) P := by
    have h2 : Integrable (fun ω => M i t ω * M i t ω) P := by
      refine Integrable.of_bound ((hm t).mul (hm t)).aestronglyMeasurable (K * K)
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h.bdd i t ω) (h.bdd i t ω) (abs_nonneg _) h.K_nonneg
    refine (h2.sub ((h.bracket i i).integrable t)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have hSi : Integrable (fun ω => (M i t ω - M i 0 ω) ^ 2) P := by
    refine Integrable.of_bound (((hm t).sub (hm 0)).pow_const 2).aestronglyMeasurable
      ((K + K) ^ 2) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (h.bdd i t ω) (h.bdd i 0 ω))) 2
  have h3 := integral_sub hSi hAi
  have h4 : ∫ ω, ((M i t ω - M i 0 ω) ^ 2 - Semimart.Ab a i i t ω) ∂P = 0 := by
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hA0]; ring
  rw [h4] at h3
  show _ = ∫ ω, Semimart.Ab a i i t ω ∂P
  linarith

/-- **The isometry of a smooth function of the process stopped at a bounded time.** -/
theorem l2_stop (h : ItoData P 𝓕 X M b a K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0))) {T : ℝ≥0}
    (hτT : ∀ ω, τ ω ≤ T)
    (hpsd : ∀ u ω (v : ι → ℝ), 0 ≤ ∑ i, ∑ j, a i j u ω * (v i * v j))
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) :
    ∫ ω, (F (X (τ ω) ω) - F (X 0 ω) - ∫ u in (0 : ℝ)..τ ω,
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) ^ 2 ∂P =
    ∫ ω, (∫ u in (0 : ℝ)..τ ω, brGen F F (X u.toNNReal ω) (fun i j => a i j u ω)) ∂P := by
  have hR : 0 ≤ K + K * T := add_nonneg h.K_nonneg (mul_nonneg h.K_nonneg T.2)
  obtain ⟨G, hG, hGc, hGF⟩ := ItoData.exists_cutoff hF hR
  obtain ⟨C, hC, h0, h1, h2, hL⟩ := exists_bounds_of_hasCompactSupport hG hGc
  have hX : ∀ (t : ℝ≥0) ω, G =ᶠ[𝓝 (X (min t (τ ω)) ω)] F := fun t ω =>
    hGF _ (h.norm_X_le_of_le ((min_le_right _ _).trans (hτT ω)) ω)
  obtain ⟨K', h'⟩ := h.comp_stop hτ hτT hpsd (κ := Unit) (F := fun _ => G) (fun _ => hG) hC
    (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun _ => hL)
  have key := l2_coord h' () T
  have hz : ∀ (ω : Ω) (u : ℝ), u ∈ uIcc (0 : ℝ) (τ ω) → u.toNNReal ≤ τ ω := fun ω u hu => by
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hu
    rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
  have e1 : ∀ ω, itoProc G (fun t ω => X (min t (τ ω)) ω)
        (fun i u ω => trunc (τ ω) (fun v => b i v ω) u)
        (fun i j u ω => trunc (τ ω) (fun v => a i j v ω) u) T ω -
      itoProc G (fun t ω => X (min t (τ ω)) ω)
        (fun i u ω => trunc (τ ω) (fun v => b i v ω) u)
        (fun i j u ω => trunc (τ ω) (fun v => a i j v ω) u) 0 ω =
      F (X (τ ω) ω) - F (X 0 ω) - ∫ u in (0 : ℝ)..τ ω,
        itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω) := by
    intro ω
    have eT : G (X (min T (τ ω)) ω) = F (X (τ ω) ω) := by
      rw [(hX T ω).self_of_nhds, min_eq_right (hτT ω)]
    have e0 : G (X (min 0 (τ ω)) ω) = F (X 0 ω) := by
      rw [(hX 0 ω).self_of_nhds, min_eq_left zero_le]
    have eI : (∫ u in ((0 : ℝ≥0) : ℝ)..T, itoGen G (X (min u.toNNReal (τ ω)) ω)
        (fun i => trunc (τ ω) (fun v => b i v ω) u)
        (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) =
        ∫ u in (0 : ℝ)..τ ω, itoGen F (X u.toNNReal ω) (fun i => b i u ω)
          (fun i j => a i j u ω) := by
      have hf : (fun u : ℝ => itoGen G (X (min u.toNNReal (τ ω)) ω)
          (fun i => trunc (τ ω) (fun v => b i v ω) u)
          (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) =
          trunc (τ ω) fun u => itoGen F (X (min u.toNNReal (τ ω)) ω) (fun i => b i u ω)
            (fun i j => a i j u ω) := by
        funext u
        rw [ItoData.itoGen_congr (hX _ ω)]
        unfold trunc
        by_cases hu : u ≤ τ ω
        · simp only [hu, ite_true]
        · simp only [hu, ite_false]; exact itoGen_zero F _
      rw [hf, NNReal.coe_zero, integral_trunc_min, min_eq_right (hτT ω)]
      refine intervalIntegral.integral_congr fun u hu => ?_
      simp only [min_eq_left (hz ω u hu)]
    unfold itoProc genInt
    rw [eT, e0, eI, intervalIntegral.integral_same]
    ring
  have e2 : ∀ ω, (∫ u in (0 : ℝ)..T, brGen G G (X (min u.toNNReal (τ ω)) ω)
      (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) =
      ∫ u in (0 : ℝ)..τ ω, brGen F F (X u.toNNReal ω) (fun i j => a i j u ω) := by
    intro ω
    have hf : (fun u : ℝ => brGen G G (X (min u.toNNReal (τ ω)) ω)
        (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) =
        trunc (τ ω) fun u => brGen F F (X (min u.toNNReal (τ ω)) ω) (fun i j => a i j u ω) := by
      funext u
      have hD : ∀ i, D1 G (X (min u.toNNReal (τ ω)) ω) i = D1 F (X (min u.toNNReal (τ ω)) ω) i :=
        fun i => by unfold D1; rw [(hX _ ω).fderiv_eq]
      unfold trunc brGen
      simp only [hD]
      by_cases hu : u ≤ τ ω
      · simp only [hu, ite_true]
      · simp only [hu, ite_false, zero_mul, Finset.sum_const_zero]
    rw [hf, integral_trunc_min, min_eq_right (hτT ω)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp only [min_eq_left (hz ω u hu)]
  simp only [e1, e2] at key
  exact key

end Ito

end IGBlueprint.Lib.N21_3Fin
