import IGBlueprint.Lib.N1_1CutPhysical
import IGBlueprint.Lib.N1_1SGap
import IGBlueprint.Lib.N1_1Barrier

/-! The test and its two compensators are flat on intervals close to the collision set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω : Type*} {X : Ω → ℝ → ℝ}

private theorem primitive_flat {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ}
    (hu : u ≤ v) (hz : ∀ r ∈ Icc u v, f r = 0) :
    (∫ r in (0 : ℝ)..u, f r) = ∫ r in (0 : ℝ)..v, f r := by
  have he : (∫ r in u..v, f r) = ∫ _ in u..v, (0 : ℝ) :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le hu])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 u)
    (hf.intervalIntegrable u v),he]
  simp

theorem test_flat (b σ : ℝ) (n k : ℕ) (ω : Ω) (hc : Continuous (X ω)) {ε : ℝ}
    (hε : (n + 1 : ℝ) * (2 * ε) < 1) {u v : ℝ≥0} (huv : u ≤ v)
    (h : ∀ r ∈ Icc u v, X ω r ≤ 2 * ε) :
    correctedTest b σ n (X ω) (cap X k u ω) = correctedTest b σ n (X ω) (cap X k v ω) ∧
    testClock σ n (X ω) (cap X k u ω) = testClock σ n (X ω) (cap X k v ω) := by
  by_cases hu : exitT (control X) k ω ≤ u
  · simp only [cap,← NNReal.coe_min,min_eq_right hu,min_eq_right (hu.trans huv),and_self]
  let w := min v (exitT (control X) k ω)
  have huw : u ≤ w := le_min huv (le_of_not_ge hu)
  have hu' := NNReal.coe_le_coe.mpr huw
  have hz (r : ℝ) (hr : r ∈ Icc (u : ℝ) (w : ℝ)) : (n + 1 : ℝ) * X ω r < 1 := by
    have hr' : r.toNNReal ∈ Icc u v := ⟨(Real.le_toNNReal_iff_coe_le
      (u.coe_nonneg.trans hr.1)).mpr hr.1, (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans
      (min_le_left _ _)⟩
    have hh := h _ hr'
    rw [Real.coe_toNNReal _ (u.coe_nonneg.trans hr.1)] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt hε
  have hf := primitive_flat ((continuous_generator n b σ).comp hc) hu'
    (fun r hr => by simp [(below (hz r hr) b σ).2.1])
  have hg := primitive_flat ((continuous_coefficients b σ).2.comp
    ((continuous_const (y := (n + 1 : ℝ))).mul hc)) hu'
    (fun r hr => (below (hz r hr) b σ).2.2)
  change (∫ r in (0 : ℝ)..u, bracket σ ((n + 1 : ℝ) * X ω r)) =
    ∫ r in (0 : ℝ)..w, bracket σ ((n + 1 : ℝ) * X ω r) at hg
  simp only [Function.comp_apply] at hf
  have hu0 : cap X k u ω = (u : ℝ) := by
    rw [cap,← NNReal.coe_min,min_eq_left (le_of_not_ge hu)]
  have hw : cap X k v ω = (w : ℝ) := (NNReal.coe_min _ _).symm
  rw [hu0,hw]
  refine ⟨?_,hg⟩
  unfold correctedTest test
  rw [(below (hz u (left_mem_Icc.mpr hu')) b σ).1,
    (below (hz w (right_mem_Icc.mpr hu')) b σ).1, hf]

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem adapted_primitive (ha : Adapted 𝓕 (fun t ω => X ω t))
    (hc : ∀ ω, Continuous (X ω)) {f : ℝ → ℝ} (hf : Continuous f) :
    StronglyAdapted 𝓕 (fun t ω => ∫ s in (0 : ℝ)..t, f (X ω s)) := by
  intro t
  let : MeasurableSpace Ω := 𝓕 t
  let Y (s : ℝ) (ω : Ω) := f (X ω (min s.toNNReal t))
  have hY : Measurable (Function.uncurry Y) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro ω
      exact hf.comp ((hc ω).comp (NNReal.continuous_coe.comp
        (continuous_real_toNNReal.min continuous_const)))
    · intro s
      exact hf.measurable.comp ((ha _).mono (𝓕.mono (min_le_right _ t)) le_rfl)
  have he : (fun ω => ∫ s in (0 : ℝ)..t, f (X ω s)) =
      fun ω => ∫ s in (0 : ℝ)..t, Y s ω := by
    funext ω
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs : s ∈ Icc (0 : ℝ) (t : ℝ) := (uIcc_of_le t.coe_nonneg) ▸ hs
    unfold Y
    rw [Real.coe_toNNReal _ hs.1,min_eq_left hs.2]
  dsimp only
  rw [he]
  simp only [intervalIntegral]
  exact (hY.stronglyMeasurable.integral_prod_left' (μ := volume.restrict _)).sub
    (hY.stronglyMeasurable.integral_prod_left' (μ := volume.restrict _))

theorem adapted_tests (ha : Adapted 𝓕 (fun t ω => X ω t))
    (hc : ∀ ω, Continuous (X ω)) (n : ℕ) (b σ : ℝ) :
    StronglyAdapted 𝓕 (fun t ω => correctedTest b σ n (X ω) t) ∧
    StronglyAdapted 𝓕 (fun t ω => testClock σ n (X ω) t) := by
  refine ⟨?_,adapted_primitive ha hc ((continuous_coefficients b σ).2.comp
    ((continuous_const (y := (n + 1 : ℝ))).mul continuous_id'))⟩
  intro t
  have ht := (smooth_test n).continuous.measurable
  have h0 := (ha 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
  simp only [NNReal.coe_zero] at h0
  exact ((ht.comp (ha t)).sub (ht.comp h0)).stronglyMeasurable.sub
    (adapted_primitive ha hc (continuous_generator n b σ) t)

end IGBlueprint.Lib.N1_1.GapCutoff
