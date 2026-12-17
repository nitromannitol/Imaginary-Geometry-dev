import IGBlueprint.Lib.N1_1CutLimit

/-! The two stopped martingale identities for the full gap from the smooth tests. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

def corrected (b : ℝ) (X : ℝ → ℝ) (T : ℝ) : ℝ :=
  X T - X 0 - ∫ s in (0 : ℝ)..T, b / X s

def correctedTest (b σ : ℝ) (n : ℕ) (X : ℝ → ℝ) (T : ℝ) : ℝ :=
  test n (X T) - test n (X 0) -
    ∫ s in (0 : ℝ)..T, drift b σ ((n + 1 : ℝ) * X s) / X s

def testClock (σ : ℝ) (n : ℕ) (X : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, bracket σ ((n + 1 : ℝ) * X s)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem stopped_limits (b σ K : ℝ) (X : Ω → ℝ → ℝ) (T : ℝ≥0 → Ω → ℝ)
    (hg : ∀ᵐ ω ∂P, Continuous (X ω) ∧ (∀ s, 0 ≤ X ω s) ∧
      (∀ᵐ s ∂volume, 0 ≤ s → 0 < X ω s) ∧ X ω 0 ≤ K ∧
      ∀ t, 0 ≤ T t ω ∧ T t ω ≤ K ∧ X ω (T t ω) ≤ K ∧
      IntervalIntegrable (fun s => (X ω s)⁻¹) volume 0 (T t ω) ∧
      (∫ s in (0 : ℝ)..T t ω, (X ω s)⁻¹) ≤ K)
    (ha : StronglyAdapted 𝓕 (fun t ω => corrected b (X ω) (T t ω)))
    (ht : StronglyAdapted 𝓕 T)
    (hm : ∀ n, Martingale (fun t ω => correctedTest b σ n (X ω) (T t ω)) 𝓕 P)
    (hq : ∀ n, Martingale (fun t ω => correctedTest b σ n (X ω) (T t ω) ^ 2 -
      testClock σ n (X ω) (T t ω)) 𝓕 P) :
    Martingale (fun t ω => corrected b (X ω) (T t ω)) 𝓕 P ∧
    Martingale (fun t ω => corrected b (X ω) (T t ω)^2 - σ^2 * T t ω) 𝓕 P := by
  obtain ⟨D,Q,hD,hQ,hb⟩ := compensator_bounds b σ
  have bound (t : ℝ≥0) (n : ℕ) : ∀ᵐ ω ∂P,
      ‖correctedTest b σ n (X ω) (T t ω)‖ ≤ K + K + D * K ∧
      ‖testClock σ n (X ω) (T t ω)‖ ≤ Q * K := by
    filter_upwards [hg] with ω h
    obtain ⟨_,hn,_,hx,hu⟩ := h
    obtain ⟨hl,ht',hv,hi,hi'⟩ := hu t
    obtain ⟨h1,h2⟩ := hb (X ω) (T t ω) hn hl hi n
    have he (s : ℝ) (hs : X ω s ≤ K) : ‖test n (X ω s)‖ ≤ K := by
      rw [Real.norm_eq_abs]
      exact (test_bound _ _).trans ((abs_of_nonneg (hn s)).trans_le hs)
    refine ⟨(norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (he _ hv) (he _ hx)))
      (h1.trans (mul_le_mul_of_nonneg_left hi' hD))),h2.trans (mul_le_mul_of_nonneg_left ht' hQ)⟩
  have conv (t : ℝ≥0) : ∀ᵐ ω ∂P,
      Tendsto (fun n => correctedTest b σ n (X ω) (T t ω)) atTop
        (𝓝 (corrected b (X ω) (T t ω))) ∧
      Tendsto (fun n => testClock σ n (X ω) (T t ω)) atTop (𝓝 (σ^2 * T t ω)) := by
    filter_upwards [hg] with ω h
    obtain ⟨hc,hn,hp,_,hu⟩ := h
    obtain ⟨hl,_,_,hi,_⟩ := hu t
    obtain ⟨h1,h2⟩ := limits b σ hc hn hl hp hi
    exact ⟨((tendsto_test (hn _)).sub (tendsto_test (hn _))).sub h1,h2⟩
  refine ⟨martingale_of_bounded_limit hm ha (fun t => ⟨_,fun n =>
    (bound t n).mono fun _ h => h.1⟩) (fun t => (conv t).mono fun _ h => h.1),
    martingale_of_bounded_limit hq (fun t =>
      ((ha t).pow 2).sub (stronglyMeasurable_const.mul (ht t))) ?_
      (fun t => (conv t).mono fun _ h => (h.1.pow 2).sub h.2)⟩
  intro t
  refine ⟨(K + K + D * K)^2 + Q * K,fun n => ?_⟩
  filter_upwards [bound t n] with ω h
  refine (norm_sub_le _ _).trans (add_le_add ?_ h.2)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h.1 _

end IGBlueprint.Lib.N1_1.GapCutoff
