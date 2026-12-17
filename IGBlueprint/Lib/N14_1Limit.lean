import IGBlueprint.Lib.N14_1Split
import IGBlueprint.Lib.CurveBorel

/-!
# Node 14.1, uniqueness: the limit bound rules out singular left marginals (step U8)

IG.tex 6900-6917. Along a subsequence with one order, summing over the `m` labels gives
`ν(f) ≤ 1/4 + m (C/c)² π(f)` for Lipschitz `0 ≤ f ≤ 1`. By regularity the two left marginals
cannot then be singular.

* `lipCut`: the Lipschitz cutoff `max (1 - (k+1) d(x, F)) 0` of a closed set.
* **`not_singular_of_lipschitz_bound`**: on a pseudometric Borel space, a bound
  `μ(f) ≤ δ + K μ'(f)` with `δ < 1` for all Lipschitz `0 ≤ f ≤ 1` excludes `μ ⟂ μ'`.
* **`bichord_unique_of_bound`**: uniqueness of `Bichord` laws from such a bound, in one of the
  two orders, for every two `Bichord` laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

section Abstract

variable {α : Type} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]

/-- The Lipschitz cutoff of `F` at scale `1/(k+1)`. -/
def lipCut (F : Set α) (k : ℕ) (x : α) : ℝ := max (1 - ((k : ℝ) + 1) * infDist x F) 0

theorem lipCut_lipschitz (F : Set α) (k : ℕ) :
    LipschitzWith (⟨(k : ℝ) + 1, by positivity⟩ : ℝ≥0) (lipCut F k) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [lipCut, Real.dist_eq, NNReal.coe_mk]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h : |infDist x F - infDist y F| ≤ dist x y := by
    have := (lipschitz_infDist_pt (s := F)).dist_le_mul x y
    rwa [Real.dist_eq, NNReal.coe_one, one_mul] at this
  calc |1 - ((k : ℝ) + 1) * infDist x F - (1 - ((k : ℝ) + 1) * infDist y F)|
      = ((k : ℝ) + 1) * |infDist x F - infDist y F| := by
        rw [show 1 - ((k : ℝ) + 1) * infDist x F - (1 - ((k : ℝ) + 1) * infDist y F) =
          ((k : ℝ) + 1) * (infDist y F - infDist x F) by ring, abs_mul, abs_sub_comm (infDist y F),
          abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    _ ≤ ((k : ℝ) + 1) * dist x y := mul_le_mul_of_nonneg_left h (by positivity)

theorem lipCut_mem (F : Set α) (k : ℕ) (x : α) : 0 ≤ lipCut F k x ∧ lipCut F k x ≤ 1 :=
  ⟨le_max_right _ _, max_le (by
    have := infDist_nonneg (x := x) (s := F)
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]) zero_le_one⟩

theorem integrable_lipCut (F : Set α) (k : ℕ) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable (lipCut F k) μ :=
  (integrable_const (1 : ℝ)).mono (lipCut_lipschitz F k).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg (lipCut_mem F k x).1]
      exact (lipCut_mem F k x).2)

theorem lipCut_of_mem {F : Set α} (k : ℕ) {x : α} (hx : x ∈ F) : lipCut F k x = 1 := by
  simp [lipCut, infDist_zero_of_mem hx]

theorem tendsto_lipCut {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (x : α) :
    Tendsto (fun k => lipCut F k x) atTop (𝓝 (F.indicator 1 x)) := by
  by_cases hx : x ∈ F
  · simp only [lipCut_of_mem _ hx, indicator_of_mem hx, Pi.one_apply]
    exact tendsto_const_nhds
  · rw [indicator_of_notMem hx]
    have hd := (hF.notMem_iff_infDist_pos hne).1 hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist x F)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have : 1 < ((k : ℝ) + 1) * infDist x F := by
      rw [div_lt_iff₀ hd] at hN
      nlinarith
    simp only [lipCut]
    exact (max_eq_right (by linarith)).symm

/-- **A Lipschitz bound excludes singular laws** (step U8). -/
theorem not_singular_of_lipschitz_bound {μ μ' : Measure α} [IsProbabilityMeasure μ]
    [IsFiniteMeasure μ'] {δ K : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (h : ∀ f : α → ℝ, (∃ L, LipschitzWith L f) → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ x, f x ∂μ ≤ δ + K * ∫ x, f x ∂μ') :
    ¬ μ ⟂ₘ μ' := by
  rintro ⟨s, hs, hμs, hμ's⟩
  have hsc : μ sᶜ = 1 := by rw [prob_compl_eq_one_sub hs, hμs, tsub_zero]
  have hε : ENNReal.ofReal ((1 - δ) / 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  obtain ⟨F, hFs, hFc, hlt⟩ := hs.compl.exists_isClosed_lt_add (by rw [hsc]; simp) hε
  have hFr : 1 < μ.real F + (1 - δ) / 2 := by
    rw [hsc] at hlt
    have := (ENNReal.toReal_lt_toReal (by simp) (by finiteness)).2 hlt
    rwa [ENNReal.toReal_add (measure_ne_top μ F) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at this
  have hF0 : μ' F = 0 := measure_mono_null hFs hμ's
  have hne : F.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [h0, measureReal_empty] at hFr
    linarith
  have hFm : MeasurableSet F := hFc.measurableSet
  have hlow : ∀ k, μ.real F ≤ ∫ x, lipCut F k x ∂μ := fun k => by
    rw [← integral_indicator_one hFm]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hFm) (integrable_lipCut F k μ)
      fun x => ?_
    by_cases hx : x ∈ F
    · rw [indicator_of_mem hx, lipCut_of_mem _ hx]; rfl
    · rw [indicator_of_notMem hx]; exact (lipCut_mem F k x).1
  have hup : Tendsto (fun k : ℕ => ∫ x, lipCut F k x ∂μ') atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ') (F := fun k : ℕ => lipCut F k)
      (f := F.indicator 1) (fun _ => (1 : ℝ))
      (fun k => (lipCut_lipschitz F k).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (lipCut_mem F k x).1]
        exact (lipCut_mem F k x).2)
      (ae_of_all _ (tendsto_lipCut hFc hne))
    rwa [integral_indicator_one hFm, measureReal_def, hF0, ENNReal.toReal_zero] at this
  have hlim : Tendsto (fun k : ℕ => δ + K * ∫ x, lipCut F k x ∂μ') atTop (𝓝 (δ + K * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hup)
  have hle : μ.real F ≤ δ + K * 0 := ge_of_tendsto hlim (Eventually.of_forall fun k =>
    (hlow k).trans (h _ ⟨_, lipCut_lipschitz F k⟩ (lipCut_mem F k)))
  linarith

end Abstract

/-- The limit bound of IG.tex 6904-6908 for two laws of the left curve. -/
def LimitBound (μ μ' : Measure Curve) : Prop :=
  ∃ δ K : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ f : Curve → ℝ, (∃ L, LipschitzWith L f) →
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∫ x, f x ∂μ ≤ δ + K * ∫ x, f x ∂μ'

theorem not_singular_of_limitBound {μ μ' : Measure Curve} [IsProbabilityMeasure μ]
    [IsFiniteMeasure μ'] (h : LimitBound μ μ') : ¬ μ ⟂ₘ μ' := by
  obtain ⟨δ, K, h0, h1, hb⟩ := h
  exact not_singular_of_lipschitz_bound h0 h1 hb

/-- **Uniqueness of `Bichord` laws from the limit bound in one of the two orders.** -/
theorem bichord_unique_of_bound {k : ℝ} {w : Word}
    (hB : ∀ ρ ρ', Bichord k w ρ → Bichord k w ρ' →
      LimitBound (ρ.map Prod.fst) (ρ'.map Prod.fst) ∨
      LimitBound (ρ'.map Prod.fst) (ρ.map Prod.fst)) :
    ∀ ν ν', Bichord k w ν → Bichord k w ν' → ν = ν' := by
  refine bichord_unique_of_not_singular fun ρ ρ' hρ hρ' hs => ?_
  have := hρ.1
  have := hρ'.1
  rcases hB ρ ρ' hρ hρ' with h | h
  · exact not_singular_of_limitBound h hs
  · exact not_singular_of_limitBound h hs.symm

end IGBlueprint.Lib.N14_1
