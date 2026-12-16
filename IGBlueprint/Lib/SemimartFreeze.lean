import IGBlueprint.Lib.SemimartIto

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Freezing at a deterministic horizon

`ItoData.freeze`: if `X = M + ∫ b` carries the Itô data `(M, b, a)`, then the frozen process
`t ↦ X_{t ∧ T}` carries the frozen data `(M_{· ∧ T}, b 1_{u ≤ T}, a 1_{u ≤ T})` with the same
constant. The base is `martingale_freeze`: a martingale frozen at a deterministic time is a
martingale. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- A martingale frozen at a deterministic time is a martingale. -/
theorem martingale_freeze {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓕 P) (T : ℝ≥0) :
    Martingale (fun t => f (min t T)) 𝓕 P := by
  refine ⟨fun t => (hf.stronglyMeasurable (min t T)).mono (𝓕.mono (min_le_left _ _)),
    fun s t hst => ?_⟩
  rcases le_or_gt T s with hTs | hsT
  · have h1 : min t T = T := min_eq_right (hTs.trans hst)
    have h2 : min s T = T := min_eq_right hTs
    simp only [h1, h2]
    rw [condExp_of_stronglyMeasurable (𝓕.le s) ((hf.stronglyMeasurable T).mono (𝓕.mono hTs))
      (hf.integrable T)]
  · have h2 : min s T = s := min_eq_left hsT.le
    simp only [h2]
    exact hf.condExp_ae_eq (le_min hst hsT.le)

/-- The truncation of a density at a horizon. -/
def trunc (T : ℝ≥0) (β : ℝ → ℝ) (u : ℝ) : ℝ := if u ≤ T then β u else 0

theorem measurable_trunc (T : ℝ≥0) {β : ℝ → ℝ} (hβ : Measurable β) :
    Measurable (trunc T β) :=
  Measurable.ite measurableSet_Iic hβ measurable_const

theorem abs_trunc_le (T : ℝ≥0) {β : ℝ → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u, |β u| ≤ K) (u : ℝ) :
    |trunc T β u| ≤ K := by
  unfold trunc; split_ifs
  · exact hK u
  · simpa using hK0

/-- The integral of the truncated density is the frozen integral. -/
theorem integral_trunc (T : ℝ≥0) {β : ℝ → ℝ} (hβ : Measurable β) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u, |β u| ≤ K) (t : ℝ≥0) :
    ∫ u in (0 : ℝ)..t, trunc T β u = ∫ u in (0 : ℝ)..(min t T : ℝ≥0), β u := by
  have hint : ∀ p q : ℝ, IntervalIntegrable (trunc T β) volume p q := fun p q =>
    intervalIntegrable_of_bdd (measurable_trunc T hβ) (abs_trunc_le T hK0 hK) p q
  rcases le_total t T with htT | hTt
  · rw [min_eq_left htT]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
    exact if_pos (hu.2.trans (NNReal.coe_le_coe.2 htT))
  · rw [min_eq_right hTt, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 T) (hint T t)]
    have h1 : ∫ u in (0 : ℝ)..T, trunc T β u = ∫ u in (0 : ℝ)..T, β u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg T)] at hu
      exact if_pos hu.2
    have h2 : ∫ u in (T : ℝ)..t, trunc T β u = 0 := by
      rw [← intervalIntegral.integral_zero (a := (T : ℝ)) (b := (t : ℝ)) (μ := volume)]
      refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hTt)] at hu
      exact if_neg (not_le.2 hu.1)
    rw [h1, h2, add_zero]

namespace ItoData

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ}

/-- **Freezing.** The process frozen at the horizon `T` carries the frozen Itô data. -/
theorem freeze (h : ItoData P 𝓕 X M b a K) (T : ℝ≥0) :
    ItoData P 𝓕 (fun t => X (min t T)) (fun i t => M i (min t T))
      (fun i u ω => trunc T (fun v => b i v ω) u)
      (fun i j u ω => trunc T (fun v => a i j v ω) u) K where
  K_nonneg := h.K_nonneg
  mart i := martingale_freeze (h.mart i) T
  bdd i t ω := h.bdd i _ ω
  cont i ω := (h.cont i ω).comp (continuous_id.min continuous_const)
  bracket i j := by
    have heq : ∀ t ω, Ab (fun i j u ω => trunc T (fun v => a i j v ω) u) i j t ω =
        Ab a i j (min t T) ω := fun t ω => by
      unfold Ab
      exact integral_trunc T (h.a_meas i j ω) h.K_nonneg (fun u => h.a_bdd i j u ω) t
    simp only [heq]
    exact martingale_freeze (h.bracket i j) T
  a_bdd i j u ω := abs_trunc_le T h.K_nonneg (fun v => h.a_bdd i j v ω) u
  a_nonneg i u ω := by
    show 0 ≤ trunc T _ u
    unfold trunc; split_ifs
    · exact h.a_nonneg i u ω
    · exact le_rfl
  a_meas i j ω := measurable_trunc T (h.a_meas i j ω)
  b_bdd i u ω := abs_trunc_le T h.K_nonneg (fun v => h.b_bdd i v ω) u
  b_meas i ω := measurable_trunc T (h.b_meas i ω)
  eq t ω := by
    rw [h.eq (min t T) ω]
    congr 1
    funext i
    unfold Dv
    rw [integral_trunc T (h.b_meas i ω) h.K_nonneg (fun u => h.b_bdd i u ω) t]
  adapted t := (h.adapted (min t T)).mono (𝓕.mono (min_le_left _ _))

end ItoData

end IGBlueprint.Lib.Semimart
