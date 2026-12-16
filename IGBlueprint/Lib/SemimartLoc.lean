import IGBlueprint.Lib.SemimartItoE
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Itô's formula for smooth functions without global bounds

`ItoData` processes are bounded on `[0, t]` (`‖X_u‖ ≤ K + K u`), so a smooth `F` can be cut off
by a bump equal to one on the ball they reach: the cut-off function has compact support, hence
all the global bounds that `integral_mul_ito_eq_zero` asks for, and it has the same value and
the same first two derivatives along the path. -/

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth compactly supported function satisfies the bounds of the Itô formula. -/
theorem exists_bounds_of_hasCompactSupport {G : E → ℝ} (hG : ContDiff ℝ 3 G)
    (hc : HasCompactSupport G) :
    ∃ C, 0 ≤ C ∧ (∀ x, |G x| ≤ C) ∧ (∀ x, ‖fderiv ℝ G x‖ ≤ C) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C) ∧
      (∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖) := by
  obtain ⟨C0, h0⟩ := hc.exists_bound_of_continuous hG.continuous
  obtain ⟨C1, h1⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hG.continuous_fderiv (by decide))
  obtain ⟨C2, h2'⟩ := (hc.iteratedFDeriv 2).exists_bound_of_continuous
    (hG.continuous_iteratedFDeriv (by decide))
  have h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C2 := fun x => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ G), norm_iteratedFDeriv_fderiv]
    exact h2' x
  have hG2 : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 G) := hG.iteratedFDeriv_right (le_of_eq rfl)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    (hc.iteratedFDeriv 2) hG2 (by decide)
  refine ⟨max (max C0 C1) (max C2 L), le_max_of_le_right (le_max_of_le_right L.2), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← Real.norm_eq_abs]
    exact (h0 x).trans (le_max_of_le_left (le_max_left _ _))
  · exact fun x => (h1 x).trans (le_max_of_le_left (le_max_right _ _))
  · exact fun x => (h2 x).trans (le_max_of_le_right (le_max_left _ _))
  · intro x y
    have := hL.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
      (norm_nonneg _))

end Bounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

theorem Dv_zero (ω : Ω) : Dv b 0 ω = 0 := by
  funext i; simp [Dv]

theorem norm_X_le (t : ℝ≥0) (ω : Ω) : ‖X t ω‖ ≤ K + K * t := by
  rw [h.eq t ω]
  have h1 : ‖Mv M t ω‖ ≤ K := (pi_norm_le_iff_of_nonneg h.K_nonneg).2 fun i => by
    rw [Real.norm_eq_abs]; exact h.bdd i t ω
  have h2 : ‖Dv b t ω‖ ≤ K * t := by
    have := h.norm_Dv_sub_le (bot_le : (0 : ℝ≥0) ≤ t) ω
    rw [show (⊥ : ℝ≥0) = 0 from rfl, h.Dv_zero ω, sub_zero] at this
    simpa using this
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem norm_X_le_of_le {u t : ℝ≥0} (hu : u ≤ t) (ω : Ω) : ‖X u ω‖ ≤ K + K * t :=
  (h.norm_X_le u ω).trans (by gcongr; exact h.K_nonneg)

omit h in
/-- Two functions agreeing near a point have the same generator there. -/
theorem itoGen_congr {F G : (ι → ℝ) → ℝ} {x : ι → ℝ} (hx : G =ᶠ[𝓝 x] F) (β : ι → ℝ)
    (α : ι → ι → ℝ) : itoGen G x β α = itoGen F x β α := by
  have e1 : fderiv ℝ G x = fderiv ℝ F x := hx.fderiv_eq
  have e2 : fderiv ℝ (fderiv ℝ G) x = fderiv ℝ (fderiv ℝ F) x := hx.fderiv.fderiv_eq
  simp only [itoGen, D2, e1, e2]

omit h in
/-- A smooth function agrees, near the closed ball of radius `R`, with a smooth compactly
supported one. -/
theorem exists_cutoff {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {R : ℝ} (hR : 0 ≤ R) :
    ∃ G : (ι → ℝ) → ℝ, ContDiff ℝ 3 G ∧ HasCompactSupport G ∧
      ∀ x : ι → ℝ, ‖x‖ ≤ R → G =ᶠ[𝓝 x] F := by
  let χ : ContDiffBump (0 : ι → ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  refine ⟨fun x => χ x * F x, χ.contDiff.mul hF, χ.hasCompactSupport.mul_right, ?_⟩
  intro x hx
  have hmem : x ∈ ball (0 : ι → ℝ) χ.rIn := by
    rw [mem_ball, dist_zero_right]; show ‖x‖ < R + 1; linarith
  filter_upwards [χ.eventuallyEq_one_of_mem_ball hmem] with y hy
  simp only [hy, Pi.one_apply, one_mul]

/-- **Itô's formula for a smooth function**, with no global bounds on `F`. -/
theorem integral_mul_ito_eq_zero_smooth {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    {s t : ℝ≥0} (hst : s ≤ t) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 s] ξ)
    (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * (F (X t ω) - F (X s ω) - ∫ u in (s : ℝ)..t,
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) ∂P = 0 := by
  have hR : 0 ≤ K + K * t := add_nonneg h.K_nonneg (mul_nonneg h.K_nonneg t.2)
  obtain ⟨G, hG, hGc, hGF⟩ := exists_cutoff hF hR
  obtain ⟨C, hC, h0, h1, h2, hL⟩ := exists_bounds_of_hasCompactSupport hG hGc
  have key := h.integral_mul_ito_eq_zero hG hC h0 h1 h2 hL hst hξ hξb
  have hpt : ∀ ω, (F (X t ω) - F (X s ω) - ∫ u in (s : ℝ)..t,
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) =
      (G (X t ω) - G (X s ω) - ∫ u in (s : ℝ)..t,
      itoGen G (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) := by
    intro ω
    have ht := (hGF _ (h.norm_X_le_of_le le_rfl ω)).eq_of_nhds
    have hs := (hGF _ (h.norm_X_le_of_le hst ω)).eq_of_nhds
    rw [ht, hs]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hu
    have hut : u.toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
    exact (itoGen_congr (hGF _ (h.norm_X_le_of_le hut ω)) _ _).symm
  simp_rw [hpt]
  exact key

end ItoData

end IGBlueprint.Lib.Semimart
