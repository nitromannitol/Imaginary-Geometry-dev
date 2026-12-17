import IGBlueprint.Lib.SemimartItoE
import IGBlueprint.Lib.SemimartBrD
import InteractingSLE.Stochastic.Martingale.OptionalSampling
import QuantumZipper.Proofs.ItoLite.OptionalStopping

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! # Stopping and freezing for the Itô family

* `martingale_stop`: a martingale with continuous paths stopped at an `ℝ≥0`-valued stopping time
  is a martingale (no boundedness; Leo's right-continuous optional stopping).
* `martingale_freeze_cont`: the deterministic freeze `t ↦ N_{t ∧ T}`.
* `isStoppingTime_exit`: the (capped) exit time of a closed set by a continuous adapted process.
* `ItoData.stop`: `ItoData` stopped at a stopping time `τ`, with drift and bracket densities cut
  off at `τ`; in particular at exit times of closed sets and at deterministic horizons
  (`ItoData.freezeCont`).
* `ItoData.martingale_itoProc_stop`, `ItoData.martingale_bracket_stop`: the Itô process and the
  bracket martingale of `F(X)`, stopped (for example at an exit time), are martingales. -/

namespace IGBlueprint.Lib.Semimart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Optional stopping** for a martingale with continuous paths, at an `ℝ≥0`-valued stopping
time. -/
theorem martingale_stop {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
    (hc : ∀ ω, Continuous fun t => N t ω) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    Martingale (fun t ω => N (min t (τ ω)) ω) 𝓕 P := by
  have h := InteractingSLE.Martingale.stoppedProcess_of_rightContinuous hN
    (fun ω t => (hc ω).continuousAt.continuousWithinAt) hτ
  have e : stoppedProcess N (fun ω => (τ ω : WithTop ℝ≥0)) = fun t ω => N (min t (τ ω)) ω := by
    ext t ω
    simp only [stoppedProcess, ← WithTop.coe_min]
    rfl
  rwa [e] at h

/-- **The deterministic freeze** `t ↦ N_{t ∧ T}`. -/
theorem martingale_freeze_cont {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
    (hc : ∀ ω, Continuous fun t => N t ω) (T : ℝ≥0) :
    Martingale (fun t ω => N (min t T) ω) 𝓕 P :=
  martingale_stop (τ := fun _ => T) hN hc (isStoppingTime_const 𝓕 T)

/-- **Exit times of closed sets** (capped at `T`) by continuous adapted processes are stopping
times. -/
theorem isStoppingTime_exit {β : Type*} [PseudoMetricSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {U : ℝ≥0 → Ω → β} (hU : Adapted 𝓕 U)
    (hc : ∀ ω, Continuous (U · ω)) {K : Set β} (hK : IsClosed K) (T : ℝ≥0) :
    IsStoppingTime 𝓕 (fun ω => ((hittingBtwn U K 0 T ω : ℝ≥0) : WithTop ℝ≥0)) :=
  QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hU hc hK T

/-! ### Cutting a density at a time -/

/-- The density cut off at `c`. -/
def cut (c : ℝ) (β : ℝ → ℝ) (u : ℝ) : ℝ := if u < c then β u else 0

theorem measurable_cut {c : ℝ} {β : ℝ → ℝ} (hβ : Measurable β) : Measurable (cut c β) :=
  Measurable.ite measurableSet_Iio hβ measurable_const

theorem abs_cut_le {c : ℝ} {β : ℝ → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u, |β u| ≤ K) (u : ℝ) :
    |cut c β u| ≤ K := by
  unfold cut; split_ifs
  · exact hK u
  · simpa using hK0

theorem ae_ne_volume (c : ℝ) : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ c := by
  rw [ae_iff]; simp

/-- `∫₀ᵗ β 1_{u<c} = ∫₀^{t∧c} β` for `t, c ≥ 0`. -/
theorem integral_cut {c : ℝ} {β : ℝ → ℝ} (hβ : Measurable β) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u, |β u| ≤ K) {t : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    ∫ u in (0 : ℝ)..t, cut c β u = ∫ u in (0 : ℝ)..min t c, β u := by
  have hI : ∀ p q : ℝ, IntervalIntegrable (cut c β) volume p q := fun p q =>
    intervalIntegrable_of_bdd (measurable_cut hβ) (abs_cut_le hK0 hK) p q
  have hm0 : 0 ≤ min t c := le_min ht hc
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (min t c)) (hI (min t c) t)]
  have h2 : ∫ u in (min t c)..t, cut c β u = 0 := by
    rcases le_total t c with htc | hct
    · rw [min_eq_left htc, intervalIntegral.integral_same]
    · rw [min_eq_right hct]
      refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (ae_of_all _ fun u hu => ?_)).trans (by simp)
      rw [uIoc_of_le hct] at hu
      simp only [cut, if_neg (not_lt.2 hu.1.le)]
  rw [h2, add_zero]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_volume c] with u hu hmem
  rw [uIoc_of_le hm0] at hmem
  have : u < c := lt_of_le_of_ne (hmem.2.trans (min_le_right _ _)) hu
  simp only [cut, if_pos this]

/-! ### Stopped Itô data -/

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

theorem continuous_Ab (i j : ι) (ω : Ω) : Continuous fun t : ℝ≥0 => Ab a i j t ω := by
  have hc : Continuous fun r : ℝ => ∫ u in (0 : ℝ)..r, a i j u ω :=
    intervalIntegral.continuous_primitive
      (fun p q => intervalIntegrable_of_bdd (h.a_meas i j ω) (fun u => h.a_bdd i j u ω) p q) 0
  exact hc.comp NNReal.continuous_coe

theorem Ab_cut (i j : ι) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    Ab (fun i j u ω => cut (τ ω) (fun u => a i j u ω) u) i j t ω = Ab a i j (min t (τ ω)) ω := by
  simp only [Ab, NNReal.coe_min]
  exact integral_cut (h.a_meas i j ω) h.K_nonneg (fun u => h.a_bdd i j u ω) t.coe_nonneg
    (τ ω).coe_nonneg

theorem Dv_cut (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    Dv (fun i u ω => cut (τ ω) (fun u => b i u ω) u) t ω = Dv b (min t (τ ω)) ω := by
  funext i
  simp only [Dv, NNReal.coe_min]
  exact integral_cut (h.b_meas i ω) h.K_nonneg (fun u => h.b_bdd i u ω) t.coe_nonneg
    (τ ω).coe_nonneg

/-- **Itô data stopped at a stopping time.** -/
theorem stop {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    ItoData P 𝓕 (fun t ω => X (min t (τ ω)) ω) (fun i t ω => M i (min t (τ ω)) ω)
      (fun i u ω => cut (τ ω) (fun u => b i u ω) u)
      (fun i j u ω => cut (τ ω) (fun u => a i j u ω) u) K := by
  refine ⟨h.K_nonneg, fun i => martingale_stop (h.mart i) (h.cont i) hτ,
    fun i t ω => h.bdd i _ ω,
    fun i ω => (h.cont i ω).comp (continuous_id.min continuous_const), fun i j => ?_,
    fun i j u ω => abs_cut_le h.K_nonneg (fun u => h.a_bdd i j u ω) u, fun i u ω => ?_,
    fun i j ω => measurable_cut (h.a_meas i j ω),
    fun i u ω => abs_cut_le h.K_nonneg (fun u => h.b_bdd i u ω) u,
    fun i ω => measurable_cut (h.b_meas i ω), fun t ω => ?_, ?_⟩
  · have hc : ∀ ω, Continuous fun t => M i t ω * M j t ω - Ab a i j t ω := fun ω =>
      ((h.cont i ω).mul (h.cont j ω)).sub (h.continuous_Ab i j ω)
    have hm := martingale_stop (h.bracket i j) hc hτ
    have e : (fun t ω => M i (min t (τ ω)) ω * M j (min t (τ ω)) ω -
        Ab (fun i j u ω => cut (τ ω) (fun u => a i j u ω) u) i j t ω) =
        fun t ω => M i (min t (τ ω)) ω * M j (min t (τ ω)) ω - Ab a i j (min t (τ ω)) ω := by
      funext t ω; rw [h.Ab_cut]
    rw [e]; exact hm
  · unfold cut; split_ifs
    · exact h.a_nonneg i u ω
    · exact le_rfl
  · rw [h.Dv_cut, h.eq]
    rfl
  · have hs := StronglyAdapted.stoppedProcess h.adapted (fun ω => h.continuous_X ω) hτ
    have e : stoppedProcess X (fun ω => (τ ω : WithTop ℝ≥0)) = fun t ω => X (min t (τ ω)) ω := by
      ext t ω
      simp only [stoppedProcess, ← WithTop.coe_min]
      rfl
    rwa [e] at hs

/-- **The deterministic freeze** of Itô data at a horizon `T`. -/
theorem freezeCont (T : ℝ≥0) :
    ItoData P 𝓕 (fun t ω => X (min t T) ω) (fun i t ω => M i (min t T) ω)
      (fun i u ω => cut T (fun u => b i u ω) u) (fun i j u ω => cut T (fun u => a i j u ω) u) K :=
  h.stop (τ := fun _ => T) (isStoppingTime_const 𝓕 T)

theorem continuous_genInt {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) (ω : Ω) :
    Continuous fun t : ℝ≥0 => genInt F X b a 0 t ω := by
  have hc : Continuous fun r : ℝ => ∫ u in (0 : ℝ)..r,
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω) :=
    intervalIntegral.continuous_primitive
      (fun p q => h.intervalIntegrable_itoGen hF hC hD1 hD2 ω p q) 0
  refine (hc.comp NNReal.continuous_coe).congr fun t => ?_
  simp only [Function.comp, genInt, NNReal.coe_zero]

/-- **The Itô process of `F(X)` stopped at a stopping time is a martingale.** -/
theorem martingale_itoProc_stop {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, |F x| ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    Martingale (fun t ω => itoProc F X b a (min t (τ ω)) ω) 𝓕 P :=
  martingale_stop (h.martingale_itoProc hF hC hF0 hD1 hD2 hLip)
    (fun ω => (hF.continuous.comp (h.continuous_X ω)).sub (h.continuous_genInt hF hC hD1 hD2 ω))
    hτ

theorem continuous_brInt {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    {C : ℝ} (hC : 0 ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C)
    (ω : Ω) : Continuous fun t : ℝ≥0 => brInt F G X a 0 t ω := by
  have hm : Measurable fun u : ℝ => brGen F G (X u.toNNReal ω) (fun i j => a i j u ω) := by
    unfold brGen
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (h.a_meas i j ω).mul ((((continuous_D1 hF i).comp (h.continuous_X_real ω)).mul
        ((continuous_D1 hG j).comp (h.continuous_X_real ω))).measurable)
  have hb : ∀ u : ℝ, |brGen F G (X u.toNNReal ω) (fun i j => a i j u ω)| ≤
      (Fintype.card ι : ℝ) ^ 2 * (K * (C * C)) := fun u =>
    abs_brGen_le hC h.K_nonneg hD1 hD1' _ _ fun i j => h.a_bdd i j u ω
  have hc : Continuous fun r : ℝ => ∫ u in (0 : ℝ)..r,
      brGen F G (X u.toNNReal ω) (fun i j => a i j u ω) :=
    intervalIntegral.continuous_primitive (fun p q => intervalIntegrable_of_bdd hm hb p q) 0
  refine (hc.comp NNReal.continuous_coe).congr fun t => ?_
  simp only [Function.comp, brInt, NNReal.coe_zero]

/-- **The bracket martingale of `F(X)` and `G(X)`, stopped at a stopping time.** -/
theorem martingale_bracket_stop {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (hG : ContDiff ℝ 3 G) {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ x, |F x| ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hG0 : ∀ x, |G x| ≤ C)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hD2' : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C)
    (hLip' : ∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    Martingale (fun t ω => itoProc F X b a (min t (τ ω)) ω * itoProc G X b a (min t (τ ω)) ω -
      brInt F G X a 0 (min t (τ ω)) ω) 𝓕 P := by
  have hcF : ∀ ω, Continuous fun t => itoProc F X b a t ω := fun ω =>
    (hF.continuous.comp (h.continuous_X ω)).sub (h.continuous_genInt hF hC hD1 hD2 ω)
  have hcG : ∀ ω, Continuous fun t => itoProc G X b a t ω := fun ω =>
    (hG.continuous.comp (h.continuous_X ω)).sub (h.continuous_genInt hG hC hD1' hD2' ω)
  exact martingale_stop (N := fun t ω => itoProc F X b a t ω * itoProc G X b a t ω -
      brInt F G X a 0 t ω)
    (h.martingale_bracket hF hG hC hF0 hD1 hD2 hLip hG0 hD1' hD2' hLip')
    (fun ω => ((hcF ω).mul (hcG ω)).sub (h.continuous_brInt hF hG hC hD1 hD1' ω)) hτ

end ItoData

end IGBlueprint.Lib.Semimart
