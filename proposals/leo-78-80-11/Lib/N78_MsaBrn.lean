import IGBlueprint.Lib.N78_MseOrt
import IGBlueprint.Lib.N78_MseLev

/-!
# Node 78.1, the Markov step: exits of a Brownian path through a part of the boundary

`trap_prob`: `f` is harmonic on a bounded open set `V` with values in `[0, 1]`. A Brownian path which starts on an event `G` of the time `0` in a point of
`V` where `f ≤ α` leaves `V` in a point where `f` tends to `1` with probability at most `α`. The start need not be a fixed point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_mem_closure mem_of_lt_exitTime isStoppingTime_exitTime planarGen
  exists_cutoff_harmonic exists_bounds_of_hasCompactSupport martingale_min_const)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ}

/-- **The stopped martingale** of a function which is harmonic on the closure of `B`. -/
theorem stop_mart (hZ : IsPlanarBrownian 𝓕 Z W) {F : ℂ → ℝ} (hF : ContDiff ℝ 3 F) (hFc : HasCompactSupport F) {B : Set ℂ} (oB : IsOpen B)
    (hg : ∀ x ∈ closure B, planarGen F x = 0) (T : ℝ≥0) :
    ∃ S : ℝ≥0 → Ω → ℝ, Martingale S 𝓕 W ∧ (∀ ω, S 0 ω = F (Z 0 ω)) ∧ ∀ ω, S T ω = F (Z (min (exitTime B (Z · ω)) (T : ℝ≥0∞)).toNNReal ω) := by
  have hP := hZ.isProbabilityMeasure
  obtain ⟨C, K, hD, hb⟩ := exists_bounds_of_hasCompactSupport hF hFc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hD 0).1
  have hgc := InteractingSLE.PlanarBM.continuous_planarGen hF
  have hgb : ∀ y, |planarGen F y| ≤ C := fun y => (InteractingSLE.PlanarBM.abs_planarGen_le F y).trans (hD y).2.1
  have hF0 : Integrable (fun ω => F (Z 0 ω)) W := Integrable.of_bound (hF.continuous.measurable.comp (hZ.measurable' 0)).aestronglyMeasurable K
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  have hM : Martingale (dyn F Z) 𝓕 W := hZ.martingale_dynkin hF hD hF0
  have hMc : ∀ ω, Continuous fun t => dyn F Z t ω := fun ω => (hF.continuous.comp (hZ.continuous ω)).sub
    ((intervalIntegral.continuous_primitive (fun _ _ => (hgc.comp ((hZ.continuous ω).comp continuous_real_toNNReal)).intervalIntegrable _ _) 0).comp
      NNReal.continuous_coe)
  have hMb : ∀ t ≤ T, ∀ ω, |dyn F Z t ω| ≤ K + C * T := fun t ht ω => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := C) (f := fun r => planarGen F (Z r.toNNReal ω))
      (fun r _ => by rw [Real.norm_eq_abs]; exact hgb _)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg, Real.norm_eq_abs] at h1
    have h2 : C * t ≤ C * T := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hC0
    refine (abs_sub _ _).trans ?_
    linarith [hb (Z t ω)]
  have hN := martingale_min_const hM T
  have hNc : ∀ ω, Continuous fun t => dyn F Z (min t T) ω := fun ω => (hMc ω).comp (continuous_id.min continuous_const)
  have hNb : ∀ t ω, |dyn F Z (min t T) ω| ≤ K + C * T := fun t ω => hMb _ (min_le_right _ _) ω
  have hτ : IsStoppingTime 𝓕 fun ω => exitTime B (Z · ω) := isStoppingTime_exitTime hZ.measurable hZ.continuous oB
  let b : Ω → ℝ≥0 := fun ω => (min (exitTime B (Z · ω)) (T : ℝ≥0∞)).toNNReal
  have cb : ∀ ω, ((b ω : ℝ≥0) : ℝ≥0∞) = min (exitTime B (Z · ω)) (T : ℝ≥0∞) := fun ω =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hbT : ∀ ω, b ω ≤ T := fun ω => ENNReal.coe_le_coe.1 (by rw [cb]; exact min_le_right _ _)
  have hbs : IsStoppingTime 𝓕 fun ω => ((b ω : ℝ≥0) : WithTop ℝ≥0) := by
    have e : (fun ω => ((b ω : ℝ≥0) : WithTop ℝ≥0)) = fun ω => min (exitTime B (Z · ω)) (T : ℝ≥0∞) := funext cb
    rw [e]; exact hτ.min_const T
  have eS : ∀ t ω, min (min t (b ω)) T = min t (b ω) := fun t ω => min_eq_left ((min_le_right _ _).trans (hbT ω))
  have hd : ∀ t ω, dyn F Z (min t (b ω)) ω = F (Z (min t (b ω)) ω) := fun t ω =>
    dyn_eq hZ hF hg ((ENNReal.coe_le_coe.2 (min_le_right _ _)).trans (by rw [cb]; exact min_le_left _ _))
  refine ⟨fun t ω => dyn F Z (min (min t (b ω)) T) ω, QuantumZipper.ItoLite.martingale_stopped_of_continuous hN hNc hNb hbs, fun ω => ?_, fun ω => ?_⟩
  · show dyn F Z (min (min 0 (b ω)) T) ω = _
    rw [eS, hd, min_eq_left (zero_le)]
  · show dyn F Z (min (min T (b ω)) T) ω = _
    rw [eS, hd, min_eq_right (hbT ω)]

/-- Up to the exit a path is in the closure. -/
theorem mem_closure_exit {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) {D : Set ℂ} (oD : IsOpen D) (h0 : γ 0 ∈ D) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ exitTime D γ) :
    γ t ∈ closure D := by
  rcases ht.lt_or_eq with h | h
  · exact subset_closure (mem_of_lt_exitTime h)
  · have h1 := exitPoint_mem_closure oD hγ h0 (by rw [← h]; exact ENNReal.coe_ne_top)
    unfold exitPoint at h1
    rwa [← h, ENNReal.toNNReal_coe] at h1

/-- **Exits through a part of the boundary.** -/
theorem trap_prob (hZ : IsPlanarBrownian 𝓕 Z W) {V : Set ℂ} (oV : IsOpen V) (hV : V ⊆ H) {f : ℂ → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f V)
    (hf0 : ∀ w ∈ V, 0 ≤ f w) {G : Set Ω} (hG : MeasurableSet[𝓕 0] G) {α : ℝ} (hα : 0 ≤ α) (hGα : ∀ ω ∈ G, Z 0 ω ∈ V ∧ f (Z 0 ω) ≤ α) {E : Set Ω}
    (hEG : E ⊆ G) (hE : ∀ ω ∈ E, exitTime V (Z · ω) ≠ ⊤ ∧ Tendsto f (𝓝[V] (exitPoint V (Z · ω))) (𝓝 1)) : W E ≤ ENNReal.ofReal α * W G := by
  have hP := hZ.isProbabilityMeasure
  have cut := fun n : ℕ => exists_cutoff_harmonic (lev_bounded oV hV n).isCompact_closure (u := f) fun z hz => hf z (closure_lev oV hV n hz)
  choose F hF hFc hFf hFg using cut
  let D : ℕ → Set ℂ := fun n => lev V n
  let t : ℕ → Ω → ℝ≥0 := fun n ω => (min (exitTime (D n) (Z · ω)) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal
  let Gn : ℕ → Set Ω := fun n => G ∩ {ω | Z 0 ω ∈ D n}
  have mGn : ∀ n, MeasurableSet[𝓕 0] (Gn n) := fun n => hG.inter ((hZ.measurable 0) (lev_open V n).measurableSet)
  have mGn' : ∀ n, MeasurableSet (Gn n) := fun n => 𝓕.le 0 _ (mGn n)
  have ct : ∀ n ω, ((t n ω : ℝ≥0) : ℝ≥0∞) = min (exitTime (D n) (Z · ω)) ((n : ℝ≥0) : ℝ≥0∞) := fun n ω =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hcl : ∀ n, ∀ ω ∈ Gn n, Z (t n ω) ω ∈ closure (D n) := fun n ω h =>
    mem_closure_exit (hZ.continuous ω) (lev_open V n) h.2 (by rw [ct]; exact min_le_left _ _)
  let g : ℕ → Ω → ℝ := fun n => (Gn n).indicator fun ω => F n (Z (t n ω) ω)
  have mt : ∀ n, Measurable (t n) := fun n =>
    ((InteractingSLE.measurable_exitTime hZ.measurable' hZ.continuous (lev_open V n)).min measurable_const).ennreal_toNNReal
  have mF : ∀ n, Measurable fun ω => F n (Z (t n ω) ω) := fun n => (hF n).continuous.measurable.comp (hZ.measurable_comp_time (mt n))
  have mg : ∀ n, Measurable (g n) := fun n => (mF n).indicator (mGn' n)
  have hg0 : ∀ n ω, 0 ≤ g n ω := fun n ω => by
    refine indicator_nonneg (fun ω h => ?_) ω
    rw [hFf n _ (hcl n ω h)]
    exact hf0 _ (closure_lev oV hV n (hcl n ω h))
  have hint : ∀ n, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂W ≤ ENNReal.ofReal α * W G := fun n => by
    obtain ⟨C, K, -, hb⟩ := exists_bounds_of_hasCompactSupport (hF n) (hFc n)
    obtain ⟨S, hS, hS0, hST⟩ := stop_mart hZ (hF n) (hFc n) (lev_open V n) (hFg n) (n : ℝ≥0)
    have i1 : Integrable (g n) W := (Integrable.of_bound (mF n).aestronglyMeasurable K
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)).indicator (mGn' n)
    have e1 : ∫ ω, g n ω ∂W = ∫ ω in Gn n, F n (Z 0 ω) ∂W := by
      rw [integral_indicator (mGn' n)]
      have h1 := hS.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) (mGn n)
      simp only [hS0, hST] at h1
      exact h1.symm
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall (hg0 n)), e1]
    have i0 : IntegrableOn (fun ω => F n (Z 0 ω)) (Gn n) W := (Integrable.of_bound ((hF n).continuous.measurable.comp (hZ.measurable' 0)).aestronglyMeasurable K
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)).integrableOn
    have h2 : ∫ ω in Gn n, F n (Z 0 ω) ∂W ≤ ∫ ω in Gn n, α ∂W := by
      refine setIntegral_mono_on i0 (integrable_const _).integrableOn (mGn' n) fun ω h => ?_
      rw [hFf n _ (subset_closure h.2)]
      exact (hGα ω h.1).2
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm, ENNReal.ofReal_mul hα, ofReal_measureReal]
    exact mul_le_mul_right (measure_mono inter_subset_left) _
  have hE1 : ∀ ω ∈ E, 1 ≤ liminf (fun n => ENNReal.ofReal (g n ω)) atTop := fun ω h => by
    obtain ⟨hfin, hlim⟩ := hE ω h
    have hγ := hZ.continuous ω
    have h0 := (hGα ω (hEG h)).1
    have hex := (exit_tendsto (A := D) (fun n => lev_sub oV hV n) (fun A hA hAV => lev_compact oV hV hA hAV) hγ hfin).2
    have ev0 : ∀ᶠ n in atTop, Z 0 ω ∈ D n := (lev_compact oV hV isCompact_singleton (singleton_subset_iff.2 h0)).mono fun n hn => singleton_subset_iff.1 hn
    have hfn : ∀ n, exitTime (D n) (Z · ω) ≠ ⊤ := fun n => ne_top_of_le_ne_top hfin (exitTime_mono (lev_sub oV hV n))
    have hexV : Tendsto (fun n => exitPoint (D n) (Z · ω)) atTop (𝓝[V] (exitPoint V (Z · ω))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hex, ev0.mono fun n hn => ?_⟩
      exact closure_lev oV hV n (exitPoint_mem_closure (lev_open V n) hγ hn (hfn n))
    obtain ⟨N, hN⟩ := exists_nat_ge (exitTime V (Z · ω)).toNNReal
    have h1 : Tendsto (fun n => g n ω) atTop (𝓝 1) := by
      refine (hlim.comp hexV).congr' ?_
      filter_upwards [ev0, eventually_ge_atTop N] with n hn hnN
      have h2 : exitTime (D n) (Z · ω) ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
        refine (exitTime_mono (lev_sub oV hV n)).trans ?_
        rw [← ENNReal.coe_toNNReal hfin]
        exact ENNReal.coe_le_coe.2 (hN.trans (by exact_mod_cast hnN))
      have h3 : t n ω = (exitTime (D n) (Z · ω)).toNNReal := congrArg ENNReal.toNNReal (min_eq_left h2)
      have h4 : g n ω = F n (Z (t n ω) ω) := indicator_of_mem (show ω ∈ Gn n from ⟨hEG h, hn⟩) _
      rw [h4, h3]
      exact (hFf n _ (exitPoint_mem_closure (lev_open V n) hγ hn (hfn n))).symm
    have h5 := (ENNReal.continuous_ofReal.tendsto 1).comp h1
    rw [ENNReal.ofReal_one] at h5
    exact h5.liminf_eq.ge
  calc W E ≤ W {ω | 1 ≤ liminf (fun n => ENNReal.ofReal (g n ω)) atTop} := measure_mono hE1
    _ ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (g n ω)) atTop ∂W := by
      have := mul_meas_ge_le_lintegral (μ := W) (.liminf fun n => (mg n).ennreal_ofReal) 1
      rwa [one_mul] at this
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (g n ω) ∂W) atTop := lintegral_liminf_le fun n => (mg n).ennreal_ofReal
    _ ≤ ENNReal.ofReal α * W G := liminf_le_of_le (by isBoundedDefault) fun b hb => (hb.and (.of_forall hint)).exists.elim fun n h => h.1.trans h.2

end IGBlueprint.Lib.N78_Mse
