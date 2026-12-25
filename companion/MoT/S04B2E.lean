import MoT.S04B2C
import MoT.S04B2D

/-!
# B2, part E: the motion with drift `c > 0`, split at its minimum `-m`

`m` has the law of the maximum on `[0,∞)`; up to the minimum the path is the motion with drift `-c` stopped at `-m`; afterwards it is `-m + R^{v,c}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.S04B2

open S04L1 S04L2 QuantumZipper.Williams

theorem measurable_glue3 : Measurable fun p : ℝ × HalfPath × HalfPath => gl (hit p.1 p.2.1, p.2.1, p.2.2) := by
  have h : Measurable fun p : ℝ × HalfPath × HalfPath => (hit p.1 p.2.1, p.2) :=
    (measurable_hit2.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd
  exact continuous_gl.measurable.comp h

theorem measurable_inner (v c ε : ℝ) {F : HalfPath → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : ℝ × HalfPath => ∫⁻ r, F (gl (hit q.1 q.2, q.2, sb (ε, r))) ∂condPosFrom v c ε := by
  have := isProbabilityMeasure' v c ε
  have hs : Measurable fun r => sb (ε, r) := (continuous_sb.comp (Continuous.prodMk_right ε)).measurable
  have h1 : Measurable fun p : (ℝ × HalfPath) × HalfPath => (p.1.1, p.1.2, sb (ε, p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (hs.comp measurable_snd))
  have h : Measurable fun p : (ℝ × HalfPath) × HalfPath => F (gl (hit p.1.1 p.1.2, p.1.2, sb (ε, p.2))) :=
    hF.comp (measurable_glue3.comp h1)
  exact h.lintegral_prod_right'

theorem measurable_Gm (v c ε : ℝ) {F : HalfPath → ℝ≥0∞} (hF : Measurable F) : Measurable (Gm F v c ε) :=
  (measurable_inner v c ε hF).lintegral_prod_right'

theorem sb_zero (r : HalfPath) : sb (0, r) = r := by ext u; exact sub_zero _

/-- The grid point below `m`. -/
theorem tendsto_grid {m : ℝ} (hm : 0 ≤ m) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0)) :
    (∀ n, 0 ≤ (⌊m / e n⌋₊ : ℝ) * e n) ∧ (∀ n, (⌊m / e n⌋₊ : ℝ) * e n ≤ m) ∧ Tendsto (fun n => (⌊m / e n⌋₊ : ℝ) * e n) atTop (𝓝 m) := by
  have h1 : ∀ n, (⌊m / e n⌋₊ : ℝ) * e n ≤ m := fun n => (le_div_iff₀ (he n)).1 (Nat.floor_le (div_nonneg hm (he n).le))
  refine ⟨fun n => mul_nonneg (Nat.cast_nonneg _) (he n).le, h1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => m - e n) (by simpa using tendsto_const_nhds.sub he0) tendsto_const_nhds
    (fun n => ?_) h1
  have := (div_lt_iff₀ (he n)).1 (Nat.lt_floor_add_one (m / e n))
  show m - e n ≤ _
  linarith

/-- **The motion with drift `c > 0`, split at its minimum.** -/
theorem split_min {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    Lev.driftLaw v c 0 = (((maxInt v c).restrict (Ici 0)).prod ((Lev.driftLaw v (-c) 0).prod (Lev.condPosLaw v c))).map
      fun p => gl (hit p.1 p.2.1, p.2.1, p.2.2) := by
  have hfin : IsFiniteMeasure ((maxInt v c).restrict (Ici 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, maxInt_Ici hv hc]; exact ENNReal.ofReal_lt_top⟩
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun F => ?_
  have hF : Measurable fun w => (F w : ℝ≥0∞) := F.continuous.measurable.coe_nnreal_ennreal
  have hb : ∀ w, (F w : ℝ≥0∞) ≤ (nndist F 0 : ℝ≥0∞) := F_le F
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the inner integrals converge
  have h1 : ∀ m : ℝ, 0 ≤ m → ∀ w : HalfPath, w 0 = 0 → w ∈ Hits m →
      Tendsto (fun n => ∫⁻ r, F (gl (hit (⌊m / e n⌋₊ * e n) w, w, sb (e n, r))) ∂condPosFrom v c (e n)) atTop
        (𝓝 (∫⁻ r, F (gl (hit m w, w, r)) ∂Lev.condPosLaw v c)) := by
    intro m hm w h0 hw
    obtain ⟨a1, a2, a3⟩ := tendsto_grid hm he he0
    have hg : Continuous fun p : (ℝ≥0 × ℝ) × HalfPath => gl (p.1.1, w, sb (p.1.2, p.2)) :=
      continuous_gl.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_const.prodMk
        (continuous_sb.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
    have h := tendsto_second v c (F.compContinuous ⟨_, hg⟩) ((tendsto_hit a1 a2 a3 h0 hw).prodMk_nhds he0) he0
    rw [condPosFrom_zero hv.le] at h
    simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, sb_zero] using h
  have hin : ∀ (n : ℕ) (m : ℝ) (w : HalfPath),
      ∫⁻ r, F (gl (hit m w, w, sb (e n, r))) ∂condPosFrom v c (e n) ≤ (nndist F 0 : ℝ≥0∞) := by
    intro n m w
    have := isProbabilityMeasure' v c (e n)
    refine (lintegral_mono fun r => hb _).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  -- the integrals over the first part
  have h2 : ∀ m : ℝ, 0 ≤ m → Tendsto (fun n => Gm (fun w => F w) v c (e n) (⌊m / e n⌋₊ * e n)) atTop
      (𝓝 (∫⁻ w, ∫⁻ r, F (gl (hit m w, w, r)) ∂Lev.condPosLaw v c ∂Lev.driftLaw v (-c) 0)) := by
    intro m hm
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist F 0 : ℝ≥0∞))
      (fun n => (measurable_inner v c (e n) hF).comp measurable_prodMk_left) (fun n => ae_of_all _ fun w => hin n _ w) ?_ ?_
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_ne_top
    · filter_upwards [ae_drift_zero v (-c), ae_hits hv hc.le hm] with w h0 hw using h1 m hm w h0 hw
  have h3 : Tendsto (fun n => ∫⁻ m in Ici 0, Gm (fun w => F w) v c (e n) (⌊m / e n⌋₊ * e n) ∂maxInt v c) atTop
      (𝓝 (∫⁻ m in Ici 0, ∫⁻ w, ∫⁻ r, F (gl (hit m w, w, r)) ∂Lev.condPosLaw v c ∂Lev.driftLaw v (-c) 0 ∂maxInt v c)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist F 0 : ℝ≥0∞)) (fun n => ?_) (fun n => ae_of_all _ fun m => ?_) ?_ ?_
    · have hfl : Measurable fun m : ℝ => (⌊m / e n⌋₊ : ℝ) * e n :=
        (measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.div_const _))).mul_const _
      exact (measurable_Gm v c (e n) hF).comp hfl
    · refine (lintegral_mono fun w => hin n _ w).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with m hm using h2 m hm
  have h4 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => lintegral_grid hv hc (he n) hF) h3
  have hG : Measurable fun p : ℝ × HalfPath × HalfPath => (F (gl (hit p.1 p.2.1, p.2.1, p.2.2)) : ℝ≥0∞) := hF.comp measurable_glue3
  rw [lintegral_map hF measurable_glue3, lintegral_prod _ hG.aemeasurable, h4]
  refine lintegral_congr fun m => ?_
  exact (lintegral_prod _ (hG.comp measurable_prodMk_left).aemeasurable).symm

end MoT.S04B2
