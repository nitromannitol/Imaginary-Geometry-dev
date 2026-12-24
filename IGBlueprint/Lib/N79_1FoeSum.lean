import IGBlueprint.Lib.N2_2Ito3
import IGBlueprint.Lib.N2_2Act
import IGBlueprint.Lib.N21_1SealedSum

/-!
# Node 79.1, `MeanMoveStep`: the sums against a drift, and limits in the mean square

* `sum_drift`: the predictable sums of `p` against an increment which is `∫ θ` up to `T` tend to `∫_0^T p θ`.
* `l2_of_cauchy`: a Cauchy sequence in the mean square which converges almost everywhere converges in the mean square to its limit.
* `pair_lim`: then the pairings with a square integrable function converge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Foe

open IGBlueprint IGBlueprint.Lib.N2_2Avg IGBlueprint.Lib.N2_2Ito

theorem pair_lim {X : Type*} [MeasurableSpace X] {ν : Measure X} {a : ℕ → X → ℝ} {θ g : X → ℝ} (ha : ∀ n, MemLp (a n) 2 ν)
    (hθ : MemLp θ 2 ν) (hg : MemLp g 2 ν) (h : Tendsto (fun n => ∫ x, (a n x - θ x) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x * g x ∂ν) atTop (𝓝 (∫ x, θ x * g x ∂ν)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun n => Real.sqrt (∫ x, (a n x - θ x) ^ 2 ∂ν) * Real.sqrt (∫ x, g x ^ 2 ∂ν)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at this
    simpa using this.mul_const (Real.sqrt (∫ x, g x ^ 2 ∂ν))
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1
  have i1 : Integrable (fun x => a n x * g x) ν := (ha n).integrable_mul hg
  have i2 : Integrable (fun x => θ x * g x) ν := hθ.integrable_mul hg
  rw [Real.dist_eq, ← integral_sub i1 i2]
  have e : ∫ x, (a n x * g x - θ x * g x) ∂ν = ∫ x, (a n x - θ x) * g x ∂ν := integral_congr_ae (ae_of_all _ fun x => (sub_mul _ _ _).symm)
  rw [e]
  exact IGBlueprint.Lib.N2_2Ito.abs_integral_mul_le ((ha n).sub hθ) hg

theorem ofReal_sq {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2) ∂ν = ENNReal.ofReal (∫ x, (f x - g x) ^ 2 ∂ν) := by
  have h : Integrable (fun x => (f x - g x) ^ 2) ν := (hf.sub hg).integrable_sq
  exact (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => sq_nonneg _)).symm

theorem l2_of_cauchy {X : Type*} [MeasurableSpace X] {ν : Measure X} {a : ℕ → X → ℝ} {θ : X → ℝ} (ha : ∀ n, MemLp (a n) 2 ν)
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∫ x, (a n x - a m x) ^ 2 ∂ν ≤ ε) (hl : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 (θ x))) :
    MemLp θ 2 ν ∧ Tendsto (fun n => ∫ x, (a n x - θ x) ^ 2 ∂ν) atTop (𝓝 0) := by
  have hθm : AEStronglyMeasurable θ ν := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (ha n).1) hl
  have key : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∫⁻ x, ENNReal.ofReal ((a n x - θ x) ^ 2) ∂ν ≤ ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : ∫⁻ x, ENNReal.ofReal ((a n x - θ x) ^ 2) ∂ν ≤ liminf (fun m => ∫⁻ x, ENNReal.ofReal ((a n x - a m x) ^ 2) ∂ν) atTop := by
      refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun m => (((ha n).1.sub (ha m).1).aemeasurable.pow_const 2).ennreal_ofReal)
      filter_upwards [hl] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.sub hx).pow 2)).liminf_eq.ge
    refine h1.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [ofReal_sq (ha n) (ha m)]
    exact ENNReal.ofReal_le_ofReal (hN n hn m hm)
  have hmem : ∀ n, ∫⁻ x, ENNReal.ofReal ((a n x - θ x) ^ 2) ∂ν ≠ ⊤ → MemLp (fun x => a n x - θ x) 2 ν := fun n h => by
    refine (memLp_two_iff_integrable_sq ((ha n).1.sub hθm)).2 ⟨((ha n).1.sub hθm).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact lt_top_iff_ne_top.2 h
  have hθ : MemLp θ 2 ν := by
    obtain ⟨N, hN⟩ := key 1 one_pos
    have h1 := (ha N).sub (hmem N (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN N le_rfl)))
    refine h1.ae_eq (ae_of_all _ fun x => ?_)
    simp
  refine ⟨hθ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := key (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [ofReal_sq (ha n) hθ,
    ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  exact h1.trans_lt (half_lt_self hε)

/-- **The sums against a drift.** -/
theorem sum_drift {T : ℝ≥0} {p θ : ℝ → ℝ} (hp : MemLp p 2 (volume.restrict (Ioc 0 (T : ℝ)))) (hθ : MemLp θ 2 (volume.restrict (Ioc 0 (T : ℝ))))
    {E : ℝ≥0 → ℝ} (hE : ∀ t ≤ T, E t = ∫ u in (0 : ℝ)..t, θ u) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range ((n + 1) ^ 2), ((∫ u in (((i - 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹)..((i : ℝ) * ((n : ℝ) + 1)⁻¹), p u) / ((n : ℝ) + 1)⁻¹) *
        (E (min T (((i + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) - E (min T ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal))) atTop
      (𝓝 (∫ u in (0 : ℝ)..T, p u * θ u)) := by
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hsub : Ioc 0 (T : ℝ) ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have ext : ∀ {f : ℝ → ℝ}, MemLp f 2 (volume.restrict (Ioc 0 (T : ℝ))) → MemLp ((Ioc 0 (T : ℝ)).indicator f) 2 (volume.restrict (Ioi 0)) := fun {f} hf => by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub]
    exact hf
  set P := (Ioc 0 (T : ℝ)).indicator p with hP
  set Θ := (Ioc 0 (T : ℝ)).indicator θ with hΘ
  have hP2 : MemLp P 2 (volume.restrict (Ioi 0)) := ext hp
  have hΘ2 : MemLp Θ 2 (volume.restrict (Ioi 0)) := ext hθ
  have hst : ∀ n, MemLp (stepF n P) 2 (volume.restrict (Ioi 0)) := fun n =>
    (memLp_two_iff_integrable_sq (measurable_stepF n P).aestronglyMeasurable).2 (integrable_stepF_sq n P).integrableOn
  have hlim := pair_lim hst hP2 hΘ2 (tendsto_stepF hP2)
  have e1 : ∫ u in Ioi 0, P u * Θ u = ∫ u in (0 : ℝ)..T, p u * θ u := by
    rw [intervalIntegral.integral_of_le hT0, ← inter_eq_left.2 hsub, ← Measure.restrict_restrict measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Ioc 0 (T : ℝ) <;> simp [hP, hΘ, hu]
  rw [e1] at hlim
  refine hlim.congr fun n => ?_
  -- the value on one block
  have hΘi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable Θ volume a b := fun a b ha hab => intervalIntegrable_of_memLp hΘ2 ha hab
  have hEΘ : ∀ x : ℝ, 0 ≤ x → E (min T x.toNNReal) = ∫ u in (0 : ℝ)..x, Θ u := fun x hx => by
    rw [hE _ (min_le_left _ _), NNReal.coe_min, Real.coe_toNNReal _ hx, intervalIntegral.integral_of_le (le_min hT0 hx), intervalIntegral.integral_of_le hx, hΘ,
      setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, sup_idem, inf_comm]
  have hblk : ∀ i, ∫ u in blk n i, Θ u = E (min T (((i + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) - E (min T ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) := fun i => by
    have h0 := grid_nonneg n i
    have h1 : grid n i ≤ grid n (i + 1) := grid_mono n (Nat.le_succ i)
    have e2 := hEΘ (grid n i) h0
    have e3 := hEΘ (grid n (i + 1)) (h0.trans h1)
    change E (min T ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) = _ at e2
    change E (min T (((i + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) = _ at e3
    rw [e2, e3, intervalIntegral.integral_interval_sub_left (hΘi _ _ le_rfl (h0.trans h1)) (hΘi _ _ le_rfl h0), intervalIntegral.integral_of_le h1]
    rfl
  have e4 : ∫ u in Ioi 0, stepF n P u * Θ u = ∑ i ∈ Finset.range ((n + 1) ^ 2), avgB n P i * ∫ u in blk n i, Θ u := by
    have hb : ∀ i, blk n i ⊆ Ioi 0 := fun i u hu => lt_of_le_of_lt (grid_nonneg n i) hu.1
    have hbi : ∀ i, IntegrableOn Θ (blk n i) := fun i =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (grid_mono n (Nat.le_succ i))).1 (hΘi _ _ (grid_nonneg n i) (grid_mono n (Nat.le_succ i)))
    have e5 : ∀ u, stepF n P u * Θ u = ∑ i ∈ Finset.range ((n + 1) ^ 2), (blk n i).indicator (fun u => avgB n P i * Θ u) u := fun u => by
      rw [stepF, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hu : u ∈ blk n i
      · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Ioc (grid n i) (grid n (i + 1)) from hu)]
      · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ Ioc (grid n i) (grid n (i + 1)) from hu), zero_mul]
    simp_rw [e5]
    have i3 : ∀ i ∈ Finset.range ((n + 1) ^ 2), Integrable (fun u => (blk n i).indicator (fun u => avgB n P i * Θ u) u) (volume.restrict (Ioi 0)) :=
      fun i _ => ((integrable_indicator_iff measurableSet_Ioc).2 ((hbi i).const_mul (avgB n P i))).integrableOn
    rw [integral_finsetSum _ i3]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e6 : ∫ u in Ioi 0, (blk n i).indicator (fun u => avgB n P i * Θ u) u = ∫ u in Ioi 0 ∩ blk n i, avgB n P i * Θ u := setIntegral_indicator measurableSet_Ioc
    rw [e6, inter_eq_right.2 (hb i), integral_const_mul]
  rw [e4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hblk]
  rcases le_total T ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal with hi | hi
  · have hi' : T ≤ (((i + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal := hi.trans (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)))
    rw [min_eq_left hi, min_eq_left hi', sub_self, mul_zero, mul_zero]
  · congr 1
    have hi2 : grid n i ≤ T := by
      have := Real.toNNReal_le_iff_le_coe.1 hi
      exact this
    unfold avgB
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [uIoc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
    exact indicator_of_mem (show u ∈ Ioc 0 (T : ℝ) from ⟨lt_of_le_of_lt (grid_nonneg n _) hu.1, hu.2.trans hi2⟩) p

end IGBlueprint.Lib.N79_1Foe
