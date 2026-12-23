import IGBlueprint.Lib.N13_4FinWeak

/-!
# Node 13.4: the density of the profile under the laws `U` and under one law

`dens_low`: under all the laws `U` with a high starting level the density of the profile is not small, up to probability
`1/4`. This comes from the weak limit, since the density is continuous and positive on middle paths. `dens_high`: under one
law on middle paths the density is bounded up to a small probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {p : Profile} {k : ℝ}

theorem dens_cont (hp : p.valid) (k : ℝ) : ContinuousOn (p.density k) {c | Middle c} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun c => tendsto_of_seq_tendsto fun u hu => ?_
  exact density_tend hp k (continuous_subtype_val.tendsto c |>.comp hu) (fun n => (u n).2) c.2

theorem U_mid (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {n : ℝ} {e : StubPair} (he : e.inside half n) :
    ∀ᵐ x ∂whole.U p k e, Middle x := by
  have hG : whole.good := fun s h => by cases h
  obtain ⟨-, -, h1, -, -, -, -, -, h2⟩ := part_two hG hp hw hk he
  have h3 : ∀ᵐ x ∂whole.U p k e, whole.admitted e n x := h2.ae_le h1
  exact h3.mono fun x hx => hx.2.2.1

theorem lawL_mid (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : ∀ᵐ x ∂lawL p hp k, Middle x := by
  have h1 := (Q_facts hk hp (weight_fin hk hp hw)).2.1
  exact ((limU_equiv hk hp hw).1.trans h1).ae_le ((N7_2Fin.part_mid hk hp).mono fun c hc => (isMiddle_iff hw).1 hc.1)

/-- The part of the density below `1 / m`. -/
def lowPart (p : Profile) (k : ℝ) (m : ℕ) (x : Curve) : ℝ := max 0 (1 - m * p.density k x)

theorem lowPart_cont (hp : p.valid) (m : ℕ) : ContinuousOn (lowPart p k m) {c | Middle c} :=
  continuousOn_const.sup (continuousOn_const.sub (continuousOn_const.mul (dens_cont hp k)))

theorem lowPart_nonneg (m : ℕ) (x : Curve) : 0 ≤ lowPart p k m x := le_max_left _ _

theorem lowPart_le (hp : p.valid) (m : ℕ) {x : Curve} (hx : Middle x) : |lowPart p k m x| ≤ 1 := by
  rw [abs_of_nonneg (lowPart_nonneg m x)]
  refine max_le zero_le_one ?_
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (density_pos hp k hx).le
  linarith

/-- **The density is not small under the laws `U`.** -/
theorem dens_low (hk : ordinary k) (hp : p.valid) (hw : p.one = none) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℝ, ∀ n, n₀ ≤ n → ∀ e : StubPair, e.inside half n →
      whole.U p k e {x | p.density k x < c} ≤ ENNReal.ofReal (1 / 4) := by
  have p3 : IsProbabilityMeasure (lawL p hp k) := lawL_prob hk hp hw
  have hL := lawL_mid hk hp hw
  -- the limit law
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ ∫ x, lowPart p k m x ∂lawL p hp k < 1 / 8 := by
    have h1 : Tendsto (fun m : ℕ => ∫ x, lowPart p k m x ∂lawL p hp k) atTop (𝓝 (∫ _, (0 : ℝ) ∂lawL p hp k)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun m => (good_int hL (lowPart_cont hp m) fun x hx => lowPart_le hp m hx).aestronglyMeasurable) (integrable_const _)
        (fun m => hL.mono fun x hx => lowPart_le hp m hx) (hL.mono fun x hx => ?_)
      have hd := density_pos hp k hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / p.density k x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have h2 : (1 : ℝ) ≤ m * p.density k x := by
        rw [div_lt_iff₀ hd] at hN
        have : (N : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      exact (max_eq_left (by linarith)).symm
    rw [integral_zero] at h1
    obtain ⟨m, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))).and (eventually_gt_atTop 0)).exists
    exact ⟨m, h3, h2⟩
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  refine ⟨1 / (2 * m), by positivity, ?_⟩
  by_contra hcon
  push Not at hcon
  choose n hn E hE hbad using fun j : ℕ => hcon j
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have p1 := fun j => U_prob hk hp hw (hE j)
  have hU := fun j => U_mid hk hp hw (hE j)
  have h1 : Tendsto (fun j => ∫ x, lowPart p k m x ∂whole.U p k (E j)) atTop (𝓝 (∫ x, lowPart p k m x ∂lawL p hp k)) :=
    weak_good (G := {c | Middle c})
      (fun g hg => U_seq hk hp hw hnt hE hg.1.choose_spec.continuous hg.2.choose_spec) hU hL (lowPart_cont hp m)
      fun x hx => lowPart_le hp m hx
  obtain ⟨j, hj⟩ := (h1.eventually (gt_mem_nhds hm)).exists
  have hi := good_int (hU j) (lowPart_cont (k := k) hp m) fun x hx => lowPart_le hp m hx
  have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => lowPart_nonneg m x) hi (1 / 2)
  have h3 : (whole.U p k (E j)).real {x | 1 / 2 ≤ lowPart p k m x} ≤ 1 / 4 := by linarith
  refine absurd (hbad j) (not_lt.2 ((measure_mono fun x hx => ?_).trans
    ((ofReal_measureReal (μ := whole.U p k (E j)) (s := {x | 1 / 2 ≤ lowPart p k m x})).symm.le.trans
      (ENNReal.ofReal_le_ofReal h3))))
  have hx : p.density k x < 1 / (2 * m) := hx
  rw [lt_div_iff₀ (by positivity)] at hx
  show 1 / 2 ≤ max 0 (1 - (m : ℝ) * p.density k x)
  exact le_max_of_le_right (by linarith)

/-- **The density is bounded under one law on middle paths.** -/
theorem dens_high (hp : p.valid) {ν : Measure Curve} [IsProbabilityMeasure ν] (hm : ∀ᵐ x ∂ν, Middle x) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ν {x | D < p.density k x} ≤ ENNReal.ofReal ε := by
  have hG : MeasurableSet {c : Curve | Middle c} := measurableSet_middle
  have ha : AEMeasurable (p.density k) ν := by
    have h1 := (dens_cont hp k).aemeasurable (μ := ν) hG
    rwa [Measure.restrict_eq_self_of_ae_mem (s := {c : Curve | Middle c}) hm] at h1
  set E : ℕ → Set Curve := fun j => {x | ((j : ℝ) + 1) < p.density k x} with hE
  have h1 := tendsto_measure_iInter_atTop (μ := ν) (s := E)
    (fun j => ha.nullMeasurable measurableSet_Ioi) (fun i j hij x hx => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hx : (j : ℝ) + 1 < p.density k x := hx
      show (i : ℝ) + 1 < _
      linarith) ⟨0, measure_ne_top _ _⟩
  have h2 : (⋂ j, E j) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (p.density k x)
    have h3 : (N : ℝ) + 1 < p.density k x := mem_iInter.1 hx N
    linarith
  rw [h2, measure_empty] at h1
  obtain ⟨j, hj⟩ := (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨_, by positivity, hj⟩

end IGBlueprint.Lib.N13_4Fin
