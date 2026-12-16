import IGBlueprint.Lib.LbHitC
import IGBlueprint.Lib.OneUnique

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Exponential tails of the level delays (first half of `LevelBounds`)

The gap path of the radial driver satisfies `LbHit.LbHyp` on a measurable full-measure event
(`lbHyp`), for the usual augmentation of the natural filtration. Transferring
`LbHit.LbHyp.measure_stay_le` to the radial law through measurable supersets of
`{t ≤ delay r.oneGap b}` (`stayS`) gives exponential tails, uniformly in the start
(`levelBounds_tail`). -/

namespace IGBlueprint.Lib.LbFin

open IGBlueprint IGBlueprint.Lib.LbHit IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
  IGBlueprint.Lib.OneUnique InteractingSLE IGBlueprint.Lib.GapLimit

section Omega

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {q ρ μ x : ℝ}

/-- The bad event of the gap path. -/
def badE (q ρ μ x : ℝ) (B : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ¬ (Fin q ρ μ x B ω ∧ ∀ t : ℝ≥0, gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B t ω =
      x + B t ω * -Real.sqrt q + ∫ r in (0 : ℝ)..t,
        ((ρ + 2) / 2 * Real.cot (gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B r.toNNReal ω / 2)
          - q * μ))}

/-- The good event. -/
def Gd (q ρ μ x : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Set Ω := (toMeasurable P (badE q ρ μ x B))ᶜ

open Classical in
/-- The gap path, constant off the good event. -/
def Xg (q ρ μ x : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ Gd q ρ μ x B P then gapPath q ρ μ x B ω t else x

theorem good_of_mem {ω : Ω} (hω : ω ∈ Gd q ρ μ x B P) :
    Fin q ρ μ x B ω ∧ ∀ t : ℝ≥0, gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B t ω =
      x + B t ω * -Real.sqrt q + ∫ r in (0 : ℝ)..t,
        ((ρ + 2) / 2 * Real.cot (gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B r.toNNReal ω / 2)
          - q * μ) := by
  by_contra hc
  exact hω (subset_toMeasurable P _ hc)

theorem goodGap_of_mem (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) {ω : Ω}
    (hω : ω ∈ Gd q ρ μ x B P) :
    GoodGap q ρ μ x (fun t => B t ω) (gapPath q ρ μ x B ω) :=
  goodGap_gapPath hBc hρ (good_of_mem hω).1 (good_of_mem hω).2

theorem Xg_of_mem {ω : Ω} (hω : ω ∈ Gd q ρ μ x B P) (t : ℝ≥0) :
    Xg q ρ μ x B P t ω = gapPath q ρ μ x B ω t := by
  simp only [Xg, hω, if_true]

theorem measure_compl_Gd [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * π)) : P (Gd q ρ μ x B P)ᶜ = 0 := by
  rw [Gd, compl_compl, measure_toMeasurable]
  have := ae_fin_eq (q := q) (μ := μ) hB hBm hBc hρ hx
  rwa [ae_iff] at this

/-- **The gap path satisfies the hypotheses of the Lyapunov bound.** -/
theorem lbHyp [IsProbabilityMeasure P] (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * π)) :
    LbHyp (usualAugmentation (Bessel.natFilt hBm) P) P ((ρ + 2) / 2) (q * μ) (-Real.sqrt q)
      x (Xg q ρ μ x B P) B (Gd q ρ μ x B P) := by
  have hF := Ito.isFilteredBrownianReal_usualAugmentation
    (OneForce.isFilteredBrownianReal_natFilt hB hBm)
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hG0 : MeasurableSet[usualAugmentation (Bessel.natFilt hBm) P 0]
      (Gd q ρ μ x B P) := by
    refine MeasurableSet.compl ?_
    refine Ito.measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable _ _) ?_ 0
    have := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx
    rwa [Gd, compl_compl] at this
  refine ⟨hF, hBc, hB0, hG0, fun t => ?_, fun ω => ?_, fun ω t => ?_, fun ω hω t => ?_,
    fun ω hω t => ?_, ha.le, hx⟩
  · exact Measurable.ite ((usualAugmentation (Bessel.natFilt hBm) P).mono zero_le _ hG0)
      (gLim_measurable _ (fun t => hF.2.1 t) hBc ha t) measurable_const
  · by_cases hω : ω ∈ Gd q ρ μ x B P
    · have e1 : (fun t => Xg q ρ μ x B P t ω) = gapPath q ρ μ x B ω :=
        funext fun t => Xg_of_mem hω t
      rw [e1]
      exact (goodGap_of_mem hBc hρ hω).1
    · simp only [Xg, hω, if_false]
      exact continuous_const
  · by_cases hω : ω ∈ Gd q ρ μ x B P
    · rw [Xg_of_mem hω]; exact (goodGap_of_mem hBc hρ hω).2.1 t
    · simp only [Xg, hω, if_false]; exact hx
  · have e1 : (fun t => Xg q ρ μ x B P t ω) = gapPath q ρ μ x B ω :=
      funext fun t => Xg_of_mem hω t
    rw [e1]
    exact (goodGap_of_mem hBc hρ hω).2.2.1 t
  · simp only [Xg, hω, if_true, gapPath]
    rw [(good_of_mem hω).2 t]
    ring

end Omega

/-! ### Measurability on `Radial` -/

open Classical in
theorem measurable_tuple : Measurable fun r : Radial =>
    (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
  Measurable.of_comap_le le_rfl

theorem measurable_W_apply (u : ℝ≥0) : Measurable fun r : Radial => r.W u :=
  (measurable_pi_apply u).comp (measurable_fst.comp measurable_tuple)

theorem measurable_V_apply (i : ℕ) (u : ℝ≥0) : Measurable fun r : Radial => r.V i u :=
  (measurable_pi_apply u).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_snd.comp measurable_tuple)))

theorem measurable_oneGap (u : ℝ≥0) : Measurable fun r : Radial => r.oneGap u :=
  (measurable_V_apply 0 u).sub (measurable_W_apply u)

/-- The continuity event. -/
def ContR : Set Radial := {r | Continuous r.W ∧ ∀ i, Continuous (r.V i)}

open Classical in
theorem measurableSet_contR : MeasurableSet ContR := by
  have h : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_tuple))
  have := h (measurableSet_singleton true)
  convert this using 1
  ext r
  simp [ContR]

/-- The measurable superset: at rational times before `t`, the gap is on the side `s` of `b`. -/
def stayS (x b s : ℝ) (t : ℝ≥0) : Set Radial :=
  ContRᶜ ∪ ({r | r.oneGap 0 ≠ x} ∪
    ⋂ u ∈ {u : ℚ | 0 ≤ (u : ℝ) ∧ (u : ℝ) < t}, {r | s * (r.oneGap (u : ℝ).toNNReal - b) < 0})

theorem measurableSet_stayS (x b s : ℝ) (t : ℝ≥0) : MeasurableSet (stayS x b s t) := by
  refine measurableSet_contR.compl.union (MeasurableSet.union ?_ ?_)
  · exact (measurableSet_singleton x).compl.preimage (measurable_oneGap 0)
  · exact MeasurableSet.biInter (to_countable _) fun u _ =>
      measurableSet_lt (measurable_const.mul ((measurable_oneGap _).sub measurable_const))
        measurable_const

theorem delay_le {X : Angle} {b : ℝ} {v : ℝ≥0} (hv : X v = b) : delay X b ≤ (v : ℝ≥0∞) :=
  sInf_le ⟨v, hv, rfl⟩

theorem continuous_oneGap {r : Radial} (hr : r ∈ ContR) : Continuous r.oneGap :=
  (hr.2 0).sub hr.1

/-- **The delay event is inside the measurable superset.** -/
theorem delay_subset_stayS {x b s : ℝ} (hs : s ≠ 0) (hxb : s * (x - b) < 0) (t : ℝ≥0) :
    {r : Radial | (t : ℝ≥0∞) ≤ delay r.oneGap b} ⊆ stayS x b s t := by
  intro r hr
  by_cases hc : r ∈ ContR
  · by_cases h0 : r.oneGap 0 = x
    · refine Or.inr (Or.inr ?_)
      simp only [mem_iInter, mem_setOf_eq]
      intro u hu
      by_contra hneg
      push_neg at hneg
      have hcg := continuous_oneGap hc
      have hf : ContinuousOn (fun v => s * (r.oneGap v - b)) (Icc 0 (u : ℝ).toNNReal) :=
        (continuous_const.mul (hcg.sub continuous_const)).continuousOn
      have hmem : (0 : ℝ) ∈ Icc (s * (r.oneGap 0 - b)) (s * (r.oneGap (u : ℝ).toNNReal - b)) :=
        ⟨by rw [h0]; exact hxb.le, hneg⟩
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc zero_le hf hmem
      have hvb : r.oneGap v = b := by
        have := mul_eq_zero.1 hv0
        rcases this with h | h
        · exact absurd h hs
        · linarith
      have h1 := le_trans hr (delay_le hvb)
      have h2 : (t : ℝ) ≤ v := by exact_mod_cast ENNReal.coe_le_coe.1 h1
      have h3 : (v : ℝ) ≤ u := by
        have := hv.2
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1] at this
        exact this
      linarith [hu.2]
    · exact Or.inr (Or.inl h0)
  · exact Or.inl hc

/-- At the start, the delay event with `x = b` and `t > 0` forces a wrong start. -/
theorem delay_subset_start {x : ℝ} {t : ℝ≥0} (ht : 0 < t) :
    {r : Radial | (t : ℝ≥0∞) ≤ delay r.oneGap x} ⊆ {r | r.oneGap 0 ≠ x} := by
  intro r hr h0
  have := le_trans hr (delay_le h0)
  simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at this
  exact absurd this ht.ne'

theorem oneGap_build (w x : ℝ) (G : Angle) (u : ℝ≥0) : (build w x G).oneGap u = G u := by
  simp only [Radial.oneGap, build, if_true]
  ring

/-- Rational control on `[0, t)` gives control on `[0, t]`. -/
theorem side_of_rat {G : Angle} (hG : Continuous G) {x b s : ℝ} (hG0 : G 0 = x)
    (hxb : s * (x - b) < 0) {t : ℝ≥0}
    (hq : ∀ u : ℚ, 0 ≤ (u : ℝ) ∧ (u : ℝ) < t → s * (G (u : ℝ).toNNReal - b) < 0)
    {u : ℝ≥0} (hu : u ≤ t) : s * (G u - b) ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  by_cases hu0 : u = 0
  · rw [hu0, hG0] at hpos; linarith
  have hupos : (0 : ℝ) < u := by
    have := pos_iff_ne_zero.2 hu0; exact_mod_cast this
  have hcont : Continuous fun v : ℝ≥0 => s * (G v - b) := continuous_const.mul (hG.sub continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.continuousAt (x := u)).eventually (lt_mem_nhds hpos))
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (by linarith : (u : ℝ) - δ < u) hupos)
  have hr0 : (0 : ℝ) ≤ r := le_trans (le_max_right _ _) hr1.le
  have hrt : (r : ℝ) < t := lt_of_lt_of_le hr2 (NNReal.coe_le_coe.2 hu)
  have hdist : dist (r : ℝ).toNNReal u < δ := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0, abs_lt]
    constructor <;> linarith [le_max_left ((u : ℝ) - δ) 0]
  have h1 := hball hdist
  have h2 := hq r ⟨hr0, hrt⟩
  linarith

end IGBlueprint.Lib.LbFin
