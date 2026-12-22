import IGBlueprint.Lib.N8_2FarSetup

/-!
# Node 8.3, piece D: a modulus of Brownian motion, uniform under scaling

For every Brownian motion and every `H > 0`, the chance that two times of `[0, H²/8]` closer than
`lam H²` carry an increment larger than `c H` is small, uniformly, once `lam` is small.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

/-- The oscillation event of a rationally sampled path at unit scale. -/
def oscSet (lam c : ℝ) : Set (ℚ → ℝ) :=
  {x | ∃ p q : ℚ, (0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1 / 8 ∧ 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 / 8 ∧
    |(p : ℝ) - q| < lam) ∧ c < |x p - x q|}

theorem measurableSet_oscSet (lam c : ℝ) : MeasurableSet (oscSet lam c) := by
  have e : oscSet lam c = ⋃ p : ℚ, ⋃ q : ℚ, {x : ℚ → ℝ |
      (0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1 / 8 ∧ 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 / 8 ∧ |(p : ℝ) - q| < lam) ∧
        c < |x p - x q|} := by
    ext x
    simp only [oscSet, mem_setOf_eq, mem_iUnion]
  rw [e]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
  have h : Measurable fun x : ℚ → ℝ => |x p - x q| := by fun_prop
  exact (MeasurableSet.const _).inter (measurableSet_lt (f := fun _ : ℚ → ℝ => c) measurable_const h)

/-- A path sampled at the rationals. -/
def qsample {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℚ → ℝ := fun q => B (q : ℝ).toNNReal ω

theorem aemeasurable_qsample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) : AEMeasurable (qsample B) P :=
  .of_eval fun q => hB.aemeasurable _

theorem map_restrict_qsample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (h : IsPreBrownianReal B P) (I : Finset ℚ) :
    P.map (fun ω => I.restrict (qsample B ω)) =
      (BrownianReal.projectiveFamily (I.image fun q : ℚ => (q : ℝ).toNNReal)).map
        (fun x (q : I) => x ⟨(q.1 : ℝ).toNNReal,
          Finset.mem_image_of_mem (fun q : ℚ => (q : ℝ).toNNReal) q.2⟩) := by
  have hm : Measurable (fun (x : I.image (fun q : ℚ => (q : ℝ).toNNReal) → ℝ) (q : I) =>
      x ⟨(q.1 : ℝ).toNNReal,
        Finset.mem_image_of_mem (fun q : ℚ => (q : ℝ).toNNReal) q.2⟩) :=
    Measurable.of_eval fun q => measurable_pi_apply _
  rw [← (h.hasLaw (I.image fun q : ℚ => (q : ℝ).toNNReal)).map_eq,
    AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
      (h.hasLaw (I.image fun q : ℚ => (q : ℝ).toNNReal)).aemeasurable]
  rfl

/-- Two pre-Brownian motions have the same law at the rationals. -/
theorem map_qsample_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {B : ℝ≥0 → Ω → ℝ}
    {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P') :
    P.map (qsample B) = P'.map (qsample B') := by
  classical
  have hX := isProjectiveLimit_map (P := P) (X := fun q ω => qsample B ω q)
    (aemeasurable_qsample hB)
  have hY := isProjectiveLimit_map (P := P') (X := fun q ω => qsample B' ω q)
    (aemeasurable_qsample hB')
  have e : (fun I : Finset ℚ => P.map (fun ω => I.restrict (qsample B ω))) =
      fun I : Finset ℚ => P'.map (fun ω => I.restrict (qsample B' ω)) := by
    funext I
    rw [map_restrict_qsample P B hB I, map_restrict_qsample P' B' hB' I]
  rw [e] at hX
  have : ∀ I : Finset ℚ, IsFiniteMeasure (P'.map (fun ω => I.restrict (qsample B' ω))) :=
    fun I => inferInstance
  exact hX.unique hY

/-- Rational approximations from below. -/
theorem tendsto_floor_approx {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (((⌊x * ((n : ℝ) + 1)⌋₊ : ℚ) / ((n : ℚ) + 1) : ℚ) : ℝ)) atTop (𝓝 x) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hx).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr fun n => ?_
  simp only [Function.comp_def]
  push_cast
  ring

theorem floor_approx_mem {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 8) (n : ℕ) :
    0 ≤ (((⌊x * ((n : ℝ) + 1)⌋₊ : ℚ) / ((n : ℚ) + 1) : ℚ) : ℝ) ∧
      (((⌊x * ((n : ℝ) + 1)⌋₊ : ℚ) / ((n : ℚ) + 1) : ℚ) : ℝ) ≤ 1 / 8 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  refine ⟨by positivity, le_trans ?_ hx1⟩
  rw [div_le_iff₀ hn]
  exact Nat.floor_le (mul_nonneg hx hn.le)

/-- A continuous path with a large real oscillation has a large rational one. -/
theorem mem_oscSet_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) {lam c x y : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1 / 8) (hy : 0 ≤ y) (hy1 : y ≤ 1 / 8) (hxy : |x - y| < lam)
    (hc : c < |f x.toNNReal - f y.toNNReal|) :
    (fun q : ℚ => f (q : ℝ).toNNReal) ∈ oscSet lam c := by
  have hg : Continuous (fun r : ℝ => f r.toNNReal) := hf.comp continuous_real_toNNReal
  have hp := tendsto_floor_approx hx
  have hq := tendsto_floor_approx hy
  have h1 := ((hp.sub hq).abs).eventually (gt_mem_nhds hxy)
  have h2 := (((hg.tendsto x).comp hp).sub ((hg.tendsto y).comp hq)).abs.eventually
    (lt_mem_nhds hc)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact ⟨_, _, ⟨(floor_approx_mem hx hx1 n).1, (floor_approx_mem hx hx1 n).2,
    (floor_approx_mem hy hy1 n).1, (floor_approx_mem hy hy1 n).2, hn1⟩, hn2⟩

/-- At unit scale the oscillation event of a Brownian motion is unlikely for small windows. -/
theorem tendsto_measure_oscSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (P.map (qsample B)) (oscSet (1 / ((n : ℝ) + 1)) c)) atTop (𝓝 0) := by
  have hm := aemeasurable_qsample hB.toIsPreBrownianReal
  have : IsProbabilityMeasure (P.map (qsample B)) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have hanti : Antitone (fun n : ℕ => oscSet (1 / ((n : ℝ) + 1)) c) := by
    intro n m hnm x hx
    obtain ⟨p, q, ⟨a, b, d, e, h⟩, hx⟩ := hx
    exact ⟨p, q, ⟨a, b, d, e, h.trans_le (Nat.one_div_le_one_div hnm)⟩, hx⟩
  have hzero : (P.map (qsample B)) (⋂ n : ℕ, oscSet (1 / ((n : ℝ) + 1)) c) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hm
      (MeasurableSet.iInter fun n => measurableSet_oscSet _ _)]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hB.cont] with ω hω hmem
    have hg : Continuous (fun r : ℝ => B r.toNNReal ω) := hω.comp continuous_real_toNNReal
    have hu := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 8)).uniformContinuousOn_of_continuous
      hg.continuousOn
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu c hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨p, q, ⟨a, b, d, e, hpq⟩, hlt⟩ := mem_iInter.1 hmem n
    have := h p ⟨a, b⟩ q ⟨d, e⟩ (by rw [Real.dist_eq]; exact hpq.trans hn)
    rw [Real.dist_eq] at this
    exact absurd hlt (not_lt.2 this.le)
  have h := tendsto_measure_iInter_atTop (μ := P.map (qsample B))
    (fun n : ℕ => (measurableSet_oscSet (1 / ((n : ℝ) + 1)) c).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hzero] at h
  exact h

/-- **The scaled modulus**: uniformly over all Brownian motions and all scales `H`. -/
theorem brownMod (c : ℝ) (hc : 0 < c) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, lam ≤ lam0 → ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      ∀ H : ℝ, 0 < H →
        P {ω | ∃ s t : ℝ≥0, (s : ℝ) ≤ H ^ 2 / 8 ∧ (t : ℝ) ≤ H ^ 2 / 8 ∧
          |(s : ℝ) - t| < lam * H ^ 2 ∧ c * H < |B s ω - B t ω|} ≤ ε := by
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝓕, W, VL, VR, B₀, ζ, hE⟩ :=
    exists_isIntegratedSLEEvolution (a := 1) one_pos (nL := 0) (nR := 0) Fin.elim0 Fin.elim0
      Fin.elim0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hB₀ : IsBrownianReal B₀ P₀ := hE.1.1
  obtain ⟨n, hn⟩ :=
    ((tendsto_measure_oscSet hB₀ hc).eventually (gt_mem_nhds hε)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun lam hlam Ω _ P _ B hB H hH => ?_⟩
  set d : ℝ≥0 := (H ^ 2).toNNReal with hd
  have hdR : (d : ℝ) = H ^ 2 := Real.coe_toNNReal _ (sq_nonneg H)
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hdR
    exact absurd hdR.symm (by positivity)
  have hsq : √(d : ℝ) = H := by rw [hdR, Real.sqrt_sq hH.le]
  have hsqn : ((NNReal.sqrt d : ℝ≥0) : ℝ) = H := by rw [Real.coe_sqrt, hsq]
  set B' : ℝ≥0 → Ω → ℝ := fun t ω => H⁻¹ * B (d * t) ω with hB'
  have hB'pre : IsPreBrownianReal B' P := by
    have h := hB.toIsPreBrownianReal.smul hd0
    simpa only [hB', hsq, hsqn] using h
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ s t : ℝ≥0, (s : ℝ) ≤ H ^ 2 / 8 ∧ (t : ℝ) ≤ H ^ 2 / 8 ∧
      |(s : ℝ) - t| < lam * H ^ 2 ∧ c * H < |B s ω - B t ω|} →
      ω ∈ qsample B' ⁻¹' oscSet (1 / ((n : ℝ) + 1)) c := by
    filter_upwards [hB.cont] with ω hω
    rintro ⟨s, t, hs, ht, hst, hinc⟩
    have hf : Continuous (fun r : ℝ≥0 => B' r ω) :=
      continuous_const.mul (hω.comp (continuous_const.mul continuous_id))
    have hH2 : (0 : ℝ) < H ^ 2 := by positivity
    have hsc : ∀ u : ℝ≥0, d * ((u : ℝ) / H ^ 2).toNNReal = u := by
      intro u
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, hdR, Real.coe_toNNReal _ (div_nonneg u.coe_nonneg hH2.le)]
      field_simp
    have hbd : ∀ u : ℝ≥0, (u : ℝ) ≤ H ^ 2 / 8 → (u : ℝ) / H ^ 2 ≤ 1 / 8 := by
      intro u hu
      rw [div_le_iff₀ hH2]
      linarith
    refine mem_oscSet_of_continuous hf (div_nonneg s.coe_nonneg hH2.le) (hbd s hs)
      (div_nonneg t.coe_nonneg hH2.le) (hbd t ht) ?_ ?_
    · rw [← sub_div, abs_div, abs_of_pos hH2, div_lt_iff₀ hH2]
      exact hst.trans_le (mul_le_mul_of_nonneg_right hlam hH2.le)
    · simp only [hB', hsc]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hH), lt_inv_mul_iff₀ hH, mul_comm]
      exact hinc
  refine (measure_mono_ae hsub).trans ?_
  rw [← Measure.map_apply_of_aemeasurable (aemeasurable_qsample hB'pre)
    (measurableSet_oscSet _ _), map_qsample_eq hB'pre hB₀.toIsPreBrownianReal]
  exact hn.le

end IGBlueprint.Lib.N8_3
