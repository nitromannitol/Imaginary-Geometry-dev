import IGBlueprint.Lib.ExtRohdeSchrammBBox
import QuantumZipper.Proofs.RS.TraceMeas
import InteractingSLE.Spec.Dimension.Transfer

/-!
# Node 35.4: a random interior point independent of the ordinary trace is missed

For `0 < κ < 8` the ordinary trace misses a fixed interior point almost surely (Beffara's one-point
bound with `ε → 0`), hence also a random point which is independent of the driving Brownian motion.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N35_4FinRnd

open QuantumZipper QuantumZipper.RS InteractingSLE

/-- **The ordinary trace misses a fixed interior point.** -/
theorem ae_notMem_sleTrace {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {z : ℂ}
    (hz : z ∈ H) : ∀ᵐ ω ∂P, z ∉ sleTrace κ B ω '' Ici 0 := by
  obtain ⟨C, hC, h⟩ := ExtRohdeSchramm.Box.prob_infDist_le_univ hκ hκ8
  have him : 0 < z.im := hz
  have hp : 0 < 1 - κ / 8 := by linarith
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P {ω | ¬ z ∉ sleTrace κ B ω '' Ici 0} ≤
      ENNReal.ofReal (C * (ε / z.im) ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < z.im / 2 by linarith)] with ε hε
    refine (measure_mono fun ω hω => ?_).trans (h P B hB z hz ε hε.1 hε.2)
    have hω' : z ∈ sleTrace κ B ω '' Ici 0 := not_not.1 hω
    show infDist z _ < ε
    rw [infDist_zero_of_mem hω']
    exact hε.1
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal
      (C * (ε / z.im) ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => (ε / z.im) ^ (1 - κ / 8)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun ε : ℝ => (ε / z.im) ^ (1 - κ / 8)) 0 :=
        (continuousAt_id.div_const _).rpow_const (Or.inr hp.le)
      have h3 := h2.tendsto
      simp only [zero_div, Real.zero_rpow hp.ne'] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 := ENNReal.tendsto_ofReal ((h1.const_mul C).mul_const ((z.im / ‖z‖) ^ (8 / κ - 1)))
    simpa using h4
  exact le_antisymm (ge_of_tendsto hlim hle) zero_le

/-- The points met by a measurable family of continuous paths form a measurable set. -/
theorem measurableSet_hit {S : Type*} [MeasurableSpace S] {η : S → ℝ → ℂ}
    (hm : ∀ t, Measurable fun f => η f t) (hc : ∀ f, Continuous (η f)) :
    MeasurableSet {p : ℂ × S | p.1 ∈ η p.2 '' Ici 0} := by
  have hset : {p : ℂ × S | p.1 ∈ η p.2 '' Ici 0} = ⋃ n : ℕ, ⋂ m : ℕ, ⋃ q : ℚ,
      {p : ℂ × S | ((q : ℝ) ∈ Icc (-1 / ((m : ℝ) + 1)) (n : ℝ)) ∧
        dist (η p.2 q) p.1 < 1 / ((m : ℝ) + 1)} := by
    ext ⟨z, f⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨t, ht, htz⟩
      have ht0 : (0 : ℝ) ≤ t := ht
      obtain ⟨n, hn⟩ := exists_nat_gt t
      refine ⟨n, fun m => ?_⟩
      have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo (-1 / ((m : ℝ) + 1)) (n : ℝ) ∧
          dist (η f s) z < 1 / ((m : ℝ) + 1) := by
        refine Filter.Eventually.and (Ioo_mem_nhds (lt_of_lt_of_le ?_ ht0) hn) ?_
        · rw [neg_div]; linarith
        · have := (hc f).tendsto t
          rw [show η f t = z from htz] at this
          exact this (ball_mem_nhds z hm0)
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
      have h1 := hb (y := q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨q, ⟨h1.1.1.le, h1.1.2.le⟩, h1.2⟩
    · rintro ⟨n, h⟩
      choose q hq hd using h
      have hK : IsCompact (Icc (-1 : ℝ) n) := isCompact_Icc
      have hqK : ∀ m, (q m : ℝ) ∈ Icc (-1 : ℝ) n := fun m => ⟨by
        refine le_trans ?_ (hq m).1
        rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], (hq m).2⟩
      obtain ⟨t, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hqK
      have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine ⟨t, ?_, ?_⟩
      · refine le_of_tendsto_of_tendsto' (b := atTop)
          (f := fun m => -1 / ((φ m : ℝ) + 1)) ?_ hlim fun m => (hq (φ m)).1
        have := (h0.comp hφ.tendsto_atTop).neg
        simp only [neg_zero] at this
        refine this.congr fun m => ?_
        simp [neg_div]
      · refine tendsto_nhds_unique (((hc f).tendsto t).comp hlim) ?_
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (fun m => (hd (φ m)).le) (h0.comp hφ.tendsto_atTop))
  rw [hset]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
  refine (MeasurableSet.const _).inter ?_
  exact measurableSet_lt (((hm q).comp measurable_snd).dist measurable_fst) measurable_const

/-- **A random point independent of the Brownian path is missed by the ordinary trace.** -/
theorem ae_notMem_of_indep {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → CPath} (hX : Measurable X)
    (hB : IsBrownianReal canonBM (Q.map X)) {Z : Ω → ℂ} (hZ : Measurable Z)
    (hi : ∀ E, MeasurableSet E → ∀ A : Set CPath, MeasurableSet A →
      Q (Z ⁻¹' E ∩ X ⁻¹' A) = Q (Z ⁻¹' E) * Q.map X A) :
    ∀ᵐ ω ∂Q, Z ω ∈ H → Z ω ∉ trace (drive κ canonBM (X ω)) '' Ici 0 := by
  obtain ⟨η, -, hηm, hηc, hηe⟩ := exists_measurable_sleTrace hB hκ hκ8
  have hind : IndepFun Z X Q := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro E A hE hA
    rw [hi E hE A hA, Measure.map_apply hX hA]
  have hjoint : Q.map (fun ω => (Z ω, X ω)) = (Q.map Z).prod (Q.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hX.aemeasurable).1 hind
  have hS : MeasurableSet {p : ℂ × CPath | p.1 ∈ H ∧ p.1 ∈ η p.2 '' Ici 0} :=
    (isOpen_H.measurableSet.preimage measurable_fst).inter
      (measurableSet_hit (fun t => (measurable_pi_apply t).comp hηm) hηc)
  have h0 : ((Q.map Z).prod (Q.map X)) {p : ℂ × CPath | p.1 ∈ H ∧ p.1 ∈ η p.2 '' Ici 0} = 0 := by
    rw [Measure.measure_prod_null hS]
    refine Eventually.of_forall fun z => ?_
    show (Q.map X) {f | z ∈ H ∧ z ∈ η f '' Ici 0} = 0
    by_cases hz : z ∈ H
    · have h1 := ae_notMem_sleTrace hκ hκ8 hB hz
      have h2 : ∀ᵐ f ∂(Q.map X), ¬ (z ∈ H ∧ z ∈ η f '' Ici 0) := by
        filter_upwards [h1, hηe] with f h3 h4 h5
        exact h3 (h4.image_eq ▸ h5.2)
      simpa [ae_iff] using h2
    · simp [hz]
  rw [← hjoint, Measure.map_apply (hZ.prodMk hX) hS] at h0
  have h1 : ∀ᵐ ω ∂Q, ¬ (Z ω ∈ H ∧ Z ω ∈ η (X ω) '' Ici 0) := by
    rw [ae_iff]
    simpa using h0
  filter_upwards [h1, ae_of_ae_map hX.aemeasurable hηe] with ω h2 h3 hz h4
  refine h2 ⟨hz, ?_⟩
  rw [h3.image_eq]
  exact h4

end IGBlueprint.Lib.N35_4FinRnd
