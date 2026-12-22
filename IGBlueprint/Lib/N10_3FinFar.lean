import IGBlueprint.Lib.N10_3FinRet
import IGBlueprint.Lib.N8_2FinCpl
import IGBlueprint.Lib.N8_2FinEsb

/-!
# Node 10.3: words that agree near the root

`far_close`: when the partial sums of two legal words agree below `X`, the means of a bounded uniformly
continuous function over their chords are close for large `X`, uniformly over words with bounded partial
sums that stay above some `r₀ > -2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N6_1 (massTot absMass absMass_nonneg)
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB terr far_tv)
open IGBlueprint.Lib.N10_7Fin (Back)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞}

/-- The words with partial sums between `r₀` and `B`. -/
structure Bdd (r₀ B : ℝ) (w : Word) : Prop where
  leg : w.legal
  low : ∀ σ z, 0 ≤ z → r₀ ≤ w.cum σ z
  abs : ∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B

theorem terr_mono (hk : 0 < k) {S S' R X X' : ℝ} (hS : 0 ≤ S) (hSS : S ≤ S') (hR : 0 ≤ R) (hX : 0 < X)
    (hXX : X ≤ X') : terr k S R X' ≤ terr k S' R X := by
  have h1 : 0 ≤ S' := hS.trans hSS
  have h2 : 0 < X' := hX.trans_le hXX
  have h3 : 0 ≤ S * R / X' := by positivity
  have h4 : 0 ≤ S' * R := by positivity
  unfold terr
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.2 ?_) _))
  gcongr

theorem terr_far (k S R : ℝ) : Tendsto (fun X => terr k S R X) atTop (𝓝 0) := by
  have h4 : Tendsto (fun X : ℝ => 2 * (S * R / X) ^ 2 / k) atTop (𝓝 0) := by
    have := (((tendsto_id (α := ℝ)).const_div_atTop (S * R) |>.pow 2).const_mul 2).div_const k
    simpa using this
  have h5 := ((Real.continuous_exp.tendsto 0).comp h4).sub_const 1
  rw [Real.exp_zero, sub_self] at h5
  have h6 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h5)
  rwa [Real.sqrt_zero, ENNReal.ofReal_zero] at h6

/-- **Words that agree near the root.** -/
theorem far_close (hk : ordinary k) (T : Test Φ M) {r₀ B S : ℝ} (hr₀ : -2 < r₀) (hB : 0 ≤ B)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ {w v : Word} {X : ℝ}, Bdd r₀ B w → Bdd r₀ B v →
      massTot w v ≤ S → X₀ ≤ X → (∀ s q, 0 ≤ q → q < X → w.cum s q = v.cum s q) →
      ∫⁻ c, Φ c ∂chordal k w ≤ ∫⁻ c, Φ c ∂chordal k v + ε := by
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ η + M * (3 * η) ≤ ε := by
    have h1 : Tendsto (fun η : ℝ≥0∞ => η + M * (3 * η)) (𝓝 0) (𝓝 (0 + M * (3 * 0))) :=
      tendsto_id.add (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul tendsto_id
        (.inr (by norm_num))) (.inr T.fin))
    simp only [mul_zero, add_zero] at h1
    obtain ⟨η, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ≥0∞) ∈ 𝓝[>] 0)).exists
    exact ⟨η, h4, h3.le⟩
  obtain ⟨δ, hδ, hΦ⟩ := T.uc η hη0
  obtain ⟨ρ, hρ, hp⟩ := near_pole (δ := δ / Real.pi) (by positivity)
  obtain ⟨K, c, hK, hc, hret⟩ := no_back hk hr₀ hB
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ ENNReal.ofReal (K * Real.exp (-c * L)) ≤ η := by
    have h1 : Tendsto (fun L : ℝ => ENNReal.ofReal (K * Real.exp (-c * L))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun L : ℝ => -c * L) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
      have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul K
      rw [mul_zero] at h3
      have := ENNReal.tendsto_ofReal h3
      rwa [ENNReal.ofReal_zero] at this
    obtain ⟨L, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hη0)).and (eventually_ge_atTop 1)).exists
    exact ⟨L, h3, h2.le⟩
  set R := Real.exp L * ρ with hR
  have hR0 : 0 < R := by positivity
  have hρR : ρ = Real.exp (-L) * R := by
    rw [hR, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hρR' : ρ ≤ R := by
    have := Real.one_le_exp (show 0 ≤ L by linarith)
    rw [hR]; nlinarith
  obtain ⟨X₁, hX₁, hX₁'⟩ := (((terr_far k (max S 0) R).eventually (gt_mem_nhds hη0)).and
    (eventually_ge_atTop (10 * R))).exists
  have hX₁0 : 0 < X₁ := by linarith
  refine ⟨X₁, hX₁0, fun {w v X} hw hv hS hX hcum => ?_⟩
  have hwr := N5_2.ready_of_legal hw.leg
  have hvr := N5_2.ready_of_legal hv.leg
  have hPw : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hwr.1
  have hPv : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hvr.1
  have hdiag : MeasurableSet {p : Curve × Curve | p.1 = p.2} := isClosed_diagonal.measurableSet
  have hm := N6_1C.measurable_through (isClosed_outB R)
  have hm0 : 0 ≤ massTot w v := by
    unfold massTot
    have := absMass_nonneg w.left
    have := absMass_nonneg w.right
    have := absMass_nonneg v.left
    have := absMass_nonneg v.right
    positivity
  have hterr : terr k (massTot w v) R X ≤ η :=
    (terr_mono hk.1 hm0 (hS.trans (le_max_left _ _)) hR0.le hX₁0 hX).trans hX₁.le
  obtain ⟨J, hJ1, hJ2, hJ⟩ := N8_3Fin.fiber_coupling (chordal k w) (chordal k v) hm hm hdiag
    (ε := η) fun A hA => (far_tv hk.1 hwr hvr hR0 (hX₁'.trans hX) hcum hA).trans
      (add_le_add le_rfl hterr)
  have hret' : ∀ u : Word, Bdd r₀ B u → chordal k u (Ret R ρ) ≤ η := fun u hu => by
    refine (ret_le hk hu.leg hR0 hρR').trans ?_
    have h1 := hret (w := u) (N5_2.ready_of_legal hu.leg) hu.low hu.abs hR0 hL1
    rw [← hρR] at h1
    exact h1.trans hL
  have hJP : J univ = 1 := by
    have := measure_univ (μ := chordal k w)
    rwa [← hJ1, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this
  set E : Set (Curve × Curve) := {p | p.1.through (outB R) ≠ p.2.through (outB R)} ∪
    (Prod.fst ⁻¹' Ret R ρ ∪ Prod.snd ⁻¹' Ret R ρ) with hE
  have hEJ : J E ≤ 3 * η := by
    have a1 : J (Prod.fst ⁻¹' Ret R ρ) ≤ η :=
      (Measure.le_map_apply measurable_fst.aemeasurable _).trans (by rw [hJ1]; exact hret' w hw)
    have a2 : J (Prod.snd ⁻¹' Ret R ρ) ≤ η :=
      (Measure.le_map_apply measurable_snd.aemeasurable _).trans (by rw [hJ2]; exact hret' v hv)
    refine (measure_union_le _ _).trans ((add_le_add hJ ((measure_union_le _ _).trans
      (add_le_add a1 a2))).trans (le_of_eq ?_))
    ring
  set F := toMeasurable J E with hF
  have hFm : MeasurableSet F := measurableSet_toMeasurable _ _
  have g1 : ∀ᵐ p ∂J, halfChord p.1 ∧ p.1.Simple := by
    have := ae_chord hk hw.leg
    rw [← hJ1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have g2 : ∀ᵐ p ∂J, halfChord p.2 ∧ p.2.Simple := by
    have := ae_chord hk hv.leg
    rw [← hJ2] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have hcalc : ∫⁻ p, Φ p.1 ∂J ≤ ∫⁻ p, (Φ p.2 + (η + F.indicator (fun _ => M) p)) ∂J := by
    refine lintegral_mono_ae ?_
    filter_upwards [g1, g2] with p h1 h2
    by_cases hpF : p ∈ F
    · rw [indicator_of_mem hpF]
      exact (T.bdd _).trans (le_add_self.trans le_add_self)
    · rw [indicator_of_notMem hpF, add_zero]
      have hpE : p ∉ E := fun h => hpF (subset_toMeasurable _ _ h)
      simp only [hE, mem_union, not_or, mem_preimage] at hpE
      refine hΦ _ _ ((dist_far h1.2 h1.1 h2.2 h2.1 hR0 (by positivity) hp (not_not.1 hpE.1)
        hpE.2.1 hpE.2.2).trans (le_of_eq ?_))
      field_simp
  have e1 : ∫⁻ p, F.indicator (fun _ => M) p ∂J = M * J E := by
    rw [lintegral_indicator_const hFm, hF, measure_toMeasurable]
  rw [← hJ1, ← hJ2, lintegral_map T.meas measurable_fst, lintegral_map T.meas measurable_snd]
  refine hcalc.trans ?_
  rw [lintegral_add_left (f := fun p : Curve × Curve => Φ p.2) (T.meas.comp measurable_snd),
    lintegral_add_left measurable_const, lintegral_const, hJP, mul_one, e1]
  exact add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right hEJ M)).trans hη)

end IGBlueprint.Lib.N10_3Fin
