import IGBlueprint.S23
import IGBlueprint.Lib.N28_2AccessHits
import IGBlueprint.Lib.N28_2AccessRoom
import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N28_1_RadialBankEvent

/-! Node 28.2, piece `access`: every loop closed before a record time whose
interval rule holds has room at that time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N23_1 N28_1BankMirror

/-- At a record stop with the force at the tip the inward ray hits the circle
at arbitrarily small capacity times. -/
theorem ae_inward_hits {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q)
    {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∀ᵐ a ∂p.rayLaw, a.X (τ a) = 0 ∨ a.X (τ a) = fullTurn →
      ∀ δ : ℝ, 0 < δ → ∃ h : ℝ≥0, 0 < h ∧ (h : ℝ) < δ ∧ (a.inward (τ a)).tip h ∈ circle := by
  have hP := N21_3.rayLaw_planeLaw p hp
  letI : IsProbabilityMeasure p.rayLaw := hP.1
  letI : IsProbabilityMeasure (wpLaw p.q p.ρ p.μ) := hP.1
  have hG := N20_0.wpLaw_restart hp.1 hp.2 hτ
  have hW : Measurable fun r : Radial => r.W :=
    measurable_fst.comp (comap_measurable fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))))
  have hV : Measurable fun r : Radial => r.V :=
    measurable_fst.comp (measurable_snd.comp (comap_measurable fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))))
  have hgap : Measurable fun r : Radial => r.oneGap 0 :=
    ((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hV)).sub
      ((measurable_pi_apply 0).comp hW)
  let E : Set ((ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) × Radial) :=
    {z | (z.2.oneGap 0 = 0 ∨ z.2.oneGap 0 = -(2 * π)) → z.2.W ∈ smallHits}
  have hE : MeasurableSet {r : Radial |
      (r.oneGap 0 = 0 ∨ r.oneGap 0 = -(2 * π)) → r.W ∈ smallHits} := by
    refine MeasurableSet.imp ?_ (measurableSet_smallHits.preimage hW)
    exact (hgap (measurableSet_singleton _)).union (hgap (measurableSet_singleton _))
  have hker : ∀ᵐ a ∂p.rayLaw, ∀ᵐ r ∂radial p.q (-p.μ) (a.record p.ρ (τ a)).2.2,
      (r.oneGap 0 = 0 ∨ r.oneGap 0 = -(2 * π)) → r.W ∈ smallHits := by
    filter_upwards [hP.2.1] with a ha
    have hg := ((ha.1 (τ a)).2.2.2 (τ a) le_rfl).1
    have hx : a.v (τ a) + 2 * π - a.w (τ a) ∈ Icc 0 (2 * π) := by
      change a.X (τ a) ∈ Icc 0 (2 * π) at hg
      unfold PlaneRay.v
      exact ⟨by linarith [hg.2], by linarith [hg.1]⟩
    change ∀ᵐ r ∂radial p.q (-p.μ) (CircleWord.reciprocal (a.w (τ a)) (a.v (τ a)) p.ρ), _
    rw [N20_0.reciprocal_radial_eq_map p.q p.ρ (-p.μ) _ _ hp.2 hx, ae_map_iff
      (N20_1R.measurable_Sh _).aemeasurable hE]
    set x := a.v (τ a) + 2 * π - a.w (τ a) with hxdef
    have hsh : ∀ r : Radial, (N20_1R.Sh (-(2 * π)) r).oneGap 0 = r.oneGap 0 - 2 * π := by
      intro r
      simp only [Radial.oneGap, N20_1R.Sh, if_true]
      ring
    have h0 := ae_initial_gap (q := p.q) (ρ := p.ρ) (μ := -p.μ) (w := a.w (τ a)) hp.1 hp.2 hx
    have hgood := N20_1G.good (μ := -p.μ) (w := a.w (τ a)) hp.1 hp.2 hx
    by_cases hxe : x = 0 ∨ x = 2 * π
    · filter_upwards [ae_smallHits (μ := -p.μ) (w := a.w (τ a)) ⟨hp.1, hk⟩ hp.2 hc hxe, hgood]
        with r hr hr' _
      have htc : Continuous r.tip := continuousOn_univ.1 (by simpa [hr'.1] using hr'.2.1.1)
      exact mem_smallHits hr'.2.2.1 htc
        (fun t => hr'.2.1.2 t (by rw [hr'.1]; exact ENNReal.coe_lt_top)) hr
    · filter_upwards [h0] with r hr hc'
      rw [hsh, hr] at hc'
      exfalso
      apply hxe
      rcases hc' with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have h := ae_of_given_on_samples hG (E := E) (by
    have : E = (fun z => z.2) ⁻¹' {r : Radial |
        (r.oneGap 0 = 0 ∨ r.oneGap 0 = -(2 * π)) → r.W ∈ smallHits} := rfl
    rw [this]
    exact hE.preimage measurable_snd) hker
  filter_upwards [h, hP.2.1] with a ha hgen hX
  have hU : Continuous a.U := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    exact (hgen.1 (s + 1)).2.1.continuousAt (Iic_mem_nhds (lt_add_one s))
  obtain ⟨hWc, htc, hdg⟩ := N28_1RetainedPlane.inward_data hgen.1 hU (τ a)
  have hgap0 : (a.inward (τ a)).oneGap 0 = -a.X (τ a) := by
    simp only [Radial.oneGap, PlaneRay.inward, if_true, NNReal.coe_zero, add_zero]
    ring
  have hmem : (a.inward (τ a)).W ∈ smallHits := by
    refine ha ?_
    change (a.inward (τ a)).oneGap 0 = 0 ∨ (a.inward (τ a)).oneGap 0 = -(2 * π)
    rw [hgap0]
    rcases hX with h | h
    · exact Or.inl (by rw [h, neg_zero])
    · exact Or.inr (by rw [h]; rfl)
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, t, ht, hht⟩ := hmem n
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have htn : (t : ℝ) ≤ 1 / (n + 1) := by
    have := NNReal.coe_le_coe.2 ht.2
    push_cast at this
    exact this
  refine ⟨t, ht0, htn.trans_lt hn, ?_⟩
  rw [show N28_1TipCode.tipCode (a.inward (τ a)).W t = (a.inward (τ a)).tip t from
    congrFun (N28_1TipCode.tipCode_eq hWc htc hdg) t] at hht
  refine mem_sphere_zero_iff_norm.2 ?_
  have := abs_nonpos_iff.1 hht
  linarith

theorem access {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) : Access p := by
  intro τ hτ
  have hP := N21_3.rayLaw_planeLaw p hp
  filter_upwards [hP.2.1, (n23_1 p hp hk).1, ae_inward_hits hp hk hc hτ] with e he hl hh
  intro c u T hb hint hτT hinj
  obtain ⟨l, hlc, hli, hle⟩ := (hl (T + 1)).2.1
  exact room_of_hits he.1 hlc hli hle hb hτT hinj hint (hh hint.1)

end IGBlueprint.Lib.N28_2
