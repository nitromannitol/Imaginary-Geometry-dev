import IGBlueprint.Lib.N20_1RestartEvent

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1Z

/-- Screening after the clipped antipodal visit remains available on any measurable
subevent read from the stopped history. -/
theorem measure_screen_on_stopped_history {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) {s T : ℝ≥0} (hst : s ≤ T)
    (hcont : ∀ᵐ r ∂OneRadial q ρ μ w x, Continuous r.oneGap)
    {M : Set Radial} (hM : MeasurableSet M) {p : ℝ≥0∞}
    (hMp : ∀ w', p ≤ OneRadial q ρ μ w' π M)
    {E : Set Hist} (hE : MeasurableSet E) :
    let P := OneRadial q ρ μ w x; let τ := levelStop π s T
    p * P {r | τ r < T ∧ r.past (τ r) ∈ E} ≤
      P {r | τ r < T ∧ r.past (τ r) ∈ E ∧ r.rest (τ r) ∈ M} := by
  dsimp only
  let P := OneRadial q ρ μ w x
  let τ := levelStop π s T
  let a := CircleWord.one w (w + x) ρ
  have hτ := recordStop_levelStop hcont π hst
  have hMk := RMk.markov_given hq hρ hx τ hτ
  have hlife : ∀ᵐ r ∂P, (τ r : ℝ≥0∞) < r.life :=
    (N20_1G.good hq (w := w) (μ := μ) hρ hx).mono fun _ hr => hr.1 ▸ ENNReal.coe_lt_top
  have hfull : P.restrict {r | (τ r : ℝ≥0∞) < r.life} = P :=
    Measure.restrict_eq_self_of_ae_mem hlife
  rw [show radial q μ (CircleWord.one w (w + x) ρ) = P from rfl, hfull] at hMk
  let A : Set (ℝ≥0 × Hist × CircleWord) := Iio T ×ˢ E ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Iio.prod (hE.prod MeasurableSet.univ)
  have h := hMk.2.2.2.2 A M hA hM
  have hre : (fun r : Radial => r.record a (τ r)) ⁻¹' A =
      {r | τ r < T ∧ r.past (τ r) ∈ E} := by ext r; simp [A, Radial.record]
  have he : {r : Radial | r.record a (τ r) ∈ A ∧ r.rest (τ r) ∈ M} =
      {r | τ r < T ∧ r.past (τ r) ∈ E ∧ r.rest (τ r) ∈ M} := by
    ext r
    simp [A, Radial.record, and_assoc]
  change P {r | r.record a (τ r) ∈ A ∧ r.rest (τ r) ∈ M} = _ at h
  rw [he, hre] at h
  rw [h, ← setLIntegral_const]
  refine lintegral_mono_ae ?_
  have hmem := hMk.1.nullMeasurable hA
  have hmem' : NullMeasurableSet {r | τ r < T ∧ r.past (τ r) ∈ E} P := hre ▸ hmem
  filter_upwards [ae_restrict_of_ae hcont, ae_restrict_mem₀ hmem'] with r hr hrt
  have hg := gap_eq_at_levelStop hr hrt.1
  change p ≤ radial q μ (r.atCut a (τ r)) M
  rw [N20_1Z.atCut_one, hg]
  exact hMp _

end IGBlueprint.Lib.N20_1
