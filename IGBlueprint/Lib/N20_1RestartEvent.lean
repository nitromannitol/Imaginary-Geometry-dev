import IGBlueprint.Lib.N20_1Uniform
import IGBlueprint.Lib.N20_1LevelStop
import IGBlueprint.Lib.RMkFamily

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1ForceEvent N20_1Z OneLaw OneRad OneUnique

/-- The one-force path carries the prescribed initial force angle. -/
theorem ae_V_zero {q ρ μ w x : ℝ} (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.V 0 0 = w + x := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  rw [OneRadial, radial_eq_map hρ hx hB hBm hBc hB0]
  have hS : MeasurableSet {r : Radial | r.V 0 0 = w + x} :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_V))
      measurable_const
  refine (ae_map_iff (p := fun r => r.V 0 0 = w + x)
    (measurable_radProc (q := q) (μ := μ) (w := w) (x := x) hBm hBc hρ).aemeasurable hS).2 ?_
  filter_upwards [ae_fin_eq (q := q) (μ := μ) hB hBm hBc hρ hx] with ω hω
  simp [radProc, hω.1, build, cotInt_zero]

/-- Measurable screening as seen from the restarted path's own initial force point. -/
def screeningEvent (ε : ℝ) (domain : Prop) : Set Radial :=
  {r | r ∈ tipAvoid (cis (r.V 0 0)) ε ∧
    (domain → r ∈ domainAvoid (cis (r.V 0 0)) ε)}

theorem measurableSet_screeningEvent (ε : ℝ) (domain : Prop) :
    MeasurableSet (screeningEvent ε domain) := by
  classical
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  have hC : Measurable (fun r : Radial => cis (r.V 0 0)) :=
    hcis.measurable.comp ((measurable_pi_apply 0).comp
      ((measurable_pi_apply 0).comp measurable_V))
  by_cases hd : domain
  · simp only [screeningEvent, hd, true_implies]
    exact (measurableSet_tipAvoid_of_measurable hC ε).inter (measurableSet_domainAvoid_of_measurable hC ε)
  · simpa only [screeningEvent, hd, false_implies, and_true] using measurableSet_tipAvoid_of_measurable hC ε

theorem exists_screeningEvent {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ n : ℕ, ∃ p : ℝ≥0∞, 0 < p ∧ ∀ w : ℝ,
      p ≤ OneRadial q ρ μ w π (screeningEvent (1 / ((n : ℝ) + 1)) (ρ < avoid q)) := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  by_cases ha : ρ < avoid q
  · obtain ⟨n, p, hp, hs⟩ := exists_uniform_pos_jointAvoid (μ := μ) hq hρ ha
    refine ⟨n, p, hp, fun w => (hs w).trans (measure_mono_ae ?_)⟩
    filter_upwards [ae_V_zero (q := q) (μ := μ) (w := w) hρ hx] with r hr hmem
    exact ⟨by simpa only [hr] using hmem.1, fun _ => by simpa only [hr] using hmem.2⟩
  · obtain ⟨n, p, hp, hs⟩ := exists_uniform_pos_tipAvoid (μ := μ) hq hρ
    refine ⟨n, p, hp, fun w => (hs w).trans (measure_mono_ae ?_)⟩
    filter_upwards [ae_V_zero (q := q) (μ := μ) (w := w) hρ hx] with r hr hmem
    exact ⟨by simpa only [hr] using hmem, fun h => (ha h).elim⟩

/-- Reading the first visit through a clipped record stop gives the exact gap on
the event where the stop precedes its cap. -/
theorem gap_eq_at_levelStop {r : Radial} (hc : Continuous r.oneGap)
    {b : ℝ} {s T : ℝ≥0} (h : levelStop b s T r < T) :
    r.oneGap (levelStop b s T r) = b := by
  obtain ⟨u, hu, hu'⟩ := (levelStop_le_iff hc h).1 le_rfl
  have huT : u < T := hu.2.trans_lt h
  have hle : levelStop b s T r ≤ u := (levelStop_le_iff hc huT).2 ⟨u, ⟨hu.1, le_rfl⟩, hu'⟩
  rwa [le_antisymm hu.2 hle] at hu'

/-- A uniform probability bound from an antipodal start passes through the clipped
first visit, retaining the event that the cap was never reached. -/
theorem measure_rest_of_levelStop {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) {s T : ℝ≥0} (hst : s ≤ T)
    (hcont : ∀ᵐ r ∂OneRadial q ρ μ w x, Continuous r.oneGap)
    {M : Set Radial} (hM : MeasurableSet M) {p : ℝ≥0∞}
    (hMp : ∀ w', p ≤ OneRadial q ρ μ w' π M) :
    let P := OneRadial q ρ μ w x; let τ := levelStop π s T
    p * P {r | τ r < T} ≤ P {r | τ r < T ∧ r.rest (τ r) ∈ M} := by
  dsimp only
  let P := OneRadial q ρ μ w x
  let τ := levelStop π s T
  let a := CircleWord.one w (w + x) ρ
  have hMk := RMk.markov_given hq hρ hx τ (recordStop_levelStop hcont π hst)
  have hgood := N20_1G.good hq (w := w) (μ := μ) hρ hx
  have hlife : ∀ᵐ r ∂P, (τ r : ℝ≥0∞) < r.life := hgood.mono fun _ hr => hr.1 ▸ ENNReal.coe_lt_top
  have hfull : P.restrict {r | (τ r : ℝ≥0∞) < r.life} = P :=
    Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ r ∂P, r ∈ {r | (τ r : ℝ≥0∞) < r.life} from hlife)
  rw [show radial q μ (CircleWord.one w (w + x) ρ) = P from rfl, hfull] at hMk
  let A : Set (ℝ≥0 × Hist × CircleWord) := Iio T ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Iio.prod MeasurableSet.univ
  have h := hMk.2.2.2.2 A M hA hM
  have hre : (fun r : Radial => r.record a (τ r)) ⁻¹' A = {r | τ r < T} := by
    ext r
    simp [A, Radial.record, mem_Iio]
  have he : {r | r.record a (τ r) ∈ A ∧ r.rest (τ r) ∈ M} =
      {r | τ r < T ∧ r.rest (τ r) ∈ M} := by
    ext r
    simp [A, Radial.record]
  change P {r | r.record a (τ r) ∈ A ∧ r.rest (τ r) ∈ M} = _ at h
  rw [he, hre] at h
  rw [h, ← setLIntegral_const]
  refine lintegral_mono_ae ?_
  have hS := (recordStop_levelStop hcont π hst).1
  filter_upwards [ae_restrict_of_ae hcont, ae_restrict_mem₀ (hS.nullMeasurable measurableSet_Iio)]
    with r hr hrt
  have heq := gap_eq_at_levelStop hr hrt
  change p ≤ radial q μ (r.atCut a (τ r)) M
  rw [N20_1Z.atCut_one, heq]
  exact hMp _

end IGBlueprint.Lib.N20_1
