import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N27_5BankRegular
import IGBlueprint.Lib.N27_1_ArcSample

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE

/-! # Local arcs of flow lines from interior points

A sampled flow line has a local arc at every time, on every background which fits its seed. The line
may touch its past: the arc is taken near a time, and injectivity comes from the logarithmic lift. -/

namespace IGBlueprint.Lib

open IGBlueprint

/-- A sampled ray with `κ < 4` has a local arc at every live time. -/
theorem sample_arcs {Ω : Type} [MeasurableSpace Ω] {b : Background} {p : Seed} {P : Measure Ω}
    {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hp : p.good) (hq : p.q < 4)
    (hfits : b.fits p) (hS : RaySample b p P z θ h γ) (k θ' : ℝ) :
    ∀ᵐ x ∂P, ∀ s ∈ (Passage.ray b.U z (γ x) k θ').I,
      (Passage.ray b.U z (γ x) k θ').localArc s := by
  obtain ⟨hE, hR⟩ := N27_5.ae_rayReg hp hq hfits hS
  filter_upwards [hR] with x hx s hs
  exact ((N27_1.ArcSample (N27_1.ClockLog (N27_1.StageOrder hE hx.cons hx.cont) hE hx.stage)
    k θ').1.2.2.2.2.2 s hs).2

/-- A flow line from a point inside the half-plane has a local arc at every time. -/
theorem interior_arcs :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField), HasLawOn P h b.law →
    ∀ (z : ℂ) (θ : ℝ) (γ : Ω → Ray),
    RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ →
    ∀ᵐ ω ∂P, ∀ s ∈ (Passage.ray hWin z (γ ω) k θ).I, (Passage.ray hWin z (γ ω) k θ).localArc s := by
  intro Ω _ P _ k hk b hb h _ z θ γ hS
  exact sample_arcs (N26_1Fin.flow_good k hk) hk.2 (N43_1Fin.half_fits hb) hS k θ

/-- Flow lines of one field, on any background, have a local arc at every time. -/
theorem same_field_arcs {ι Ω : Type} [Countable ι] [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld b.U) (γ : Ω → ι → Ray)
    (hS : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i, ∀ s ∈ (Passage.ray b.U (z i) (γ x i) k (θ i)).I,
      (Passage.ray b.U (z i) (γ x i) k (θ i)).localArc s := by
  obtain ⟨hk, hfits, _, _, hR⟩ := hS
  exact ae_all_iff.2 fun i =>
    sample_arcs (N26_1Fin.flow_good k hk) hk.2 hfits (hR i) k (θ i)

end IGBlueprint.Lib
