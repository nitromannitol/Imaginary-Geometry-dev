import IGBlueprint.Lib.N8_2Shield
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N17_2Raw

/-!
# Node 8.2: walks in the closed upper half, from the exact 7.3 premise (C1 board draft, not compiled)

* `N73`: the exact statement of the frozen `n7_3`, copied verbatim from IGBlueprint/S07.lean:35-45
  and universally quantified. S08 cannot import S07 (cycle), so 8.2 takes it as a premise.
* `mapsTo_chart`: a pocket chart of a chord maps `closure half` into `closure half`.
* `arc_inHalf`, `downArc_inHalf`: good passes have both arcs in `closure half`.
* `walksInHalf_of_n73`: the part `N8_2Root.WalksInHalf k`, from `N73` and the a.e. measurability of
  `bothPasses` (an explicit premise; see MATH-QUESTION-MEASURABILITY.md).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N8_2Half
open IGBlueprint IGBlueprint.Lib

/-- **The exact frozen statement of 7.3**, as a proposition. -/
def N73 : Prop :=
  ∀ (k : ℝ) (s : Side) (u : Wall) (hk : ordinary k) (hu : u.valid),
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W)

/-- A pocket chart of a chord maps the closed upper half into itself. -/
theorem mapsTo_chart {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    MapsTo p.chart (closure half) (closure half) := by
  have hcont : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hdom : onSphere p.dom ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, (N9_8.dom_subset hp hz).1, rfl⟩
  intro z hz
  have h1 : p.chart z ∈ closure (p.chart '' half) := hcont.image_closure ⟨z, hz, rfl⟩
  rw [N9_8.image_half hp] at h1
  exact closure_mono hdom h1

theorem arc_inHalf {p : Pass} (hp : p.good) : p.arc.trace ⊆ closure half := hp.2.1.2.2

theorem downArc_inHalf {p : Pass} (hp : p.good) (hd : p.down.good) :
    p.downArc.trace ⊆ closure half := by
  have hr : p.retained.ofChord p.arc := hp.2.2.2.2.1
  have hcont : ContinuousOn (p.retained.chart ∘ exchange) (closure half) :=
    (hr.2.2.2.2.1.1.1.2).comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  have hmaps : MapsTo (p.retained.chart ∘ exchange) (closure half) (closure half) :=
    (mapsTo_chart hr).comp N17_2Raw.mapsTo_exchange
  exact N17_2Comp.trace_map_subset isClosed_closure.isCompact (arc_inHalf hd) hcont hmaps
    isClosed_closure

theorem measurableSet_inHalf : MeasurableSet {ab : WalkPair | N8_2Shield.InHalf ab} := by
  have hK : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  exact (measurable_fst hK).inter (measurable_snd hK)

/-- **The directed walks of a valid wall lie in the closed upper half**, from the 7.3 premise and the
measurability of the pass pair. In the pinned Mathlib, `Measure.map` of a function that is not
a.e. measurable is a Dirac mass at an arbitrary point, so the measurability is needed here. The
frozen 7.3 does not supply it (see MATH-QUESTION-MEASURABILITY.md). -/
theorem walksInHalf_of_n73 (h73 : N73) {k : ℝ} (hk : ordinary k) (s : Side) {w : Wall}
    (hw : w.valid) (hmeas : AEMeasurable (bothPasses k s w) ((passWord k s w).field k)) :
    ∀ᵐ ab ∂directWalkLaw k s w, N8_2Shield.InHalf ab := by
  have hgood := (h73 k s w hk hw).2.2.1
  unfold directWalkLaw
  rw [ae_map_iff hmeas measurableSet_inHalf]
  filter_upwards [hgood] with h hh
  exact ⟨arc_inHalf hh.1, downArc_inHalf hh.1 hh.2.1⟩

end IGBlueprint.Lib.N8_2Half
