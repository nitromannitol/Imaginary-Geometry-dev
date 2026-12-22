import IGBlueprint.Lib.N27_1CoverNest
import IGBlueprint.Lib.N27_1ExitChainStep
import IGBlueprint.Lib.N27_1History

/-! Node 27.1 (board draft, igc-c2): **cover-event membership at the stops of a ray.**

The radial-clock chain runs only while the frozen state lies in the cover event: off it, the
clock is `0` and the chain halts (`RadStop.clock`). With the canonical cover of
`CoverNest.exists_cover_of_valid`, every pre-exit frozen state of a generated, continuous ray
lies in the event, **provided its angle is in `(0, 2π)`** (`frz_mem_event`).

* Regularity is the ray itself.
* Continuity passes to the frozen ray (`absolute_mem_planeCont`).
* Before the exit time the tip lies in `V` (`ExitChainStep.eta_mem_of_lt_exitTime`), hence in
  `U` (`exitWindow`).

So the only input left for cover-event membership along the chain is **angle nondegeneracy at the
stops**: `X (σ n) ∈ (0, 2π)` whenever the stop precedes the exit (`AngleInterior`). It is not
a geometric statement about the cover. It is a property of the ray law at its cap stops. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CoverStop

/-- The cover property of `CoverNest.exists_cover_of_valid`. -/
abbrev Catches (cv : CapSelect.Cover) (V U : Window) : Prop :=
  ∀ {Gc : Curve × ℂ → Sph}, FieldRead.PrefixChartRead Gc → ∀ (ρ : ℝ) (x : ℝ × PlaneRay),
    RadCap.Reg x → x.2 ∈ N20_0.planeCont → x.2.η x.1 ∈ points V ∩ points U →
    CoverWords.angle x ∈ Ioo 0 (2 * π) → x ∈ cv.event Gc ρ

/-- **A pre-exit frozen state with nondegenerate angle lies in the cover event.** -/
theorem frz_mem_event {V U : Window} {cv : CapSelect.Cover} (hcv : Catches cv V U)
    {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) (ρ : ℝ) (hVU : exitWindow V U)
    {a : PlaneRay} (hg : a.generated) (hc : a ∈ N20_0.planeCont) {s : ℝ}
    (hs : s < a.exitTime V) (hX : a.X s ∈ Ioo 0 (2 * π)) :
    (s, a.absolute s) ∈ cv.event Gc ρ := by
  have hcs : a.absolute s ∈ N20_0.planeCont := absolute_mem_planeCont hc s
  refine hcv hGc ρ _ ⟨a, hg, hc, rfl⟩ hcs ?_ ?_
  · have h := ExitChainStep.eta_mem_of_lt_exitTime hg hVU.1 hs
    show (a.absolute s).η s ∈ points V ∩ points U
    rw [StopAgree.absolute_eta_of_le le_rfl]
    exact ⟨h, hVU.2.2.2 (subset_closure h)⟩
  · show (N20_0.planeContinuous (a.absolute s)).X s ∈ Ioo 0 (2 * π)
    rw [show N20_0.planeContinuous (a.absolute s) = a.absolute s from if_pos hcs,
      StopAgree.absolute_X_of_le le_rfl]
    exact hX

/-- Angle nondegeneracy at the pre-exit stops of a stop sequence. -/
def AngleInterior (V : Window) (σ : ℕ → PlaneRay → ℝ) (a : PlaneRay) : Prop :=
  ∀ n, σ n a < a.exitTime V → a.X (σ n a) ∈ Ioo 0 (2 * π)

/-- **Every pre-exit stop of a nondegenerate generated ray is in the cover event.** -/
theorem stops_mem_event {V U : Window} {cv : CapSelect.Cover} (hcv : Catches cv V U)
    {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) (ρ : ℝ) (hVU : exitWindow V U)
    {σ : ℕ → PlaneRay → ℝ} {a : PlaneRay} (hg : a.generated) (hc : a ∈ N20_0.planeCont)
    (hX : AngleInterior V σ a) (n : ℕ) (hs : σ n a < a.exitTime V) :
    RadStop.frz (σ n) a ∈ cv.event Gc ρ :=
  frz_mem_event hcv hGc ρ hVU hg hc hs (hX n hs)

/-- The canonical cover catches, for any valid nest. -/
theorem exists_catching_cover {N : Nest} (hN : N.valid) (V U : Window) :
    ∃ cv : CapSelect.Cover, cv.Valid N V U ∧
      (∀ i, cv.G i = CoverWords.wordSet (cv.T i) ∩ CapChainBare.farSet N (cv.T i)) ∧
      Catches cv V U :=
  CoverNest.exists_cover_of_valid hN V U

end CoverStop

end IGBlueprint.Lib.N27_1
