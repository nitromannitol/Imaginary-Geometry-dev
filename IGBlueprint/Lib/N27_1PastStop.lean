import IGBlueprint.CompactExits

/-! Node 27.1 (board draft, igc-c2): **past-determined measurable stops are record stops.**

The ray cap step (`RayStep.ray_cap_step`) needs every chain stop to be an `exitStop` of the exit law:
a `RecordStop` for the absolute prefix, bounded by the exit time. `recordStop_of_past` reduces the
record property to two checkable facts:
* `τ` is measurable on `PlaneRay`;
* `τ` is past-determined: a.s., `τ e ≤ s ↔ τ (e.absolute s) ≤ s` for every `s`.

The witness event is `(absolute s)⁻¹' {τ ≤ s}`, as in Lib `N22_1.exit_time_recordStop`.
`exitStop_of_past` packages the result for an exit law. `PastDetermined` is the precise residue for
the cap stops (a pathwise statement plus measurability). -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace PastStop

/-- A stop is past-determined if `{τ ≤ s}` is read from the absolute prefix at `s`. -/
def PastDetermined (τ : PlaneRay → ℝ) (e : PlaneRay) : Prop :=
  ∀ s, τ e ≤ s ↔ τ (e.absolute s) ≤ s

/-- **A measurable past-determined stop is a record stop.** -/
theorem recordStop_of_past {P : Measure PlaneRay} {τ : PlaneRay → ℝ} (hτ : Measurable τ)
    (hpast : ∀ᵐ e ∂P, PastDetermined τ e) : RecordStop P PlaneRay.absolute τ := by
  refine ⟨hτ.aemeasurable, fun s => ?_⟩
  refine ⟨(fun e : PlaneRay => e.absolute s) ⁻¹' {e | τ e ≤ s},
    MeasurableSpace.measurableSet_comap.2 ⟨_, measurableSet_le hτ measurable_const, rfl⟩, ?_⟩
  filter_upwards [hpast] with e he
  exact he s

/-- **Exit stops from past-determined stops.** The past-determination is asked under the ray
marginal of the exit law, where the record property lives. -/
theorem exitStop_of_past {U V : Window} {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}
    (hτ : Measurable τ) (hpast : ∀ᵐ e ∂J.map Prod.fst, PastDetermined τ e)
    (hle : ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V) : exitStop V J τ :=
  ⟨recordStop_of_past hτ hpast, hle⟩

end PastStop

end IGBlueprint.Lib.N27_1
