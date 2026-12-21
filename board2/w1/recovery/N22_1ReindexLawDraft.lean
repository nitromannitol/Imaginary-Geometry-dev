import IGBlueprint.Lib.N22_1Reindex
import IGBlueprint.Lib.N22_1AnchoredLift

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0

/-- Reindexing the absolute countable family at any deterministic past
cut leaves its entire intensity invariant. -/
theorem map_count_reindex {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {Q : Measure Ω} [SigmaFinite Q] {j : Ω→ℤ} (hj : Measurable j)
    {F : Ω×ℤ→Z} (hF : Measurable F) :
    (Q.prod Measure.count).map (fun z : Ω×ℤ=>F (z.1,z.2+j z.1))=(Q.prod Measure.count).map F := by
  have hm : Measurable (fun z : Ω×ℤ=>(z.1,z.2+j z.1)) := measurable_fst.prodMk (measurable_snd.add (hj.comp measurable_fst))
  change (Q.prod Measure.count).map (F ∘ (fun z : Ω×ℤ=>(z.1,z.2+j z.1)))=_
  rw [←Measure.map_map hF hm,count_reindex hj]

theorem map_count_fiber_ac {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {Q : Measure Ω} [SigmaFinite Q] {F : Ω×ℤ→Z} (hF : Measurable F) (i : ℤ) :
    (Q.map (fun z=>F (z,i))) ≪ (Q.prod Measure.count).map F := by
  have hle : (Measure.dirac i : Measure ℤ)≤Measure.count := by
    change Measure.dirac i≤Measure.sum Measure.dirac
    exact Measure.le_sum _ _
  have hle' : Q.prod (Measure.dirac i)≤Q.prod Measure.count := Measure.prod_mono le_rfl hle
  have h := (Measure.absolutelyContinuous_of_le hle').map hF
  rwa [Measure.prod_dirac,Measure.map_map hF measurable_prodMk_right] at h

/-- Consequently a stopping rule for the union of all absolute lifts is
a stopping rule for every component with fixed anchor index. -/
theorem recordStop_mono_ac {P Q : Measure PlaneRay} (hPQ : P≪Q) {τ : PlaneRay→ℝ}
    (hτ : RecordStop Q PlaneRay.absolute τ) : RecordStop P PlaneRay.absolute τ := by
  refine ⟨hτ.1.mono_ac hPQ,?_⟩
  intro t
  obtain ⟨B,hB,hEq⟩ := hτ.2 t
  exact ⟨B,hB,hPQ.ae_le hEq⟩

end IGBlueprint.Lib.N22_1
