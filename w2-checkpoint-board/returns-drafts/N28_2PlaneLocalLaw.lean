import IGBlueprint.Lib.N28_2AbsoluteLaw
import IGBlueprint.Lib.N21_2FieldSequence

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The absolute restriction of the canonical plane representative has
an absolutely continuous law with respect to the absolute proper
Dirichlet reference on a compactly contained window. -/
theorem plane_local_ac {r : ℝ} (hr : 0 < r) {U V : Window}
    (hU : Greenian U) (hV : (points V).Nonempty) (hVU : insideCompactly V U)
    {m : ℂ → ℝ} (hm : Harmonic (points U) m) :
    ((Gauge.turns r).planeLaw ⊤ |>.map (restrictField (U := ⊤) V)) ≪
      (gffLaw U m).map (restrictField (U := U) V) := by
  let g := Gauge.turns r
  let μ := (gffLaw U m).map (restrictField (U := U) V)
  let ν := (g.planeLaw ⊤).map (restrictField (U := ⊤) V)
  have hVU' : V ≤ U := fun z hz => hVU.2 (subset_closure hz)
  have hUne : (points U).Nonempty := hV.mono hVU'
  have hpin := N25_2Pin.measurable_pin_turns hV hr
  have hrep := N21_2.measurable_rep hr
  have hres := N25_2.measurable_restrictField (U := ⊤) (V := V) le_top
  have htop : g.planeLaw ⊤ = (wpField r).map ModField.rep := by
    unfold Gauge.planeLaw
    change (wpField r).map (fun x => g.localize ⊤ x.rep) = _
    congr 1
    funext x
    change (reduceField r (restrictField ⊤ x.rep)).rep = x.rep
    rw [N21_2.restrictField_self,N21_2.reduce_rep hr]
  have hν : ν.map g.pin = g.planeLaw V := by
    dsimp only [ν]
    rw [htop,Measure.map_map hres hrep,Measure.map_map hpin (hres.comp hrep)]
    rfl
  have hμ : μ.map g.pin = g.properLaw U m V := by
    dsimp only [μ]
    rw [Measure.map_map hpin (N25_2.measurable_restrictField hVU')]
    rfl
  apply absolutelyContinuous_of_pin hV hr μ ν
  · intro n
    let ref := (gffLaw U fun _ => 0).map (restrictField (U := U) V)
    have href : Equivalent μ ref := N25_2.proper_equiv_ref hU.2 hm le_rfl hVU.1 hVU.2 hUne
    have hsh : Measurable (fun f : Fld V => shift f (n*r)) :=
      N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
    have hshift := N25_2.ref_shift_equiv hU.2 hUne hVU.1 hVU.2 (n*r)
    have hrefeq : ref = (gffLaw U fun _ => 0).map (restrictDist (D := U) V) := by
      dsimp [ref]
      congr 1
      funext x
      exact N25_2.restrictField_eq hVU' x
    rw [← hrefeq] at hshift
    exact (N25_2.equivalent_map hsh href).1.trans (hshift.1.trans href.2)
  · rw [hν,hμ]
    exact (N25_2.clause_one (g := g) hr hU hm hVU).2

end IGBlueprint.Lib.N28_2
