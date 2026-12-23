import IGBlueprint.Lib.N30_5FinDefs
import IGBlueprint.Lib.N30_2FinG
import IGBlueprint.Lib.N25_1FinPin

/-!
# Node 30.5: the field of a run is a.e. measurable, also with complete requests
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- The field of a run is a.e. measurable, also with complete requests. -/
theorem aemeasurable_field {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (hsm : AEMeasurable r.s P) :
    AEMeasurable r.field P := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  have hh : AEMeasurable r.h P := hs.2.2.2.2.2.1.1
  obtain ⟨F, hF, hFe⟩ := N30_2FinG.exists_state d.b.U d.z (n := n) m
  have h2 : Measurable fun j : ℤ => -(j : ℝ) * d.p.r := measurable_of_countable _
  have h3 : AEMeasurable (fun x => (F (r.γ x, r.s x)).2.1) P :=
    (measurable_fst.comp (measurable_snd.comp hF)).comp_aemeasurable (hγ.prodMk hsm)
  refine (N25_1Fin.measurable_shift.comp_aemeasurable (hh.prodMk (h2.comp_aemeasurable h3))).congr ?_
  filter_upwards [hrg] with x hx
  show shift (r.h x) (-((F (r.γ x, r.s x)).2.1 : ℝ) * d.p.r) = shift (r.h x) (-(r.origin x : ℝ) * d.p.r)
  rw [hFe _ (N30_2FinG.gfam_of_rg hx) _]
  rfl

end IGBlueprint.Lib.N30_5Fin
