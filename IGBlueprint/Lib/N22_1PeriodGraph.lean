import IGBlueprint.Lib.N22_1ReindexLaw
import IGBlueprint.Lib.N21_2AnchorRestrict

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2

/-- A graph for all integer lifts of a local field gives a single Borel
graph over its period quotient on the original entrance sample. -/
theorem period_graph_of_all_lifts {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {Q : Measure Ω} [SigmaFinite Q] {U : Window} {r : ℝ} (hr : 0<r)
    (φ : Test U) (hφ : mass φ=1) {F : Ω→Fld U} (hF : Measurable F)
    {A : Ω→X} {g : Fld U→X} (hg : Measurable g)
    (hGraph : ∀ᵐ z∂Q.prod (Measure.count : Measure ℤ),g (shift (F z.1) ((z.2:ℝ)*r))=A z.1) :
    Recovers Q (fun x=>reduceField r (F x)) A := by
  have hEach (i : ℤ) : ∀ᵐ x∂Q,g (shift (F x) ((i:ℝ)*r))=A x := by
    have hac := map_count_fiber_ac (Q:=Q) (F:=id) measurable_id i
    rw [Measure.map_id] at hac
    exact ae_of_ae_map measurable_prodMk_right.aemeasurable (hac.ae_le hGraph)
  let f (H : ModField U r) := g H.rep
  have hf : Measurable f := hg.comp (measurable_rep_window hr hφ)
  refine ⟨((show Measurable (reduceField (U:=U) r) from fun _ h=>h).comp hF).aemeasurable,f,hf,?_⟩
  filter_upwards [ae_all_iff.2 hEach] with x hx
  change g (reduceField r (F x)).rep=A x
  rw [rep_reduce_window hr hφ]
  exact hx (-⌊F x (unitTest U)/r⌋)

end IGBlueprint.Lib.N22_1
