import IGBlueprint.Lib.N27_4_LinkFacts
import IGBlueprint.Lib.N27_4_SlitDefs
import IGBlueprint.Lib.N27_4_JointSet
import IGBlueprint.Lib.N27_4_CutLaunch
import IGBlueprint.Lib.N27_4_HistRead
import IGBlueprint.Lib.StrongMarkovWord

/-! The transition map at a cut is observable (Node 27.4, card 158). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem measurable_cutTransition {Ω : Type} [MeasurableSpace Ω] {a : Ω → Stage}
    (ha : Measurable a) (hg : ∀ ω, InnerStage (a ω)) {s : ℝ≥0} {f : Ω → ℂ → ℂ}
    (hm : ∀ z ∈ H, Measurable fun ω => f ω z)
    (hf : ∀ ω, MapsTo (f ω) H (H \ fillH ((a ω).track s))) (x : ℝ) :
    ∀ z ∈ H, Measurable fun ω => cutTransition (a ω) s (f ω) x z := by
  intro z hz
  obtain ⟨d1, d2, d3, -⟩ := jointSet_data ha ha hg hg s s
  have hu : ∀ ω, jointSet (a ω) (a ω) s s = (a ω).track s := fun ω => union_self _
  have hG := (measurable_gridLim (F := fun ω ζ => hullMap (jointSet (a ω) (a ω) s s) ζ)
    (fun ζ => measurable_hullMap d1 d2 d3 ζ)).comp
      (measurable_id.prodMk (hm _ (add_real_mem_H (x := x) hz)))
  have hW : Measurable fun ω => (a ω).W s :=
    (measurable_pi_apply s).comp (StrongMarkov.measurable_W.comp ha)
  have e : (fun ω => cutTransition (a ω) s (f ω) x z) = fun ω =>
      gridLim (hullMap (jointSet (a ω) (a ω) s s)) (f ω (z + (x : ℂ))) - ((a ω).W s : ℂ) := by
    funext ω
    have h1 := hf ω (add_real_mem_H (x := x) hz)
    have h2 : IsHPHull (fillH ((a ω).track s)) := link_hull (hg ω) s
    have h3 := gridLim_eqOn (F := hullMap ((a ω).track s))
      (g := ConformalImage.mapOut (fillH ((a ω).track s))) h2.isOpen (fun ζ hζ => if_pos hζ)
      (ConformalImage.isMapOut_mapOut h2).1.1.continuousOn h1
    change cutTransition (a ω) s (f ω) x z =
      gridLim (hullMap (jointSet (a ω) (a ω) s s)) (f ω (z + (x : ℂ))) - ((a ω).W s : ℂ)
    rw [hu ω]
    exact (congrArg (fun q : ℂ => q - ((a ω).W s : ℂ)) h3).symm
  rw [e]
  exact hG.sub (Complex.measurable_ofReal.comp hW)

end IGBlueprint.Lib.N27_4
