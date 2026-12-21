import IGBlueprint.Lib.N42_1Spec
import IGBlueprint.Lib.N42_1UniformTermination
import IGBlueprint.Lib.N42_1CompleteFlag
import IGBlueprint.Lib.N42_1Sampler

/-! Assemble the exact outward theorem from the finite-stage geometric
invariant, actual progress and all finite conditional laws. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N42_1Complete

open N42_1UniformTermination N42_1Result N42_1CompleteFlag

/-- Geometry of every literal finite stage, including its actual done
flag. The two last fields are the exact history and height conclusions
required by the numbered theorem. -/
def StageGeometry (k : ℝ) (b : Steps) (u : BoundaryPlan) (c : Outward) : Prop :=
  let q := c.state.past
  q.start=pt 0 ∧ q.trace⊆closure half ∧ (q.Nontrivial→q.Simple) ∧ N42_1Spec.recordsOnly q ∧
    (c.state.done=true→q.finish=pole) ∧ N42_1Spec.avoidsVertices c k u ∧
    (c.state.done=false→N42_1Spec.heights c k b u)

/-- The progress bound is applied to the actual finite sequence, with
the through flag supplying the pole in a complete program. -/
theorem works_of_stages {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}
    (hgeom : ∀ n,StageGeometry k b u (Outward.atStage k b u h n))
    (hEnd : (Outward.atStage k b u h (2*(u.length+b.changes.card+1))).ended u) :
    N42_1Spec.works k b u h := by
  let N := 2*(u.length+b.changes.card+1)
  have hresult := result_eq_atStage hEnd
  obtain ⟨hstart,htrace,hsimple,hrecords,hfinish,-,-⟩ := hgeom N
  unfold N42_1Spec.works
  rw [hresult]
  refine ⟨hEnd,hstart,htrace,hsimple,hrecords,?_,?_⟩
  · intro hu
    exact hfinish (done_of_ended hu h N hEnd)
  · intro n
    exact (hgeom n).2.2.2.2.2.2

/-- Exact reduction of the root to the simultaneously verified finite
geometry, finite progress and cut-law induction. -/
theorem n42_1_of_stages (k : ℝ) (b : Steps) (u : BoundaryPlan)
    (hgeom : ∀ᵐ h ∂b.law, ∀ n,StageGeometry k b u (Outward.atStage k b u h n))
    (hp : ∀ᵐ h ∂b.law, ∀ n, let c := Outward.atStage k b u h n
      let d := Outward.atStage k b u h (n+1)
      let e := Outward.atStage k b u h (n+2)
      ¬c.ended u → d.ended u ∨ rank b u d<rank b u c ∨ e.ended u ∨ rank b u e<rank b u c)
    (hStage : ∀ n,N42_1Spec.cutLaw k b (fun h=>Outward.atStage k b u h n)) :
    Sampler sampleStage ∧ (∀ᵐ h ∂b.law,N42_1Spec.works k b u h) ∧
      N42_1Spec.cutLaw k b (Outward.result k b u) ∧
      ∀ n,N42_1Spec.cutLaw k b (fun h=>Outward.atStage k b u h n) := by
  have hEnd := hp.mono fun h hh=>uniform_end hh
  refine ⟨N42_1Sampler.sampler_sampleStage,?_,result_cutLaw hEnd hStage,hStage⟩
  filter_upwards [hgeom,hEnd] with h hg he
  exact works_of_stages hg he

end IGBlueprint.Lib.N42_1Complete

#print axioms IGBlueprint.Lib.N42_1Complete.works_of_stages
#print axioms IGBlueprint.Lib.N42_1Complete.n42_1_of_stages
