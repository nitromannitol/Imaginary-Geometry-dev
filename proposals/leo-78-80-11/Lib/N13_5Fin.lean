import IGBlueprint.S12Data
import IGBlueprint.Lib.N13_5FinDom
import IGBlueprint.Lib.N13_5FinOne
import IGBlueprint.Lib.N13_3Fin
import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N14_4Coarsen
import IGBlueprint.Lib.GivenOutput

/-!
# Node 13.5: uniqueness under the two-sided update

`cond`: step 1, from the clause `Post` of node 12.2. `n13_5_post`: the node from `Post` alone, for one profile.
`n13_5_of`: the node from the frozen statement of node 12.2, which is the only hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_5Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- **Step 1.** -/
theorem cond (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hPost : Post k p) : Cond k p := by
  intro ν hν n hn
  obtain ⟨hP, hm⟩ := N13_4Fin.stat_facts hw hν
  obtain ⟨A, hA, hs⟩ := hν
  have hG := hPost ν A hA hs
  obtain ⟨pA, hAo, -, hK, -⟩ := hA
  have mo : Measurable Update.old := measurable_fst
  have md : Measurable Update.draws := measurable_fst.comp measurable_snd
  have ms : Measurable shields := N9_4Fin.measurable_shields
  have mΦ : Measurable fun u : Update => (u.old, shields u.draws) := mo.prodMk (ms.comp md)
  refine N13_3Fin.n13_3 k hk p hp hw n hn ν (A.map fun u => (u.old, shields u.draws))
    ((Measure.isProbabilityMeasure_map_iff mΦ.aemeasurable).2 pA) ?_ hm ?_ ?_
  · rw [Measure.map_map measurable_fst mΦ]; exact hAo
  · exact N14_1.given_map mΦ measurable_fst measurable_snd (N29_2.given_comp_output hK ms)
  · exact N14_1.given_map mΦ measurable_snd measurable_fst (N14_4.given_coarsen md mo ms hG)

/-- **Node 13.5 from one clause of node 12.2, for the same profile.** -/
theorem n13_5_post (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hPost : Post k p) :
    ∀ μ, p.stationary k μ ↔ μ = p.Q k := by
  have hQ : p.stationary k (p.Q k) := (N9_4Fin.n9_4_of N7_4Proof.n7_4 k p hk hp hw).2.1
  have hC := cond hk hp hw hPost
  exact of_steps (fun ν hν => (N13_4Fin.stat_facts hw hν).1) hQ hC (dom hk hp hw) (one hk hp hw (hC _ hQ) (clear_ev p))

/-- **Node 13.5 from node 12.2.** -/
theorem n13_5_of
    (h12_2 : ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
      ∀ (ν : Measure Curve) (A : Measure Update), p.stepLaw k ν A → A.map Update.new = ν →
        A.map Update.swap = A ∧ Given A Update.draws Update.old (p.redraw k ∘ shields))
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ μ, p.stationary k μ ↔ μ = p.Q k :=
  n13_5_post hk hp hw fun ν A hA hs => (h12_2 k hk p hp hw ν A hA hs).2

end IGBlueprint.Lib.N13_5Fin
