import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A collection of local open chart regions around the graph
combines into a single open region. All derivative identities
are local and the continuous functions agree on overlaps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

structure RealChartRegion (T : ℝ≥0) (f d h j : ℝ≥0 → ℝ → ℝ) (V : ℝ≥0 × ℝ → ℝ)
    (O : Set (ℝ≥0 × ℝ)) : Prop where
  opened : IsOpen O
  value : ContinuousOn (fun p => f p.1 p.2) O
  velocity : ContinuousOn V O
  first : ContinuousOn (fun p => d p.1 p.2) O
  second : ContinuousOn (fun p => h p.1 p.2) O
  third : ContinuousOn (fun p => j p.1 p.2) O
  spatial : ∀ p∈O, HasDerivAt (f p.1) (d p.1 p.2) p.2 ∧
    HasDerivAt (d p.1) (2*h p.1 p.2) p.2 ∧ HasDerivAt (h p.1) (j p.1 p.2) p.2
  temporal : ∀ r : ℝ, 0<r → r<T → ∀ x, (r.toNNReal,x)∈O →
    HasDerivAt (fun t : ℝ => f t.toNNReal x) (V (r.toNNReal,x)) r

theorem exists_open_chart_region {T : ℝ≥0} {X : ℝ≥0 → ℝ}
    {f d h j : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    (hlocal : ∀ t∈Icc 0 T, ∃ O, (t,X t)∈O ∧ RealChartRegion T f d h j V O) :
    ∃ O, RealChartRegion T f d h j V O ∧ ∀ t∈Icc 0 T, (t,X t)∈O := by
  classical
  let J := Icc (0:ℝ≥0) T
  let A (t : J) := Classical.choose (hlocal t t.2)
  have hA (t : J) := Classical.choose_spec (hlocal t t.2)
  let O := ⋃ t : J, A t
  have ho (t : J) : RealChartRegion T f d h j V (A t) := (hA t).2
  have hopen (t : J) := (ho t).opened
  refine ⟨O,⟨isOpen_iUnion hopen,
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).value),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).velocity),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).first),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).second),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).third),?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨t,ht⟩ := mem_iUnion.1 hp
    exact (ho t).spatial p ht
  · intro r hr hrT x hx
    obtain ⟨t,ht⟩ := mem_iUnion.1 hx
    exact (ho t).temporal r hr hrT x ht
  · intro t ht
    exact mem_iUnion.2 ⟨⟨t,ht⟩,(hA ⟨t,ht⟩).1⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_open_chart_region
