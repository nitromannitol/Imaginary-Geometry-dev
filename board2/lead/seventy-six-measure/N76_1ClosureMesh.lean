import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Finite nets of genuine positive-width indices also cover the metric
closure with the same closed mesh radius and the same cardinality. -/

set_option autoImplicit false
noncomputable section

open Set Metric Topology Filter
open scoped Classical

namespace IGBlueprint.Lib.N76_1ClosureMesh

/-- Transfer one finite closed mesh to the closure of its covered set. -/
theorem closure_mesh {X : Type*} [MetricSpace X] {A : Set X}
    (E : Finset X) (hE : ↑E⊆A) {δ : ℝ}
    (hcover : ∀ x∈A,∃ y∈E,dist y x≤δ) :
    ∃ L : Finset (closure A), L.card=E.card ∧ (∀ y∈L,y.val∈A) ∧
      ∀ x : closure A,∃ y∈L,dist y x≤δ := by
  classical
  let lift : {x // x∈E} ↪ closure A :=
    ⟨fun x=>⟨x.val,subset_closure (hE x.property)⟩,fun x y h=>Subtype.ext (congrArg (Subtype.val : closure A→X) h)⟩
  let L := E.attach.map lift
  have hclosed : IsClosed (⋃ e : {x // x∈E},closedBall e.val δ) :=
    isClosed_iUnion_of_finite fun _=>isClosed_closedBall
  have hA : A⊆⋃ e : {x // x∈E},closedBall e.val δ := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hcover x hx
    exact mem_iUnion.2 ⟨⟨y,hy⟩,mem_closedBall.2 (by rw [dist_comm];exact hxy)⟩
  refine ⟨L,by simp [L],?_,?_⟩
  · intro y hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.1 hy
    exact hE e.property
  · intro x
    obtain ⟨e,he⟩ := mem_iUnion.1 (closure_minimal hA hclosed x.property)
    refine ⟨lift e,Finset.mem_map.2 ⟨e,Finset.mem_attach _ _,rfl⟩,?_⟩
    change dist e.val x.val≤δ
    rw [dist_comm]
    exact mem_closedBall.1 he

/-- A sup-metric circle index controls both actual curve displacements
and smoothing width. -/
theorem curve_width_dist {T : Type*} [TopologicalSpace T]
    (x y : (BoundedContinuousFunction T ℂ)×ℝ) (t : T) :
    ‖x.1 t-y.1 t‖+|x.2-y.2|≤2*dist x y := by
  rw [Prod.dist_eq]
  have h1 := BoundedContinuousFunction.dist_coe_le_dist (f:=x.1) (g:=y.1) t
  rw [dist_eq_norm] at h1
  have h2 : |x.2-y.2|=dist x.2 y.2 := by rw [Real.dist_eq]
  rw [h2]
  linarith [h1,le_max_left (dist x.1 y.1) (dist x.2 y.2),le_max_right (dist x.1 y.1) (dist x.2 y.2)]

end IGBlueprint.Lib.N76_1ClosureMesh

#print axioms IGBlueprint.Lib.N76_1ClosureMesh.closure_mesh
#print axioms IGBlueprint.Lib.N76_1ClosureMesh.curve_width_dist
