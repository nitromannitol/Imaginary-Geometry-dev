import IGBlueprint.Lib.N3_2BankDomain
import IGBlueprint.Lib.N5_3MarkedChart
import IGBlueprint.Lib.N4_5ZV
import InteractingSLE.GFF.LocalSets.SubdomainCov
import InteractingSLE.GFF.LocalSets.Prop39

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N4_5K InteractingSLE LocalSets QuantumZipper

/-- A holder component untouched by its pasted neighbor is also a
component of the full union complement. Thus both conditional Green
covariances are exactly the same on each test in that pocket. -/
theorem untouched_covariance {c y : Curve} {s : Side} (hy : Pasted c y s)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side≠s) (φ : HTest)
    (hφ : tsupport φ⊆points p.dom) :
    zeroGFFTestCov (offTr c) φ φ =
      zeroGFFTestCov (QuantumZipper.H\(c.finiteTrace∪y.finiteTrace)) φ φ := by
  let U := QuantumZipper.H\c.finiteTrace
  let V := QuantumZipper.H\(c.finiteTrace∪y.finiteTrace)
  let C := points p.dom
  obtain ⟨z,hz,hC⟩ := hp.2.2.2.1
  have hCo : IsOpen C := p.dom.isOpen
  have hUo : IsOpen U := QuantumZipper.isOpen_H.sdiff (isClosed_finiteTrace c)
  have hVo : IsOpen V := QuantumZipper.isOpen_H.sdiff ((isClosed_finiteTrace c).union (isClosed_finiteTrace y))
  have hCU : C⊆U := by change points p.dom⊆IGBlueprint.H\c.finiteTrace; rw [hC]; exact connectedComponentIn_subset _ _
  have hCV : C⊆V := by
    intro w hw
    refine ⟨(hCU hw).1,?_⟩
    rintro (hc|hy')
    · exact (hCU hw).2 hc
    · exact (disjoint_left.1 (pasted_avoids_opposite hy hp hs)) hy' ⟨w,hw,rfl⟩
  have hcompU (w : ℂ) (hw : w∈C) : connectedComponentIn U w⊆C := by
    have he : connectedComponentIn U w=connectedComponentIn U z := (connectedComponentIn_eq (hC ▸ hw)).symm
    change connectedComponentIn (IGBlueprint.H\c.finiteTrace) w⊆points p.dom
    rw [hC]
    change connectedComponentIn U w⊆connectedComponentIn U z
    exact he.subset
  have hcompV (w : ℂ) (hw : w∈C) : connectedComponentIn V w⊆C :=
    (connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)).trans (hcompU w hw)
  have h1 := zeroGFFTestCov_eq_of_isClopen hUo sdiff_subset hCo hCU
    (isOpen_diff_of_forall_connectedComponentIn_subset hUo hcompU) φ hφ
  have h2 := zeroGFFTestCov_eq_of_isClopen hVo sdiff_subset hCo hCV
    (isOpen_diff_of_forall_connectedComponentIn_subset hVo hcompV) φ hφ
  exact h1.trans h2.symm

/-- The test belongs to the pocket with a given measurable incident mark
when its compact support is contained in the component of a fixed
interior anchor read from the chart. This is a Borel holder event. -/
def untouchedTestEvent (s : Side) (n j : ℕ) (φ : HTest) (c : Curve) : Prop :=
  markValid c n ∧ markedSide n≠s ∧
    bankInverseValue (markChart n c,TopologicalSpace.denseSeq ℂ j)∈IGBlueprint.H ∧
    tsupport φ⊆connectedComponentIn (offTr c : Set ℂ) (TopologicalSpace.denseSeq ℂ j)

theorem measurable_untouchedTestEvent (s : Side) (n j : ℕ) (φ : HTest) :
    MeasurableSet {c : Curve | untouchedTestEvent s n j φ c} := by
  exact (measurable_markValid n).inter ((MeasurableSet.const _).inter
    ((measurable_bankInverseValue.comp ((measurable_markChart n).prodMk measurable_const))
      N1_1.isOpen_H.measurableSet |>.inter
      (N4_5ZV.measurableSet_compact_subset_component φ.hasCompactSupport _)))

theorem untouchedTestEvent_spec {s : Side} {n j : ℕ} {φ : HTest} {c : Curve}
    (hc : c.Simple ∧ halfChord c) (h : untouchedTestEvent s n j φ c) :
    ∃ p : Pocket,p.ofChord c ∧ p.side≠s ∧ tsupport φ⊆points p.dom := by
  let p := incident c (rationalMark n)
  have hp := (marked_incident_spec hc h.1).1
  have hs : p.side≠s := (marked_incident_side hc h.1).trans_ne h.2.1
  have hmem := (bankInverseValue_actual hp (markChart_spec hc h.1) _).1.1 h.2.2.1
  obtain ⟨z,hz,hC⟩ := hp.2.2.2.1
  have he : connectedComponentIn (offTr c : Set ℂ) (TopologicalSpace.denseSeq ℂ j)=points p.dom := by
    rw [coe_offTr,hC]
    exact (connectedComponentIn_eq (hC ▸ hmem)).symm
  exact ⟨p,hp,hs,he ▸ h.2.2.2⟩

theorem untouchedTestEvent_cover {s : Side} {φ : HTest} {c : Curve}
    (hc : c.Simple ∧ halfChord c) {p : Pocket} (hp : p.ofChord c) (hs : p.side≠s)
    (hφ : tsupport φ⊆points p.dom) :
    ∃ n j : ℕ,untouchedTestEvent s n j φ c := by
  obtain ⟨n,hp',he⟩ := rational_incident_cover hc hp
  let q := incident c (rationalMark n)
  have hm : markValid c n := fun h=>disjoint_left.1 hp'.1.2.2.2.2.2.2.1 hp'.2.1 h
  have hs' : q.side=p.side := side_eq_of_pocket_region hp'.1 hp (congrArg onSphere he)
  have hn : (points p.dom).Nonempty := by
    obtain ⟨z,hz,hC⟩ := hp.2.2.2.1
    exact ⟨z,hC.symm ▸ mem_connectedComponentIn hz⟩
  obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open p.dom.isOpen hn
  have hj' : TopologicalSpace.denseSeq ℂ j∈q.dom := he.symm ▸ hj
  obtain ⟨z,hz,hC⟩ := hp.2.2.2.1
  have hcomp : connectedComponentIn (offTr c : Set ℂ) (TopologicalSpace.denseSeq ℂ j)=points p.dom := by
    rw [coe_offTr,hC]
    exact (connectedComponentIn_eq (hC ▸ hj)).symm
  exact ⟨n,j,hm,(marked_incident_side hc hm).symm.trans_ne (hs'.symm ▸ hs),
    (bankInverseValue_actual hp'.1 (markChart_spec hc hm) _).1.2 hj',hcomp.symm ▸ hφ⟩

end IGBlueprint.Lib.N3_2
