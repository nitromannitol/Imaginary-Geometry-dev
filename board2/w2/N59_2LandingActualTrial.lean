import IGBlueprint.Lib.N59_2CrosscutDirection
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N30_1Disk
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N17_2Window

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open QuantumZipper.CA (cayley bijOn_cayley_H)
namespace IGBlueprint.Lib.N59_2

theorem prefix_start_eq {A C : Curve} (hA : A.start=realPt 0)
    (h : A.Prefix C) : C.start=realPt 0 := by
  obtain ⟨t,ht,he⟩ := h
  rw [←he,N1_1J.part_start] at hA
  exact hA

end IGBlueprint.Lib.N59_2
