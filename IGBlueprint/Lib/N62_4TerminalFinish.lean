import IGBlueprint.Lib.N62_4TerminalSelection
import IGBlueprint.Lib.N62_4ExteriorCollar
import IGBlueprint.S62TerminalData

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4

/-- Two actual equal terminal probes give the proper carrier subarcs in
the frozen conclusion, including their directions and canonical clocks. -/
theorem terminal_of_probe_agreement {k : ℝ} {A B : HeldStage} {r : ℝ}
    {F G : EndChart} {s : Side}
    (hF : F.sector r s pole) (hG : G.sector r s pole)
    (ha : A.X.path.Simple) (hb : B.X.path.Simple)
    {E : Set (Word × (Curve × HField))} {j : ℕ} {x y : ℝ}
    (hpa : FarProbeTest k E j A.w x A.X.path A.h)
    (hpb : FarProbeTest k E j B.w y B.X.path B.h)
    (hTraceA : (physicalProbe k A.w x A.h).trace⊆F.f '' EndChart.base r)
    (hTraceB : (physicalProbe k B.w y B.h).trace⊆G.f '' EndChart.base r)
    (hEq : (physicalProbe k A.w x A.h).map (F.inv r)=
      (physicalProbe k B.w y B.h).map (G.inv r)) :
    commonTerminal r A B F G := by
  obtain ⟨u,hu,v,hv,hAT,hBT,he⟩ := sector_holder_tails ha hb hpa.1 hpb.1
    hpa.2.2.2.1 hpb.2.2.2.1 hF.2.2.1 hG.2.2.1
    hF.2.2.2.1 hG.2.2.2.1 hTraceA hTraceB hEq
  exact ⟨u,hu,v,hv,⟨hAT,u,⟨hu.1.le,hu.2.le⟩,1,⟨hu.2.le,le_rfl⟩,rfl⟩,
    ⟨hBT,v,⟨hv.1.le,hv.2.le⟩,1,⟨hv.2.le,le_rfl⟩,rfl⟩,he⟩

end IGBlueprint.Lib.N62_4
