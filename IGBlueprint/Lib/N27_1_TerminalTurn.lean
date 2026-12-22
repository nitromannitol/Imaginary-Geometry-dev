import IGBlueprint.Lib.N27_1_CalibratedWall
import IGBlueprint.Lib.N27_1TubeIndex
import IGBlueprint.Lib.N27_1_BeforeWall
import IGBlueprint.Lib.N27_1_AlongWall
import IGBlueprint.Lib.N27_1_OuterAtTip
import IGBlueprint.Lib.N27_1_OuterTail
import IGBlueprint.Lib.N27_1_LaunchDiskData
import IGBlueprint.Lib.N27_1_ReceivingDisk
import IGBlueprint.Lib.N27_1_OpenLogExists
import IGBlueprint.Lib.N27_1_InnerPhase
import IGBlueprint.Lib.N27_1_ChartTurn
import IGBlueprint.Lib.N27_1_ContinueLog
import IGBlueprint.Lib.N27_1_AvoidsPast

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025
namespace Items

/-- IG 27.1 item 2: the turn at the receiving point. -/
theorem terminalTurn {k : ℝ} (hk : flowing k) : I2 k := by
  intro i s e r y f a h γ c t x' x hord hx
  obtain ⟨_,_,_,hsmall,_,_,_,_,_,_,_,_,_,_,hb,hd⟩ := h
  have hpre := beforeWall k hord
  obtain ⟨u,hu⟩ := alongWall hord hd
  obtain ⟨hs,hdown,hl,hn,hcont,hlo,hbase,ht,hne,hpast⟩ := id hpre
  have hex : Complex.exp (r.2.tipLog s) = r.2.η s := hbase ▸ hpast s le_rfl
  obtain ⟨ψ,ho⟩ := outerAtTip ht hne hex
  obtain ⟨hder,hmono⟩ := outerTail ho
  obtain ⟨g,δ,θ,hg⟩ := launchDiskData hd
  obtain ⟨hfar,hgerm⟩ := receivingDisk ht.1 hsmall hb.2.2.2.1 hg hx
  obtain ⟨q,hq⟩ := openLogExists hg hgerm hx.1
  obtain ⟨β,hβ,hβ0,he⟩ := innerPhase hg hq
  obtain ⟨hphys,hxend,hwind⟩ := chartTurn hg ht.1 hfar ho hq hβ he hx
  have hpath := continueLog hpre hu ho hq hphys
  have havoid := avoidsPast hpre ho
  obtain ⟨hlog,hpc,hpi,hd0,hα,hInf,_,hα0⟩ := ho
  obtain ⟨⟨O,hO,hsub,hqd⟩,hqi,hqn,hq0,hqm,_⟩ := hq
  obtain ⟨hcs,hcc,hcH,hc,hh,_⟩ := hu
  obtain ⟨Δ,hpos,hH,hΔ,hlift,harg⟩ :=
    CalibratedWall (k := k) (e := e) (y := (γ,0)) (x := x) (x' := x')
      (s := (s:ℝ)) (b := wallLog k γ) (c := u) rfl hs hdown hl hcs hcc hcH hn
      (hcont.mono (hdown _ hs)) hlo hx.1 hc hh hpc hlog.1 hpi hd0
      (hlog.2.2.2.2.2.trans hbase.symm) havoid hInf hder hmono hα hα0
      hO hsub hqd hqi hqn hq0 hqm hβ hβ0 hpath hxend hwind
  exact TubeIndex.wall_terminalIndex_of_tube e hpos hH hΔ hlift harg

end Items
end IGBlueprint.Lib.N27_1.Q025
