import InteractingSLE.Spec.Wire.T14FnSeal
import InteractingSLE.Spec.Supplement.SB2EzClose

/-!
# Node 47.2, step `LawStep`: the walk facts of the first paper, closed

`walk_facts`: the proper walks and the normalized component charts (`WalkNormChartStatement`): the lift of the chart is
the one of the prefix charts of the walks. The first paper uses them inside its Theorem 1.4; here they are stated without hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N47_2FinLaw

open InteractingSLE InteractingSLE.Wire InteractingSLE.Theorem14

theorem launch_lift : SB.Lh.SB2LowerLaunchLiftStatement.{0} :=
  SB.Lk.sb2LowerLaunchLiftStatement_of_liftEx T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀
    (SB.Cg.sb2LowerTailLiftExStatement_of_rest T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀
      (SB.Lk.sb2LowerGeomRestV6 T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀ sb2LowerStartDataFamStatement)
      (SB.Cz.sb2LowerStageCanonStatement_closed T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀)
      (SB.Ch.sb2LowerRelPosWRootStatement_of_det T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀
        SB.Ro.sb2LowerRootDetWStatement_closed))

/-- **Both walks are proper simple curves, and each component between them has a chart whose lift is the one of the walks.** -/
theorem walk_facts : WalkCont.RightWalkProperRegStatement.{0} ∧ GW3SidedProof.LeftWalkProperRegStatement.{0} ∧
    WalkBdry.WalkNormChartStatement.{0} := by
  obtain ⟨hPR, hPL⟩ := walkProperRegStatements_of_thm12_thm13 T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀
  have hC := launch_lift
  have hfree := SB.Lk.lowerWalkLeftFreeStatement_of_thm12_thm13 T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀
  have hDS := sb4DistinctSeedLaunchTailRStatement_of_sb2LiftLe T14Asm7.h12 T14Asm7.h13 T14Asm7.h13₀ hC hPR hPL
  have hIA := sb4InitialArcLaunchTailRStatement_of_arcLift
    (SB.Lf.sb2ArcLaunchLiftStatement_of_lower T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀ hC hfree) hPR T14Asm7.h13
  obtain ⟨hDS', hIA'⟩ := SB.Ly.sb4RetainedTailStatements_of_launchRLe T14Asm7.hSB3 T14Asm7.h12 T14Asm7.h13 hDS hIA
  have hDSreg := SB.sb4DistinctSeedRegStatement_of_retainedTail hDS'
  have hIAreg := SB.sb4InitialArcRegStatement_of_retainedTail hIA'
  have hArc := WalkIntRunChron.walkPairArcDataStatement T14Asm7.h13 T14Asm7.h13₀
  exact ⟨hPR, hPL, walkNormChartStatement_of_sb4Reg_arcData_loc T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀
    T14Fn.gw2RootTestStatement_closed hDSreg hIAreg hArc
      (walkNormChartLocStatement_of_sb4Reg T14Asm7.h12 T14Asm7.h13 T14Asm7.h12₀ T14Asm7.h13₀
        T14Fn.gw2RootTestStatement_closed hDSreg hIAreg)⟩

end IGBlueprint.Lib.N47_2FinLaw
