import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.Steps79
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr05
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr16
import IGBlueprint.Lib.N79_1Dkr30
import IGBlueprint.Lib.N79_1Dkr34
import IGBlueprint.Lib.N79_1Dkr41
import IGBlueprint.Lib.N79_1Dkr42

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 39759 to 39855. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from GrownFall.lean -/
section
set_option autoImplicit false

/-! GrownFall, weak form: a cut grown along a whole curve has a modulus which is not larger than the modulus
of a cut grown along an initial piece of it. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal Classical

namespace IGBlueprint.GrownFallWeak
open IGBlueprint IGBlueprint.Lib

/-- The trace of the stub continued along a curve of the closed strip which starts at the driver. -/
theorem grown_trace (I : AnnularCut) (hI : I.marked) (B : Curve) (h0 : B.start = I.start false)
    (htr : B.trace ⊆ I.strip ∪ I.base) :
    (I.stub.join (B.map (I.logPoint ∘ value))).trace = I.stub.trace ∪ (I.logPoint ∘ value) '' B.trace := by
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hstr : ∀ p ∈ B.trace, ∃ z : ℂ, p = pt z ∧ z.re ∈ Icc 0 I.modulus := by
    intro p hp
    rcases htr hp with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, e.symm, hz.1.le, hz.2.le⟩
    · exact ⟨z, e.symm, by rw [hz]; exact ⟨le_rfl, hm.le⟩⟩
  have hK := IGBlueprint.Lib.N27_3Fin.isCompact_trace B
  have hfc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    refine sI.cont.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨z, rfl, -⟩ := hstr p hp
      exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
    · obtain ⟨z, rfl, hz⟩ := hstr p hp
      exact hz
  have hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start := by
    rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, h0]
    exact hI.2.2.2.2.2.1.symm
  rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjoin, IGBlueprint.QGrow.trace_map' B _ hfc]

/-- **GrownFall, weak form.** The hypotheses on `J` and `J'` are the words of `Grown I A s J` and
`Grown I (A.part 0 v) s' J'`. Neither `A.Simple` nor `I.separated` is used. -/
theorem grownFall (I : AnnularCut) (hI : I.marked) (A : Curve) (h0 : A.start = I.start false)
    (htr : A.trace ⊆ I.strip ∪ I.base) (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) (s s' : ℝ) (J J' : AnnularCut)
    (hJ : J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
      I.stub.StrictPrefix J.stub ∧ J.stub = I.stub.join (A.map (I.logPoint ∘ value)) ∧ I.grownAlong A J)
    (hJ' : J'.outer = I.outer ∧ J'.marked ∧ J'.modulus = s' ∧ J'.time > I.time ∧
      I.stub.StrictPrefix J'.stub ∧ J'.stub = I.stub.join ((A.part 0 v).map (I.logPoint ∘ value)) ∧
      I.grownAlong (A.part 0 v) J') : s ≤ s' := by
  obtain ⟨ho, hm, hmod, -, -, hst, -⟩ := hJ
  obtain ⟨ho', hm', hmod', -, -, hst', -⟩ := hJ'
  have hsub : (A.part 0 v).trace ⊆ A.trace := by
    rw [IGBlueprint.Lib.N15_1.trace_part A le_rfl hv.1.le hv.2.le]
    exact image_mono (Icc_subset_Icc_right hv.2.le)
  have hB0 : (A.part 0 v).start = I.start false := by
    rw [IGBlueprint.Lib.N31_6.start_part]
    exact h0.trans (by rfl)
  have hsubst : J'.stub.trace ⊆ J.stub.trace := by
    rw [hst, hst', grown_trace I hI A h0 htr, grown_trace I hI _ hB0 (hsub.trans htr)]
    exact union_subset_union_right _ (image_mono hsub)
  have hfill : J'.fill ⊆ J.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 hsubst))
  obtain ⟨F, hF, -⟩ := IGBlueprint.QGrow.cut_ringMap J hm
  obtain ⟨F', hF', -⟩ := IGBlueprint.QGrow.cut_ringMap J' hm'
  rw [ho] at hF
  rw [ho'] at hF'
  rw [← hmod, ← hmod']
  exact IGBlueprint.Root79Transport.le_modulus hF' hF (image_mono (preimage_mono hfill))

end IGBlueprint.GrownFallWeak

end

end

/-! ### from Join.lean -/
section
set_option autoImplicit false

/-! **CutRef** of node 79.1, joined: every supplier is a proved theorem. -/
noncomputable section
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute

namespace IGBlueprint.CutRefJoin

theorem cutRef (p : PairParameters) (hp : p.good) : IGBlueprint.RefRoot.CutRef p := by
  have hgl : IGBlueprint.CutRefDriver.RefGlue p := fun I hI hs =>
    IGBlueprint.QLines.ref_glue p I hp hI hs hI.2.2.2.2.2.2.2.1
  have hfm : IGBlueprint.CutRefRoot.ForceMem p := fun I hI hs ht =>
    have h := IGBlueprint.QLines.ref_force_mem hI ht
    ⟨h.1, h.2 hs⟩
  refine IGBlueprint.CutRefField.cutRef_of_forceAngle p hp hgl hfm ?_ ?_ ?_
    (IGBlueprint.ForceAngleC3.force_angle p hp hgl hfm)
  · exact fun I hI => (IGBlueprint.CutRoute.stripChart_marked I hI).2.2
  · exact fun I hI hs => IGBlueprint.CutRoute.reachAll_marked I hI hs
  · intro I hI _ A _ h0 htr v hv s s' J J' hJ hJ'
    exact IGBlueprint.GrownFallWeak.grownFall I hI A h0 htr v hv s s' J J' hJ hJ'

/-- The first line of 79.1 with `CutRef` supplied: `linesGiven` and `RefFollowsS` are left. -/
theorem remainderFull_one_of_lines (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hrf : IGBlueprint.RefRoot.RefFollowsS p) : IGBlueprint.Root79Transport.RemainderFull p false :=
  IGBlueprint.Cut79.remainderFull_one p hp hL (cutRef p hp) hrf

end IGBlueprint.CutRefJoin

end

end
