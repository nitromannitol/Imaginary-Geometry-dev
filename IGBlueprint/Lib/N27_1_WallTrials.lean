import IGBlueprint.S27ArrivalData
import IGBlueprint.S25Interior
import IGBlueprint.S22
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.Lib.N25_6ExitGroundedKernel
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1_SelectLabels
import IGBlueprint.Lib.N27_1_SelectKernel
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.S25Bank
import IGBlueprint.S24Data
import IGBlueprint.Lib.N37_3MushParams
import IGBlueprint.Lib.N27_1_FirstClear
import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_StageLog
import IGBlueprint.Lib.N27_1_WallStage
import IGBlueprint.Lib.N27_1_FullGround
import IGBlueprint.Lib.N27_1_RecordBanks
import IGBlueprint.Lib.N27_1_RecordTurns
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_WallReady
import IGBlueprint.Lib.N27_1_MatchedObs
import IGBlueprint.Lib.N27_1_CrosscutWindow
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N27_1MarkedExit
import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1Interfaces
import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1_CalibratedWall
import IGBlueprint.Lib.N27_1TubeIndex
import IGBlueprint.Lib.N27_1_tip_im_eq_extQ
import IGBlueprint.Lib.N27_1_LiveLift
import IGBlueprint.Lib.N27_1Half01
import IGBlueprint.Lib.N27_1Half03
import IGBlueprint.Lib.N27_1Half05
import IGBlueprint.Lib.N27_1Half06
import IGBlueprint.Lib.N27_1Half07
import IGBlueprint.Lib.N27_1Half08
import IGBlueprint.Lib.N27_1Half09
import IGBlueprint.Lib.N27_1Half12
import IGBlueprint.Lib.N27_1Half13
import IGBlueprint.Lib.N27_1_MatchedWindow
import IGBlueprint.Lib.N27_1_TerminalTurn
import IGBlueprint.Lib.N27_1_WallBorel
import IGBlueprint.Lib.N27_1_SeparatedStage
import IGBlueprint.Lib.N27_1_RecordCut
import IGBlueprint.Lib.N27_1_TwoEndsAtCut
import IGBlueprint.Lib.N27_1_ActualApproach
import IGBlueprint.Lib.N27_1_CalibratedLaunch
import IGBlueprint.Lib.N27_1_ShiftPlacement
import IGBlueprint.Lib.N27_1_ShiftLaunch

/-! # Node 27.1, items 1, 4 and 6: the wall trials

The assembly of the first half of the node from its proved pieces: a ready record is selected (item 1),
one observation is compared with the wall word on the matched window (items 3 and 4), and the landing
of the word is read back as a wall trial (item 6). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut

theorem kernelNull {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {F : Ω → X} {Q : Kernel X Ω} (hQ : Given P F id Q)
    {B : Set Ω} (hB : MeasurableSet B) (h0 : P B = 0) :
    ∀ᵐ r ∂P.map F, Q r B = 0 := by
  obtain ⟨hF, -, -, -, heq⟩ := hQ
  have h := heq univ B MeasurableSet.univ hB
  simp only [mem_univ, true_and, id_eq, setOf_mem_eq, preimage_univ,
    Measure.restrict_univ, h0] at h
  have h' := (lintegral_eq_zero_iff' ((Q.measurable_coe hB).comp_aemeasurable hF)).1 h.symm
  exact (ae_map_iff hF (Q.measurable_coe hB (measurableSet_singleton 0))).2 h'

theorem firstHalf (k : ℝ) (hk : flowing k) (one : I1 k) (four : I4 k) (five : I5 k) :
    ∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J := by
  intro e J hJ h0
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hJ 0 h0
  have hsub : Ioo (-d) d ⊆ J := by
    intro x hx
    apply hball
    rw [Real.ball_eq_Ioo]
    simpa using hx
  suffices h : Positive (wallLaw k e) (wallSet k e (Ioo (-d) d)) by
    rw [wallTrial_iff]
    obtain ⟨B, hB, hsubB, hpos⟩ := h
    refine ⟨B, hB, hsubB.trans ?_, hpos⟩
    intro y hy
    obtain ⟨h1, h2, x, hx, rest⟩ := hy
    exact ⟨h1, h2, x, hsub hx, rest⟩
  obtain ⟨W, hW, hWe⟩ := five e d hd
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hWe)
  by_cases hmass : wallLaw k e W = 0
  swap
  · refine ⟨W \ N, hW.diff hNm, ?_, ?_⟩
    · intro x hx
      by_contra hc
      exact hx.2 (hNsub (show ¬ (x ∈ W ↔ x ∈ wallSet k e (Ioo (-d) d)) from
        fun h => hc (h.1 hx.1)))
    · rw [measure_sdiff_null hN0]
      exact pos_iff_ne_zero.2 hmass
  exfalso
  choose Q hQm hQ ht using four e d hd
  obtain ⟨i, s, r, hready, hW0, hNr, h3⟩ := one e
    (fun i s r => Q i s r W = 0 ∧ Q i s r N = 0 ∧
      (Ready i s k e r →
        ∃ (y : ℝ) (obs : Window) (f : ℂ → ℂ) (a : ℂ → ℝ) (Jo : Set ℝ),
          (wallWordA k e y).ordered ∧
          Positive (paired k (wallWordA k e y)) {z | landsIn obs Jo z.1} ∧
          OneObservation k d e (Q i s r) (wallWordA k e y) obs
            (fun x => wallView k r obs f a x.2) Jo))
    (fun i s => by
      have := hQm i s
      exact (kernelNull (hQ i s) hW hmass).and
        ((kernelNull (hQ i s) hNm hN0).and (ht i s)))
  obtain ⟨y, obs, f, a, Jo, hw, hpos, L, -, hfst, heq, -, hland⟩ := h3 hready
  -- positive landing under the field of the word, then under L
  obtain ⟨B, hBm, hBsub, hBpos⟩ := hpos
  have hk0 : 0 < k := hk.1
  have hG := Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk0 hw)
  change FieldGraph k (wallWordA k e y) (graphPath k (wallWordA k e y)) at hG
  let S : Set HField := {h | (graphPath k (wallWordA k e y) h, h) ∈ B}
  have hSm : MeasurableSet S := hBm.preimage (hG.1.prodMk measurable_id)
  have hS : 0 < (wallWordA k e y).field k S := by
    have hle : paired k (wallWordA k e y) B ≤ paired k (wallWordA k e y) (Prod.snd ⁻¹' S) := by
      refine measure_mono_ae ?_
      filter_upwards [hG.2] with p hp hpB
      show (graphPath k (wallWordA k e y) p.2, p.2) ∈ B
      rw [hp]
      exact hpB
    rw [← N37_3.paired_snd hk0 hw, Measure.map_apply measurable_snd hSm]
    exact hBpos.trans_le hle
  have hLS : L (Prod.snd ⁻¹' S) ≠ 0 := by
    rw [← Measure.map_apply measurable_snd hSm]
    exact fun h => hS.ne' (heq.2 h)
  have hnot : ∀ᵐ x ∂L, x.1 ∉ W ∪ N := by
    refine measure_eq_zero_iff_ae_notMem.1 (?_ : L (Prod.fst ⁻¹' (W ∪ N)) = 0)
    rw [← Measure.map_apply measurable_fst (hW.union hNm), hfst]
    exact measure_union_null hW0 hNr
  obtain ⟨x, hxS, hxn, hxl⟩ :=
    ((frequently_ae_iff.2 hLS).and_eventually (hnot.and hland)).exists
  have hwall := hxl (hBsub hxS)
  exact hxn (Or.inr (hNsub (show ¬ (x.1 ∈ W ↔ x.1 ∈ wallSet k e (Ioo (-d) d)) from
    fun h => hxn (Or.inl (h.2 hwall)))))

theorem slices {k : ℝ} (hk : flowing k) (e : Side) (d : ℝ) (i : ℕ) (s : ℚ) :
    ∃ Q : Kernel Rec WallSample, IsMarkovKernel Q ∧ Given (wallLaw k e) (wallCut i s) id Q ∧
    ∀ᵐ r ∂(wallLaw k e).map (wallCut i s), Ready i s k e r → Slice k e d i s r (Q r) := by
  obtain ⟨Q, hM, hQ, ht⟩ := Half.testedKernel hk e i s
  letI : IsMarkovKernel Q := hM
  obtain ⟨F, hF, he⟩ := RecordVersion n22_1 hk e i s
  have hg := FullGround n22_1 hk e hF he hQ
  rw [Measure.map_congr he] at hg
  refine ⟨Q, hM, hQ, ?_⟩
  filter_upwards [ht, hg, Half.typicalKernel hQ (Half.typical_ae hk e d)] with r hr gr ar
  intro h
  exact ⟨gr, ar.and (hr h).1, (hr h).2⟩

section Compare
variable {k d y : ℝ} {e : Side} {i : ℕ} {s : ℚ} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {obs : Window} {I J : Set ℝ}
    {μ : Measure WallSample} {L : Measure (WallSample × HField)}
variable {x : WallSample} {c : Curve} {t x' : ℝ}

theorem wallJoint [IsProbabilityMeasure μ] (hk : flowing k) (two : I2 k)
    (hr : ReadyAt i s k e r y f a) (hw : Choice k d e r y f a m obs I J)
    (hs : Slice k e d i s r μ) (hj : Joint k e r y f a obs μ L) :
    OneObservation k d e μ (wallWordA k e y) obs (fun x => wallView k r obs f a x.2) J := by
  obtain ⟨p,hp,hb,G,ε,hf,hpc⟩ := Half.capFamily hk hr hw
  have hsim := Half.simultaneous (k:=k) (e:=e) (i:=i) (s:=s) (y:=y) (L:=L) hp
    (fun b h => Half.capGraph hk hr hs hj (hb b h))
  refine ⟨L,hj.prob,hj.fst,hj.snd,hj.read,?_⟩
  filter_upwards [hsim, Half.landingStarts hk hw hs hj (Half.graphInterior hk hw.ready)] with z hz ha
  rintro ⟨t,ht,⟨x',hx,he⟩,hi⟩
  have hl : Landing obs J (graphPath k (wallWordA k e y) z.2) t x' :=
    ⟨ht,hx,he.symm,hi⟩
  have h := ha.2 t x' hl
  refine Half.wallOfPrefixes two hr hw ha.1 hl (Half.joinPrefixes (x:=z.1) hr hw h hl ?_)
  intro u hu
  have hv : ∀ b ∈ p, b.N.valid ∧ b.B.valid b.N := fun b H =>
    ⟨(hb b H).2.1.2.1,(hb b H).2.2.2.1⟩
  obtain ⟨b,hbp,hcut⟩ := Half.capCofinal hw.window.2.2.1 hv hf hpc
    h.2.2.2.2.1 h.2.2.2.2.2.1 hl u hu
  obtain ⟨v,hv'⟩ := Half.onePrefix hr hw h hl (hb b hbp) (hz b hbp)
    ⟨lt_of_le_of_lt hu.1 hcut.1,hcut.2⟩
  exact ⟨v,_,hcut,hv'⟩

end Compare

theorem compareOnce {k : ℝ} (hk : flowing k) (two : I2 k) (three : I3 k) : I4 k := by
  intro e d hd i s
  obtain ⟨Q,hM,hQ,hs⟩ := slices hk e d i s
  letI : IsMarkovKernel Q := hM
  refine ⟨Q,hM,hQ,?_⟩
  filter_upwards [hs] with r hr
  rintro ⟨y,f,a,hy⟩
  have h := hr ⟨y,f,a,hy⟩
  obtain ⟨hv,he,M,m,hg,hm,hrep,hlaw⟩ := Half.groundedSlice hk hy h.ground
  obtain ⟨obs,I,J,ho,hfit,ha,hw,hJ,hY,hsub,hread,hlaunch,hdisk,hpos⟩ :=
    three i s e r y f a hy d hd M m hv he hg hm hrep
  have hc : Choice k d e r y f a m obs I J :=
    ⟨ho,hfit,ha,hw,⟨hJ,hY,hsub⟩,hread,hlaunch,hdisk,hpos⟩
  have hcmp := (n25_6 k hk).2.1 (Corridor.mk hWin obs 0 y f a) (cutResidual WallU r) (wallWordA k e y) m hfit hw.1 hm ha
  obtain ⟨L,hL⟩ := Half.jointLaw (e:=e) (y:=y) (r:=r) (f:=f) (a:=a) hfit hlaw hcmp
  exact ⟨y,obs,f,a,J,hw.1,hpos,wallJoint hk two hy hc h hL⟩

section ChooseRecord
variable {k : ℝ} {s : ℚ} {e : Side} {i : ℕ} {c : PlaneRay}

theorem readyTurn (hk : flowing k) (e : Side) {x : WallSample}
    (hs : (x.1 i).stoppedAt (exhauster WallU i))
    (ha : (x.1 i).admissibleTo (Ray.endTime WallU x.1 i))
    (ho : ball (0 : ℂ) (1/2) ⊆ points (exhauster WallU i))
    (h : rationalAccess (x.1 i) s)
    (hb : (wallCut i s x).2.hasBanks (Seed.flow k 0 0) (wallCut i s x).1) :
    ∃ j : ℤ, Ready i s k e (turnRecord (wallCut i s x) j) := by
  obtain ⟨hlt,hin,hK,hsub⟩ := cutInside hs ha ho h
  obtain ⟨q,d,U,F,y,S,hg⟩ := twoEndsAtCut hk e hs ha ho h
  have ht := actualApproach hg
  obtain ⟨a,hf,hl⟩ := calibratedLaunch hg ht
  obtain ⟨n,hn⟩ := placement hg ht hf
  let j : ℤ := e.select (-1) 1 - n
  have he : wallCut i s x = ((s : ℝ),(x.1 i).absolute s) := by
    simp only [wallCut, levelCut, Ray.endTime, min_eq_left hlt.le]
  rw [he] at hb
  have hp := shiftPlacement hk hK.isClosed hb hn j
  have hj : n+j = e.select (-1) 1 := by dsimp [j]; omega
  rw [hj] at hp
  rw [he]
  refine ⟨j,y,readChart F,(fun z => a z + (j : ℝ)*fullTurn),?_⟩
  exact ⟨rfl,hin,hK,hsub,x.1 i,j,q,d,U,F,S,rfl,hg,rfl,hp,shiftLaunch hl j⟩

end ChooseRecord

theorem selectRecord {k : ℝ} (hk : flowing k) : I1 k := by
  intro e P hP
  obtain ⟨i,ho⟩ := WallStage n22_1 hk e
  have hE := exhausts_exhauster n22_1 (flow_good' hk) (properData_aroundI (e.sign * lam k))
  letI : IsProbabilityMeasure (wallLaw k e) :=
    isProb_maximal n22_1 (flow_good' hk) (properData_aroundI (e.sign * lam k))
  have hb : ∀ᵐ x ∂wallLaw k e, ∀ s : ℚ,
      (wallCut i s x).2.hasBanks (Seed.flow k 0 0) (wallCut i s x).1 :=
    ae_all_iff.2 fun s => RecordBanks n22_1 hk e i s
  have hp : ∀ᵐ x ∂wallLaw k e, ∀ s : ℚ, ∀ j, P i s (turnRecord (wallCut i s x) j) :=
    ae_all_iff.2 fun s => RecordTurns n22_1 hk e i s (hP i s)
  obtain ⟨x,hx,hsep,hbank,hturn⟩ :=
    ((WallLevels n22_1 hk e).and ((separatedStage hk e i).and (hb.and hp))).exists
  obtain ⟨_,hs,ha⟩ := hx i
  have hlog := StageLog (hE.1 i).1 hsep.1
  obtain ⟨s,h⟩ := rationalCut hs ha ho ⟨hlog.1,hlog.2.1,hlog.2.2.1⟩ hsep.2
  obtain ⟨j,hj⟩ := readyTurn (i:=i) (x:=x) hk e hs ha ho h (hbank s)
  exact ⟨i,s,_,hj,hturn s j⟩

/-- Item 6: the wall trials, the first half of the node. -/
theorem wallTrials {k : ℝ} (hk : flowing k) : I6 k :=
  firstHalf k hk (selectRecord hk)
    (compareOnce hk (Items.terminalTurn hk) (matchedWindow hk)) (Items.wallBorel hk)

end IGBlueprint.Lib.N27_1.Q025
