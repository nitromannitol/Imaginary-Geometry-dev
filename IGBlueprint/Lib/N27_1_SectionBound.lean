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
import IGBlueprint.Lib.N27_1_ExitRegProper
import IGBlueprint.Lib.N27_1_ExitRegPlane
import IGBlueprint.Lib.N27_1_CutSlit
import IGBlueprint.Lib.N27_1_ExteriorLog
import IGBlueprint.Lib.N27_1_AttachEdge
import IGBlueprint.Lib.N27_1_SmallFace
import IGBlueprint.Lib.N27_1_MarkFace
import IGBlueprint.Lib.N27_1_FaceSecant
import IGBlueprint.Lib.N27_1_FaceHeight
import IGBlueprint.Lib.N27_1SecantPair
import IGBlueprint.Lib.N27_1_SecantSeed
import IGBlueprint.Lib.N27_1_ActualSection
import IGBlueprint.Lib.N27_1_CompareAt

/-! # Node 27.1, items 7, 11 and 14, and the lower sum

Item 7 (the exposed shore of every isolated zero), item 11 (the secants of the two charts agree near the
exit) and item 14 (the lower bound of the actual sections), assembled from their proved pieces. The last
theorem turns items 6, 13, 14 and 15 into the lower bound of the sum of the trials. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

theorem sumLower {k : ℝ} (six : I6 k) (thirteen : I13 k) (fourteen : I14 k)
    (fifteen : I15 k) : CollarRef.SumLowerEv k := by
  intro Ω mΩ b P z θ h γ hf T s i e V X a ht hr j
  let d : Exp Ω := ⟨b,P,z,θ,h,γ,T,s,i,e⟩
  have hv : d.valid k := ⟨hf,ht,hr⟩
  obtain ⟨p,hp⟩ := thirteen d hv j
  have w := (wallTrial_iff (k := k) (e := e) (J := Ioo (-1) 1)).mp
    (six e _ isOpen_Ioo ⟨by norm_num, by norm_num⟩)
  obtain ⟨S,hS,hsub,hpos⟩ := w
  have hb := fourteen d hv j p hp S hS hsub hpos
  have hd := fifteen d hv j p hp S hS hsub hpos hb
  obtain ⟨hK,hg,hi,hj,h0,hinj,hsel,_,_,_,_,hA,ha,_⟩ := hp
  refine ⟨p.K,p.jf,p.A,hK,hg,hi,hj,h0,hinj,hA,?_⟩
  filter_upwards [hd,hsel,ha] with x hdx hsx hax
  intro hlt hiso hne hz hi0 hap
  have he : d.eligible k x := ⟨hlt,hiso,hne,hz,hi0,hap⟩
  refine ⟨hdx he, Filter.Eventually.of_forall fun n hn => ?_⟩
  have heq : p.jf (γ x 0) = i x := hsx he
  rw [heq] at hn
  exact (hax he n).mp hn

namespace Items
section
variable {U : Window} {b : PlaneRay} {T s d q : ℝ}
variable {e : Side} {c r : ℚ} {g ψ : ℂ → ℂ} {p : ℝ → ℝ} {k : ℝ}

theorem readOne (hk : flowing k) (h : ExitReg U b T)
    (hc : CleanSlit b T s d q) (hi : (oldLine b T).isolatedIn (Iic T) s) (e : Side) :
    ∃ (c r : ℚ) (g : ℂ → ℂ) (p : ℝ → ℝ) (L : ℂ → ℂ → ℝ) (F : ℂ → ℝ),
      FaceData U b T s q e c r g p ∧
      oldRead (oldLine b T) (b.mean (Seed.flow k 0 0) q) F g p L k r e := by
  have hq : q ≤ T := hc.2.2.1.le
  obtain ⟨ψ,hl⟩ := exteriorLog h hq
  obtain ⟨A,ha⟩ := attachEdge h hq hl
  obtain ⟨c,r,g,p,hf⟩ := smallFace h hc hi hl e
  obtain ⟨L,hL,hF,hdiag,hagree⟩ := markFace h hq hl ha hf
  have hsec := faceSecant h hq hl ha hf
  have hht := faceHeight hk h hc hf.1
  refine ⟨c,r,g,p,L,bankF b q c g,hf.1,?_⟩
  obtain ⟨_,_,_,hg,hin,_,_,_,hp,hpc,hed,hord⟩ := hf.1
  refine ⟨hg,hin,hL,hF,hdiag,hpc,?_,hord,?_,hht⟩
  · intro x hx
    have hxt : p x ≤ T := (hp hx : p x < q).le.trans hq
    exact ⟨hxt,(hed x hx).1.trans ((h.2.2.2.2.2.1 (p x) hxt).symm.trans (by simp [oldLine, Passage.project]))⟩
  · intro x hx y hy hxy
    rw [hagree x hx y hy (fun he => (ne_of_lt hxy) (congrArg p he))]
    exact hsec x hx y hy hxy

theorem exposed {k : ℝ} (hk : flowing k) (two : I2 k) : I7 k := by
  constructor
  · intro U V m J τ hu hv hj ht
    filter_upwards [exitRegProper hk hu hv hj ht] with x h
    intro _ _ _ s hs hi hn e
    obtain ⟨d,q,hc⟩ := cutSlit h hs hi hn
    obtain ⟨c,r,g,p,L,F,hf,hread⟩ := readOne hk h hc hi e
    obtain ⟨hr,hr',he,_,_,hu',hm,hs',hp,_⟩ := hf
    refine ⟨q,c,r,g,p,L,F,hc.2.1,hc.2.2.1,hr,hr',he,hu',?_,hs',hp,hread⟩
    change MapsTo g _ (interior (points U \ x.1.trace (τ x.1)))
    have ei : interior (points U \ x.1.trace (τ x.1)) = points U \ x.1.trace (τ x.1) :=
      (U.isOpen.sdiff h.2.1.isClosed).interior_eq
    rw [ei]
    exact hm
  · intro V S τ hv hj hu ht
    filter_upwards [exitRegPlane hk hv hj hu ht] with x h
    intro _ _ _ s hs hi hn e
    obtain ⟨d,q,hc⟩ := cutSlit h hs hi hn
    obtain ⟨c,r,g,p,L,F,hf,hread⟩ := readOne hk h hc hi e
    obtain ⟨hr,hr',he,_,_,hu',hm,hs',hp,_⟩ := hf
    refine ⟨q,c,r,g,p,L,F,hc.2.1,hc.2.2.1,hr,hr',he,hu',?_,hs',hp,hread⟩
    change MapsTo g _ (interior (points (⊤ : Window) \ x.1.trace (τ x.1)))
    have ei : interior (points (⊤ : Window) \ x.1.trace (τ x.1)) = points (⊤ : Window) \ x.1.trace (τ x.1) :=
      ((⊤ : Window).isOpen.sdiff h.2.1.isClosed).interior_eq
    rw [ei]
    exact hm

end

theorem sectionBound {k : ℝ} (hk : flowing k) (nine : I9 k) (twelve : I12 k) : I14 k := by
  intro Ω mΩ d hv j p hp S hS hs _
  obtain ⟨W, hw, hc⟩ := twelve d.e
  filter_upwards [nine d hv j p hp, hc d hv rfl j p hp,
    Bound.actualSection hv hp] with r hr ht ha
  intro he
  obtain ⟨c,hc⟩ := hr he
  exact ⟨c,hc,Bound.compareAt hk hv hp hc hw hS hs (ha he) (ht he c hc)⟩

end Items

theorem secant {k : ℝ} (hk : flowing k) (seven : I7 k) (eight : I8 k) : I11 k := by
  intro e c B L hc hm hB hL p m J W
  obtain ⟨P, hP, hae, h12, h21, hσ⟩ := Marked.secantPair hk hc hm hB
  have hcon := Marked.secantConstant hk hc hm hB hL.1 hP
  have hseed := Items.secantSeed hk @seven @eight e hc hm hB hL hP hae h12 h21
  refine ⟨P, hP, ?_, h12, h21⟩
  filter_upwards [hae, hσ, hcon, hseed] with x h1 hx h2 h3
  obtain ⟨σ, hclock⟩ := hx
  obtain ⟨r, hr, hconst⟩ := h2 σ hclock
  refine ⟨h1.1, h1.2, σ, hclock.1, hclock.2, r, hr, fun v hv w hw => ?_⟩
  obtain ⟨v', hv', w', hw', h0⟩ := h3 σ hclock r hr
  have h := (hconst v hv w hw v' hv' w' hw').trans h0
  exact sub_eq_zero.1 h

end IGBlueprint.Lib.N27_1.Q025
