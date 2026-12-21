import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N27_5RecruitmentRead
import IGBlueprint.Lib.N4_5CompactObservation
import IGBlueprint.Lib.N5_2FirstContactMeasure
import IGBlueprint.Lib.N27_5ActualPassage
import IGBlueprint.Lib.N27_5PieceClock
import IGBlueprint.Lib.N27_5FirstCut
import IGBlueprint.Lib.N30_1PrefixParts

/-! Countable measurable tests of the actual receiver compact exit.
The canonical marked coordinate is continuous on its genuine carrier;
the total Borel versions are used only for observing a fixed
preterminal compact interval and the full earlier prefix. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5ReceiverRead
open N20_0 N22_1 N27_5RecruitmentRead N27_5LivePath N27_5LiveHistory
open N27_5SampleLiveLog N27_5MarkedLogLaw N27_5PieceClock
open N27_5ActualPassage N27_5FirstCut
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- Borel version of the actual physical compact piece for a fixed
pair of capacity clocks. All paths used by this map are continuous. -/
def rawPieceRead (z : ℂ) (s t : ℝ) (e : PlaneRay) : RawCurve :=
  ⟨fun u=>pt ((planeContinuous e).η (s+(t-s)*u)+z),
    OnePoint.continuous_coe.comp (((planeContinuous_cont e).1.2.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))).add continuous_const)⟩

theorem measurable_rawPieceRead (z : ℂ) (s t : ℝ) :
    Measurable (rawPieceRead z s t) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact OnePoint.continuous_coe.measurable.comp
    (((measurable_rayη (s+(t-s)*u)).comp measurable_planeContinuous).add_const z)

def pieceRead (z : ℂ) (s t : ℝ) (e : PlaneRay) : Curve :=
  Curve.ofRaw (rawPieceRead z s t e)

theorem measurable_pieceRead (z : ℂ) (s t : ℝ) : Measurable (pieceRead z s t) :=
  CurveBorel.continuous_ofRaw.measurable.comp (measurable_rawPieceRead z s t)

/-- Physical read of the entire prefix through a fixed clock. -/
def oldRead (z : ℂ) (s : ℝ) (e : PlaneRay) : Curve :=
  translated (z,prefixRead (s,e))

theorem measurable_oldRead (z : ℂ) (s : ℝ) : Measurable (oldRead z s) :=
  measurable_translated.comp (measurable_const.prodMk
    (measurable_prefixRead.comp (measurable_const.prodMk measurable_id)))

/-- A raw continuous trace is injective on a fixed compact interval
exactly when each compact separated pair test is empty. -/
theorem measurableSet_injective_interval (s t : ℝ) :
    MeasurableSet {e : PlaneRay | InjOn (planeContinuous e).η (Icc s t)} := by
  let K (n : ℕ) := (Icc s t×ˢ Icc s t)∩{p : ℝ×ℝ | 1/((n:ℝ)+1)≤dist p.1 p.2}
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hTest (n : ℕ) : MeasurableSet {e : PlaneRay | ∃ p∈K n,
      (planeContinuous e).η p.1=(planeContinuous e).η p.2} := by
    have h := N4_5CompactObservation.measurableSet_exists_le_compact (hK n)
      (f:=fun e p=>dist ((planeContinuous e).η p.1) ((planeContinuous e).η p.2))
      (fun e=>((((planeContinuous_cont e).1.2).comp continuous_fst).dist
        (((planeContinuous_cont e).1.2).comp continuous_snd)).continuousOn)
      (fun p _=>((measurable_rayη p.1).comp measurable_planeContinuous).dist
        ((measurable_rayη p.2).comp measurable_planeContinuous))
      (r:=fun _=>0) measurable_const
    simpa only [dist_le_zero] using h
  rw [show {e : PlaneRay | InjOn (planeContinuous e).η (Icc s t)}=
      ⋂ n : ℕ,{e | ¬∃ p∈K n,(planeContinuous e).η p.1=(planeContinuous e).η p.2} by
    ext e
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · rintro hi n ⟨p,hp,he⟩
      have h := hi hp.1.1 hp.1.2 he
      have hsep : (1:ℝ)/((n:ℝ)+1)≤dist p.1 p.2 := hp.2
      rw [h,dist_self] at hsep
      exact hsep.not_gt (by positivity)
    · intro h a ha b hb he
      by_contra hne
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h n ⟨(a,b),⟨⟨ha,hb⟩,hn.le⟩,he⟩]
  exact MeasurableSet.iInter fun n=>(hTest n).compl

/-- Pairwise disjointness of the two compact directed traces is a
Borel observation, including a possible intersection at an endpoint. -/
theorem measurableSet_disjoint_pair :
    MeasurableSet {p : Curve×Curve | Disjoint p.1.trace p.2.trace} := by
  let E := {p : (RawCurve×RawCurve)×(unitInterval×unitInterval) |
    p.1.1 p.2.1=p.1.2 p.2.2}
  have hE : IsClosed E := isClosed_eq
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  let K := Prod.fst '' E
  have hK : IsClosed K := isClosedMap_fst_of_compactSpace E hE
  have hr : Measurable (fun p : Curve×Curve=>(p.1.rep,p.2.rep)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  rw [show {p : Curve×Curve | Disjoint p.1.trace p.2.trace}=
      (fun p : Curve×Curve=>(p.1.rep,p.2.rep)) ⁻¹' Kᶜ by
    ext p
    change Disjoint p.1.trace p.2.trace ↔ (p.1.rep,p.2.rep)∉K
    rw [N7_1C.trace_eq_range,N7_1C.trace_eq_range,Set.disjoint_left]
    constructor
    · intro h hd
      obtain ⟨⟨⟨f,g⟩,u,v⟩,he,heq⟩ := hd
      change (f,g)=(p.1.rep,p.2.rep) at heq
      have hf := congrArg Prod.fst heq
      have hg := congrArg Prod.snd heq
      subst f
      subst g
      exact h ⟨u,rfl⟩ ⟨v,he.symm⟩
    · intro h w hw₁ hw₂
      obtain ⟨u,hu⟩ := hw₁
      obtain ⟨v,hv⟩ := hw₂
      apply h
      exact ⟨((p.1.rep,p.2.rep),(u,v)),hu.trans hv.symm,rfl⟩]
  exact hr hK.isOpen_compl.measurableSet

/-- A compact directed trace stays in the entire specified open
physical observation window. -/
theorem measurableSet_in_window (D : Window) :
    MeasurableSet {c : Curve | c.trace⊆pt '' points D} := by
  have ho : IsOpen (pt '' points D) := OnePoint.isOpenEmbedding_coe.isOpenMap _ D.isOpen
  have hK : IsCompact (pt '' points D)ᶜ := ho.isClosed_compl.isCompact
  convert N4_1.measurableSet_disjoint_trace hK using 1
  ext c
  change c.trace⊆pt '' points D ↔ Disjoint c.trace (pt '' points D)ᶜ
  constructor
  · exact fun h=>Set.disjoint_left.2 fun w hw hw'=>hw' (h hw)
  · intro h w hw
    by_contra hn
    exact Set.disjoint_left.1 h hw hn

/-- A single countable compact receiver test. The larger compact
interval is injective, the smaller fresh working interval is clear
of every point of the full history through the earlier clock, and
lies in the designated observation window. -/
def readyTest (W D : Window) (z : ℂ) (n : ℕ) (r₀ r v v₀ : ℝ) (γ : Ray) : Prop :=
  v₀≤(planeContinuous (γ n)).exitTime (exhauster W n) ∧
    InjOn (planeContinuous (γ n)).η (Icc r₀ v₀) ∧
    Disjoint (pieceRead z r v (γ n)).trace (oldRead z r₀ (γ n)).trace ∧
    (pieceRead z r v (γ n)).trace⊆pt '' points D

theorem measurableSet_readyTest (W D : Window) (z : ℂ) (n : ℕ) (r₀ r v v₀ : ℝ) :
    MeasurableSet {γ : Ray | readyTest W D z n r₀ r v v₀ γ} := by
  have hTime : MeasurableSet {γ : Ray | v₀≤(planeContinuous (γ n)).exitTime (exhauster W n)} :=
    measurableSet_le measurable_const ((measurable_exitTime_version (exhauster W n)).comp (measurable_pi_apply n))
  have hInj := (measurable_pi_apply n) (measurableSet_injective_interval r₀ v₀)
  have hD := (((measurable_pieceRead z r v).comp (measurable_pi_apply n)).prodMk
      ((measurable_oldRead z r₀).comp (measurable_pi_apply n))) measurableSet_disjoint_pair
  have hR := ((measurable_pieceRead z r v).comp (measurable_pi_apply n)) (measurableSet_in_window D)
  exact hTime.inter (hInj.inter (hD.inter hR))

end IGBlueprint.Lib.N27_5ReceiverRead

#print axioms IGBlueprint.Lib.N27_5ReceiverRead.measurable_rawPieceRead
#print axioms IGBlueprint.Lib.N27_5ReceiverRead.measurable_oldRead
#print axioms IGBlueprint.Lib.N27_5ReceiverRead.measurableSet_injective_interval
#print axioms IGBlueprint.Lib.N27_5ReceiverRead.measurableSet_disjoint_pair
#print axioms IGBlueprint.Lib.N27_5ReceiverRead.measurableSet_readyTest
