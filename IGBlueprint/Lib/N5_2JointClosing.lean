import IGBlueprint.Lib.N5_2JointBank
import IGBlueprint.Lib.N5_2ConditionalClosing
import InteractingSLE.Spec.Exist.StagedLaw2State

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

def incidentExit (s : Side) (y : ℝ) (c : Curve) : Sph := wallChartAt s y c ⟨pole,N17_2Chart.pole_mem⟩

theorem measurable_incidentExit (s : Side) (y : ℝ) : Measurable (incidentExit s y) :=
  (ContinuousMap.measurable_eval _).comp (measurable_wallChartAt s y)

/-- The measurable closing condition excludes a first contact at a
finite closing with an admissible outward height and no original jump. -/
def ClosingEvent (k u v θ : ℝ) (b : Steps) (s : Side) (c d : Curve) : Prop :=
  let y := v-u
  let I := incidentClock s y c
  let z := incidentExit s y c
  let e := (value z).re
  incidentAvailable s y c → I.2<1 → z=realPt e → e+u∉b.changes →
    -lam k<s.sign*(rightLim b.value (e+u)+θ*QuantumZipper.chiC k) → firstPhysical y c d≠z

theorem measurable_ClosingEvent {k u v θ : ℝ} {b : Steps} (hb : b.valid) (s : Side) :
    MeasurableSet {p : Curve×Curve | ClosingEvent k u v θ b s p.1 p.2} := by
  let y := v-u
  have hI := (measurable_incidentClock s y).comp (measurable_fst : Measurable (Prod.fst : Curve×Curve→Curve))
  have hZ := (measurable_incidentExit s y).comp (measurable_fst : Measurable (Prod.fst : Curve×Curve→Curve))
  have he := Complex.continuous_re.measurable.comp (N1_1.measurable_value.comp hZ)
  have heU := he.add_const u
  have hread : Measurable (fun p : Curve×Curve=>s.sign*(rightLim b.value ((value (incidentExit s y p.1)).re+u)+θ*QuantumZipper.chiC k)) :=
    measurable_const.mul (((Exist.StagedLaw.measurable_rightLim_of_pcbd hb).comp heU).add_const (θ*QuantumZipper.chiC k))
  have h1 : MeasurableSet {p : Curve×Curve | incidentAvailable s y p.1} :=
    (measurable_incidentAvailable s y).preimage measurable_fst
  have h2 : MeasurableSet {p : Curve×Curve | (incidentClock s y p.1).2<1} :=
    measurableSet_lt hI.snd measurable_const
  have h3 : MeasurableSet {p : Curve×Curve | incidentExit s y p.1=realPt (value (incidentExit s y p.1)).re} :=
    measurableSet_eq_fun hZ (N4_5ZE.continuous_realPt.measurable.comp he)
  have h4 : MeasurableSet {p : Curve×Curve | (value (incidentExit s y p.1)).re+u∈b.changes} :=
    b.changes.finite_toSet.measurableSet.preimage heU
  have h5 : MeasurableSet {p : Curve×Curve | -lam k<s.sign*
      (rightLim b.value ((value (incidentExit s y p.1)).re+u)+θ*QuantumZipper.chiC k)} :=
    measurableSet_lt measurable_const hread
  have h6 : MeasurableSet {p : Curve×Curve | firstPhysical y p.1 p.2=incidentExit s y p.1} :=
    measurableSet_eq_fun (measurable_firstPhysical y) hZ
  convert h1.compl.union (h2.compl.union (h3.compl.union (h4.union (h5.compl.union h6.compl)))) using 1
  ext p
  simp only [ClosingEvent,y,mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or,not_not]

/-- Joint closing exclusion with the actual conditional holder field. -/
theorem ae_paired_closing {k u v θ : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) {b : Steps} (hb : b.valid)
    (hu : (b.word k u θ).ready) (hv : (b.word k v θ).ready) {s : Side} (hy : v-u∈s.ray)
    (hLaw : HasLawOn ((b.word k u θ).field k) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0)) ((b.word k v θ).field k)) :
    ∀ᵐ z ∂paired k (b.word k u θ),
      ClosingEvent k u v θ b s z.1 (graphPath k (b.word k v θ) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) z.2)) := by
  let P := paired k (b.word k u θ)
  haveI : IsProbabilityMeasure P := N4_5K.isProb_paired ⟨hk.1,hk.2.le⟩ hu
  obtain ⟨Fset,hFc,hF,G,hG,hQ⟩ := fixed_conditional_comparison hk h41 hu hv hLaw
  have hc : ∀ᵐ c ∂P.map Prod.fst,c.Simple := by rw [N4_5ZT.paired_fst hk.1 hu.1]; exact ae_chordal_simple_ready hk hu
  let D := fun H : HField=>graphPath k (b.word k v θ) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H)
  have hd : Measurable D := (N5_4.fieldGraph_graphPath hk.1 hv.1).1.comp (measurable_recenter _)
  have hm : MeasurableSet {z : Curve×HField | ClosingEvent k u v θ b s z.1 (D z.2)} :=
    (measurable_ClosingEvent (k := k) (u := u) (v := v) (θ := θ) hb s).preimage (measurable_fst.prodMk (hd.comp measurable_snd))
  change ∀ᵐ z ∂P,ClosingEvent k u v θ b s z.1 (D z.2)
  rw [show P=P.fst ⊗ₘ P.condKernel by exact (P.disintegrate P.condKernel).symm]
  apply Measure.ae_compProd_of_ae_ae hm
  filter_upwards [hQ,hc] with c hQ hc
  let z := incidentExit s (v-u) c
  let e := (value z).re
  by_cases h : incidentAvailable s (v-u) c ∧ (incidentClock s (v-u) c).2<1 ∧ z=realPt e ∧ e+u∉b.changes ∧
      -lam k<s.sign*(rightLim b.value (e+u)+θ*QuantumZipper.chiC k)
  · obtain ⟨p,hp,hside,hchart,hmark,hfirst,hlast⟩ := incidentAvailable_spec hc h.1
    have hpE : p.eligible (b.word k u θ) c := ⟨hp,Or.inl (hlast ▸ h.2.1)⟩
    have hx : s.sign∈p.side.ray := by rw [hside]; change 0<s.sign*s.sign; rw [N6_6.sign_mul_self]; norm_num
    have hxB : realPt (v-u)∈p.base := ⟨_,⟨_,hx,rfl⟩,hmark⟩
    have he : p.exit=z := by rw [Pocket.exit,hchart,fill_at _ N17_2Chart.pole_mem]; rfl
    have hheight : -lam k<p.side.sign*(b.value (e+u)+θ*QuantumZipper.chiC k) := by
      rw [hside,←Exist.StagedLaw.rightLim_eq_of_notMem hb h.2.2.2.1]
      exact h.2.2.2.2
    have hh := conditional_closing hk hb hFc hF G hG hpE hxB hv (he.trans h.2.2.1) h.2.2.2.1 hheight hQ.1 hQ.2
    filter_upwards [hh] with H hC
    intro _ _ _ _ _
    intro hEq
    let E := (c.map (translate (-((v-u:ℝ):ℂ)))).trace
    let t := (D H).firstTime E
    have ht := N4_1.firstTime_mem (D H) E
    have hhit : translate ((v-u:ℝ):ℂ) ((D H).run t)=p.exit := hEq.trans he.symm
    have hE : E=translate (-((v-u:ℝ):ℂ)) '' c.trace :=
      N4_1.trace_map_compact (N4_1.isCompact_trace c) subset_rfl (continuous_translate _).continuousOn
    refine hC ⟨t,ht,hhit,?_⟩
    intro r hr hcontact
    have hh : (D H).run r∈E := by
      rw [hE]
      refine ⟨_,hcontact,?_⟩
      induction (D H).run r using OnePoint.rec with
      | infty => rfl
      | coe z => change pt (z+((v-u:ℝ):ℂ)+ -((v-u:ℝ):ℂ))=pt z; rw [add_neg_cancel_right]
    exact hr.2.not_ge (N4_1.firstTime_le ⟨hr.1,hr.2.le.trans ht.2⟩ hh)
  · exact Eventually.of_forall fun H h1 h2 h3 h4 h5=> (h ⟨h1,h2,h3,h4,h5⟩).elim

end IGBlueprint.Lib.N5_2
