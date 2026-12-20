import IGBlueprint.Lib.N5_2ConditionalBank
import IGBlueprint.Lib.N5_2PairedComparison
import IGBlueprint.Lib.N5_2BaseMeasure
import IGBlueprint.Lib.N5_2FirstContactMeasure
import IGBlueprint.Lib.N61_1U

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- First physical contact, read in the first holder's coordinates. -/
def firstPhysical (y : ℝ) (c b : Curve) : Sph :=
  translate (y:ℂ) (pairFirstPoint (b,c.map (translate (-(y:ℂ)))) )

theorem measurable_firstPhysical (y : ℝ) : Measurable (fun p : Curve×Curve=>firstPhysical y p.1 p.2) :=
  (continuous_translate _).measurable.comp (measurable_pairFirstPoint.comp
    (measurable_snd.prodMk ((N61_1.measurable_cmap (continuous_translate _)).comp measurable_fst)))

/-- A first contact with a closed holder is exactly the displayed
point when the preceding prefix avoids that holder. -/
theorem firstPhysical_eq {c b : Curve} {y s : ℝ} (hs : s∈unitInterval)
    (hhit : translate (y:ℂ) (b.run s)∈c.trace)
    (hbefore : ∀ r∈Ico 0 s,translate (y:ℂ) (b.run r)∉c.trace) :
    firstPhysical y c b=translate (y:ℂ) (b.run s) := by
  let E := (c.map (translate (-(y:ℂ)))).trace
  have he : E=translate (-(y:ℂ)) '' c.trace := by
    exact N4_1.trace_map_compact (N4_1.isCompact_trace c) subset_rfl (continuous_translate _).continuousOn
  have hInv (z : Sph) : translate (-(y:ℂ)) (translate (y:ℂ) z)=z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => change pt (z+y+ -(y:ℂ))=pt z; congr 1; ring
  have hiff (z : Sph) : z∈E ↔ translate (y:ℂ) z∈c.trace := by
    rw [he]
    constructor
    · rintro ⟨a,ha,rfl⟩
      have h : translate (y:ℂ) (translate (-(y:ℂ)) a)=a := by
        apply translate_injective (-(y:ℂ))
        rw [hInv]
      exact h.symm ▸ ha
    · intro hz; exact ⟨_,hz,hInv z⟩
  have ht : b.firstTime E=s := by
    unfold Curve.firstTime
    apply le_antisymm (csInf_le (N4_1.firstTime_bdd b E) (Or.inr ⟨hs,(hiff _).2 hhit⟩))
    apply le_csInf (insert_nonempty _ _)
    rintro r (rfl|⟨hr,hE⟩)
    · exact hs.2
    · exact le_of_not_gt fun h=>hbefore r ⟨hr.1,h⟩ ((hiff _).1 hE)
  unfold firstPhysical pairFirstPoint
  rw [show b.firstTime (c.map (translate (-(y:ℂ)))).trace=s from ht]

/-- The measurable conditional assertion requires an initial root in
an eligible incident pocket with legal base readings, and concludes
that the physical first point lies strictly inside its open bank. -/
def BankEvent (k u v θ : ℝ) (b : Steps) (s : Side) (c d : Curve) : Prop :=
  let y := v-u
  let I := incidentClock s y c
  incidentAvailable s y c → (I.2<1 ∨ (b.word k u θ).legal) → measuredBaseLegal s y (b.word k v θ) c →
    let z := firstPhysical y c d
    z∈c.trace ∧ I.1<c.firstTime {z} ∧ c.firstTime {z}<I.2

theorem measurable_BankEvent (k u v θ : ℝ) (b : Steps) (s : Side) :
    MeasurableSet {p : Curve×Curve | BankEvent k u v θ b s p.1 p.2} := by
  let y := v-u
  have hI := (measurable_incidentClock s y).comp (measurable_fst : Measurable (Prod.fst : Curve×Curve→Curve))
  have hZ := measurable_firstPhysical y
  have hm := N5_3.measurable_firstTime_point.comp (measurable_fst.prodMk hZ)
  have hmem : MeasurableSet {p : Curve×Curve | firstPhysical y p.1 p.2∈p.1.trace} :=
    (N15_3.measurableSet_mem_trace (g := fun z : Sph=>z) measurable_id).preimage (hZ.prodMk measurable_fst)
  have h1 : MeasurableSet {p : Curve×Curve | incidentAvailable s y p.1} :=
    (measurable_incidentAvailable s y).preimage measurable_fst
  have h2 : MeasurableSet {p : Curve×Curve | (incidentClock s y p.1).2<1 ∨ (b.word k u θ).legal} :=
    (measurableSet_lt hI.snd (show Measurable (fun _ : Curve×Curve=>(1:ℝ)) from measurable_const)).union
      (MeasurableSet.const ((b.word k u θ).legal))
  have h3 : MeasurableSet {p : Curve×Curve | measuredBaseLegal s y (b.word k v θ) p.1} :=
    (measurable_measuredBaseLegal s y (b.word k v θ)).preimage measurable_fst
  have h4 : MeasurableSet {p : Curve×Curve | firstPhysical y p.1 p.2∈p.1.trace ∧
      (incidentClock s y p.1).1<p.1.firstTime {firstPhysical y p.1 p.2} ∧
      p.1.firstTime {firstPhysical y p.1 p.2}<(incidentClock s y p.1).2} :=
    hmem.inter ((measurableSet_lt hI.fst hm).inter (measurableSet_lt hm hI.snd))
  convert h1.compl.union (h2.compl.union (h3.compl.union h4)) using 1
  ext p
  simp only [BankEvent,y,mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]

/-- Joint almost-sure first-bank contact, obtained from the actual
canonical conditional law using a Borel incident-pocket test. -/
theorem ae_paired_bank {k u v θ : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) {b : Steps} (hb : b.valid)
    (hu : (b.word k u θ).ready) (hv : (b.word k v θ).ready) {s : Side} (hy : v-u∈s.ray)
    (hLaw : HasLawOn ((b.word k u θ).field k) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0)) ((b.word k v θ).field k)) :
    ∀ᵐ z ∂paired k (b.word k u θ),
      BankEvent k u v θ b s z.1 (graphPath k (b.word k v θ) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) z.2)) := by
  let P := paired k (b.word k u θ)
  haveI : IsProbabilityMeasure P := N4_5K.isProb_paired ⟨hk.1,hk.2.le⟩ hu
  obtain ⟨Fset,hFc,hF,G,hG,hQ⟩ := fixed_conditional_comparison hk h41 hu hv hLaw
  have hc : ∀ᵐ c ∂P.map Prod.fst,c.Simple := by rw [N4_5ZT.paired_fst hk.1 hu.1]; exact ae_chordal_simple_ready hk hu
  let D := fun H : HField=>graphPath k (b.word k v θ) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H)
  have hd : Measurable D := (N5_4.fieldGraph_graphPath hk.1 hv.1).1.comp (measurable_recenter _)
  have hm : MeasurableSet {z : Curve×HField | BankEvent k u v θ b s z.1 (D z.2)} :=
    (measurable_BankEvent k u v θ b s).preimage (measurable_fst.prodMk (hd.comp measurable_snd))
  change ∀ᵐ z ∂P,BankEvent k u v θ b s z.1 (D z.2)
  rw [show P=P.fst ⊗ₘ P.condKernel by exact (P.disintegrate P.condKernel).symm]
  apply Measure.ae_compProd_of_ae_ae hm
  filter_upwards [hQ,hc] with c hQ hc
  by_cases h : incidentAvailable s (v-u) c ∧ ((incidentClock s (v-u) c).2<1 ∨ (b.word k u θ).legal) ∧ measuredBaseLegal s (v-u) (b.word k v θ) c
  · obtain ⟨p,hp,hside,hchart,hmark,hfirst,hlast⟩ := incidentAvailable_spec hc h.1
    have hpE : p.eligible (b.word k u θ) c := ⟨hp,by rcases h.2.1 with h|h; exact Or.inl (hlast ▸ h); exact Or.inr (Or.inl h)⟩
    have hx : s.sign∈p.side.ray := by rw [hside]; change 0<s.sign*s.sign; rw [N6_6.sign_mul_self]; norm_num
    have hB : realPt (v-u)∈p.base := ⟨_,⟨_,hx,rfl⟩,hmark⟩
    have hstrict : ∀ r : Side,∀ z∈r.ray,realPt (z+v-u)∈p.base → -2<(b.word k v θ).cum r |z| := by
      intro r z hz hbase
      have hh := strict_base_of_rational hp (y := v-u) (w := b.word k v θ) (fun q r hq hqB=>h.2.2 q r hq (by rwa [←hchart,←hside]))
      exact hh r z hz (by rwa [show z+(v-u)=z+v-u by ring])
    have hh := conditional_bank hk hb hFc hF G hG hpE hB hstrict hQ.1 hQ.2
    filter_upwards [hh] with H hhit
    obtain ⟨t,ht,htbank,hbefore⟩ := hhit
    change translate ((v-u:ℝ):ℂ) ((D H).run t)∈bank p.chart p.side.opp at htbank
    rw [hp.2.2.2.2.2.2.2.1] at htbank
    have hz := N9_8.openTrace_part_subset c p.first p.last htbank
    have hpoint := firstPhysical_eq ht hz (fun r hr hc=> (hbefore r hr).elim
      (fun hd=>(N6_6Region.dom_in hp hd).2 hc) (fun hb=>disjoint_left.1 hp.2.2.2.2.2.2.1 hb hc))
    change BankEvent k u v θ b s c (D H)
    intro _ _ _
    rw [hpoint]
    rw [Pocket.arc,N4_5B.openTrace_part hc hp.1 hp.2.1 hp.2.2.1] at htbank
    obtain ⟨r,hr,he⟩ := htbank
    let z := p.first+(p.last-p.first)*r
    have hzI : z∈unitInterval := ⟨by dsimp [z]; nlinarith [hp.1,hp.2.1,hr.1],by dsimp [z]; nlinarith [hp.2.2.1,hp.2.1,hr.2]⟩
    obtain ⟨hu,he'⟩ := N17_2Step.firstTime_spec hz
    have heq := hc hu hzI (he'.trans he.symm)
    refine ⟨hz,?_,?_⟩
    · rw [heq,←hfirst]; dsimp [z]; nlinarith [hp.2.1,hr.1]
    · rw [heq,←hlast]; dsimp [z]; nlinarith [hp.2.1,hr.2]
  · exact Eventually.of_forall fun H h1 h2 h3=> (h ⟨h1,h2,h3⟩).elim

end IGBlueprint.Lib.N5_2
