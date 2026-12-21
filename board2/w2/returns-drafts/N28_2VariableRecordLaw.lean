import IGBlueprint.Lib.N28_2VariableOpeningCut
import IGBlueprint.Lib.N28_2ConditionalRecordRead
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn

local instance : MeasurableSingletonClass Side := ⟨fun _=>trivial⟩

/-- Measurable observation of the exact local field and stopped curve
selected from a record before its future is observed. Its values agree
with the original planeGraph read on every regular fiber carrying the
original graph law. -/
theorem variable_record_observation {X : Type*} [MeasurableSpace X]
    {p : Seed} (hp : p.good) (w v : X→ℝ) (z : X→ℂ) (x : ℝ)
    (hw : Measurable w) (hz : Measurable z) (hzim : ∀ a,8<(z a).im) :
    ∃ T : X×(Radial×ModField punctured p.r)→Curve×Fld (hCap (2*1)),Measurable T ∧
      ∃ E : Set (X×(Radial×ModField punctured p.r)),MeasurableSet E ∧
      (∀ a y,(a,y)∈E →
        let o := before (w a) (v a) p.ρ (z a) 1 x
        o.valid → o.unforced → o.interval=N29_2.unmarkedAnchorInterval 1 x →
        y.1.valid → y.1.life=⊤ → Continuous y.1.W → y.1.tip 0=cis (w a) →
        T (a,y)=(o.cut y.1,o.anchored p y.2)) ∧
      ∀ a (μ : Measure (Radial×ModField punctured p.r)),
        let o := before (w a) (v a) p.ρ (z a) 1 x
        o.valid → o.unforced → o.interval=N29_2.unmarkedAnchorInterval 1 x → o.planeGraph p μ →
        (∀ᵐ y∂μ,y.1.valid ∧ y.1.life=⊤ ∧ Continuous y.1.W ∧ y.1.tip 0=cis (w a)) →
        (μ.map (fun y=>T (a,y)))≪o.reference p.q ∧
        ∀ᵐ y∂μ,(a,y)∈E := by
  let o := fun a=>before (w a) (v a) p.ρ (z a) 1 x
  obtain ⟨_,_,C,hC,EC,hEC,hCe⟩ := exists_measurable_variable_cut p w v z x hw hz hzim
  obtain ⟨K,hK,EK,hEK,hKe⟩ := measurable_variable_anchor p w v z x hw hz hzim
  let T := fun y : X×(Radial×ModField punctured p.r)=>
    (C (y.1,y.2.1),K (y.2.2.rep,y.1))
  have hV : (points punctured).Nonempty := by
    rw [points_punctured]
    refine ⟨(1/2:ℂ),?_,?_⟩
    · change (1/2:ℂ)∈ball (0:ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  have hrep : Measurable (fun h : ModField punctured p.r=>h.rep) :=
    N21_2.measurable_rep_window (N21_2.seed_r_pos hp) (N25_2.mass_unitTest hV)
  have hT : Measurable T := (hC.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (hK.comp ((hrep.comp measurable_snd.snd).prodMk measurable_fst))
  let E := {u : X×(Radial×ModField punctured p.r) | (u.1,u.2.1)∈EC ∧ (u.2.2.rep,u.1)∈EK}
  have hE : MeasurableSet E := ((measurable_fst.prodMk measurable_snd.fst) hEC).inter
    (((hrep.comp measurable_snd.snd).prodMk measurable_fst) hEK)
  have hPoint (a : X) (y : Radial×ModField punctured p.r) (he : (a,y)∈E)
      (hv : (o a).valid) (hu : (o a).unforced) (hi : (o a).interval=N29_2.unmarkedAnchorInterval 1 x)
      (hvalid : y.1.valid) (hl : y.1.life=⊤) (hW : Continuous y.1.W) (hstart : y.1.tip 0=cis (w a)) :
      T (a,y)=((o a).cut y.1,(o a).anchored p y.2) :=
    Prod.ext ((hCe a y.1 hvalid hl hW hstart).2 he.1).2 ((hKe y.2 a hv hu hi).2 he.2)
  refine ⟨T,hT,E,hE,hPoint,fun a μ hv hu hi hg hr=>?_⟩
  have hFull : ∀ᵐ y∂μ,(a,y)∈E := by
    filter_upwards [hg.2.1,hr] with y hy hreg
    have hhit : {t | 1≤‖(o a).inv (y.1.tip t)‖}.Nonempty :=
      ⟨(o a).time y.1,by rw [hy.1];norm_num⟩
    exact ⟨(hCe a y.1 hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2).1.1 hhit,
      (hKe y.2 a hv hu hi).1 hy.2⟩
  have he : ∀ᵐ y∂μ,T (a,y)=((o a).cut y.1,(o a).anchored p y.2) := by
    filter_upwards [hFull,hr] with y he hr
    exact hPoint a y he hv hu hi hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  refine ⟨?_,hFull⟩
  rw [Measure.map_congr he]
  exact hg.2.2.1.1

/-- Countably many rational one-force words suffice for all previously
selected record windows. This is absolute continuity of the complete
path-field observation on the original experiment and its record
label, including any previously imposed full reference test. -/
theorem variable_record_reference {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {p : Seed} (hp : p.good) {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω→X} {Y : Ω→Radial×ModField punctured p.r}
    {Q : X→Measure (Radial×ModField punctured p.r)} (hQ : Given P R Y Q)
    (w v : X→ℝ) (z : X→ℂ) (x : ℝ) (hw : Measurable w) (hz : Measurable z)
    (hzim : ∀ a,8<(z a).im) (label : X→Side×ℚ) (hlabel : Measurable label)
    {D : Set X} (hD : MeasurableSet D)
    (hActual : ∀ᵐ ω∂P,(Y ω).1.valid ∧ (Y ω).1.life=⊤ ∧ Continuous (Y ω).1.W ∧ (Y ω).1.tip 0=cis (w (R ω)))
    (hgraph : ∀ᵐ a∂P.map R,a∈D →
      let o := before (w a) (v a) p.ρ (z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ ∧ o.planeGraph p (Q a) ∧
      ∀ᵐ y∂Q a,y.1.valid ∧ y.1.life=⊤ ∧ Continuous y.1.W ∧ y.1.tip 0=cis (w a)) :
    ∃ T : X×(Radial×ModField punctured p.r)→Curve×Fld (hCap (2*1)),Measurable T ∧
      (∀ i : Side×ℚ,
        let P' := P.restrict {ω | R ω∈D ∧ label (R ω)=i}
        let L := (paired p.q (Word.one i.1 (i.2:ℝ) p.ρ)).map (fun y=>
          (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2))
        let A := fun ω=>
          let o := before (w (R ω)) (v (R ω)) p.ρ (z (R ω)) 1 x
          (o.cut (Y ω).1,o.anchored p (Y ω).2)
        P'.map A≪L ∧ AEMeasurable A P' ∧ A=ᵐ[P'] (fun ω=>T (R ω,Y ω))) ∧
      ∀ B : Set (X×(Curve×Fld (hCap (2*1)))), MeasurableSet B →
        (∀ᵐ a∂P.map R,a∈D → ∀ᵐ y∂(paired p.q (Word.one (label a).1 ((label a).2:ℝ) p.ρ)).map
          (fun y=>(y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),(a,y)∈B) →
        ∀ᵐ ω∂P,R ω∈D →
          let o := before (w (R ω)) (v (R ω)) p.ρ (z (R ω)) 1 x
          (R ω,(o.cut (Y ω).1,o.anchored p (Y ω).2))∈B := by
  obtain ⟨T,hT,E,hE,hPoint,hTe⟩ := variable_record_observation hp w v z x hw hz hzim
  let L := fun i : Side×ℚ=>(paired p.q (Word.one i.1 (i.2:ℝ) p.ρ)).map (fun y=>
    (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2))
  have hAC : ∀ᵐ a∂P.map R,a∈D → (Q a).map (fun y=>T (a,y))≪L (label a) := by
    filter_upwards [hgraph] with a ha hd
    obtain ⟨hv,hu,hi,hword,hg,hr⟩ := ha hd
    have hac := (hTe a (Q a) hv hu hi hg hr).1
    unfold Opening.reference at hac
    rw [hword] at hac
    exact hac
  have hFull : ∀ᵐ a∂P.map R,a∈D → ∀ᵐ y∂Q a,(a,y)∈E := by
    filter_upwards [hgraph] with a ha hd
    obtain ⟨hv,hu,hi,_,hg,hr⟩ := ha hd
    exact (hTe a (Q a) hv hu hi hg hr).2
  have hEvent : MeasurableSet {u : X×(Radial×ModField punctured p.r) | u.1∈D → u∈E} := by
    rw [show {u : X×(Radial×ModField punctured p.r) | u.1∈D → u∈E}=(Prod.fst ⁻¹' D)ᶜ∪E by
      ext u;simp [imp_iff_not_or]]
    exact (measurable_fst hD).compl.union hE
  have hEF : ∀ᵐ ω∂P,R ω∈D → (R ω,Y ω)∈E := N1_1.ae_of_given hQ hEvent (by
    filter_upwards [hFull] with a ha
    by_cases hd : a∈D
    · exact (ha hd).mono fun y hy=>fun _=>hy
    · exact Eventually.of_forall fun y h=>False.elim (hd h))
  have hReady := ae_of_ae_map hQ.1 hgraph
  have hL := conditional_record_read hQ T hT label hlabel hD L hAC
  refine ⟨T,hT,?_,?_⟩
  · intro i
    let P' := P.restrict {ω | R ω∈D ∧ label (R ω)=i}
    let A := fun ω=>let o := before (w (R ω)) (v (R ω)) p.ρ (z (R ω)) 1 x
      (o.cut (Y ω).1,o.anchored p (Y ω).2)
    have he : A=ᵐ[P'] (fun ω=>T (R ω,Y ω)) := by
      have hDP : ∀ᵐ ω∂P',R ω∈D := by
        have hm : NullMeasurableSet {ω | R ω∈D ∧ label (R ω)=i} P :=
          (hQ.1.nullMeasurableSet_preimage (hD.inter (hlabel (measurableSet_singleton i))))
        exact (ae_restrict_mem₀ hm).mono fun ω hw=>hw.1
      filter_upwards [ae_restrict_of_ae hEF,ae_restrict_of_ae hReady,ae_restrict_of_ae hActual,hDP]
        with ω he hr ha hd
      have hv := hr hd
      exact (hPoint (R ω) (Y ω) (he hd) hv.1 hv.2.1 hv.2.2.1 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2).symm
    refine ⟨?_,(hL i).2.congr he.symm,he⟩
    rw [Measure.map_congr he]
    exact (hL i).1
  · intro B hB hFullB
    have hTest := ae_conditional_record_test hQ T hT label hD L hAC hB hFullB
    filter_upwards [hTest,hEF,hReady,hActual] with ω ht he hr ha hd
    obtain ⟨hv,hu,hi,_,_,_⟩ := hr hd
    have hEq := hPoint (R ω) (Y ω) (he hd) hv hu hi ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
    rw [←hEq]
    exact ht hd

end IGBlueprint.Lib.N28_2
