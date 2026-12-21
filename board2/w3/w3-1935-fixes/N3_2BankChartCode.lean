import IGBlueprint.Lib.N3_2BankDomain
import IGBlueprint.Lib.N5_3RandomPocketField

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Classical TopologicalSpace

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE N5_3 N4_5J
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace IGBlueprint.H := N1_1.isOpen_H.locallyCompactSpace
local instance : Nonempty IGBlueprint.H := ⟨⟨Complex.I,by simp [IGBlueprint.H,QuantumZipper.H]⟩⟩

abbrev BankLiftMap := C(↥IGBlueprint.H,ℝ)

/-- A witnessed bank chart with its continuous lift on the normalized
half-plane. Agreement on a dense sequence determines the witness. -/
def bankChartWitness (A : BankMap × ℂ → ℝ) : Set (BankMap × UpperMap × BankLiftMap) :=
  {p | Function.Injective p.1 ∧ DifferentiableOn ℂ (upperVal p.2.1) IGBlueprint.H ∧
    (∀ z : IGBlueprint.H,p.1 (upperPt z)=pt (p.2.1 z)) ∧
    (∀ z : IGBlueprint.H,p.1 (upperPt z)∈half) ∧
    ∀ n : ℕ,p.2.2 (denseSeq IGBlueprint.H n)=A (p.1,denseSeq IGBlueprint.H n)}

theorem measurableSet_bankChartWitness {A : BankMap × ℂ → ℝ} (hA : Measurable A) :
    MeasurableSet (bankChartWitness A) := by
  unfold bankChartWitness
  simp only [setOf_and]
  refine (bankMap_injective.preimage measurable_fst).inter
    ((analytic_closed.measurableSet.preimage measurable_snd.fst).inter
      ((all_closed ?_).inter ((all_open ?_).inter ?_)))
  · intro z
    exact isClosed_eq (by fun_prop) (OnePoint.continuous_coe.comp (by fun_prop))
  · exact N1_1.isOpen_half.preimage (by fun_prop)
  · rw [show {p : BankMap × UpperMap × BankLiftMap | ∀ n : ℕ,p.2.2 (denseSeq IGBlueprint.H n)=A (p.1,denseSeq IGBlueprint.H n)} =
        ⋂ n : ℕ,{p : BankMap × UpperMap × BankLiftMap | p.2.2 (denseSeq IGBlueprint.H n)=A (p.1,denseSeq IGBlueprint.H n)} by ext; simp]
    exact MeasurableSet.iInter fun n=>measurableSet_eq_fun
      ((ContinuousMap.measurable_eval _).comp measurable_snd.snd)
      (hA.comp (measurable_fst.prodMk measurable_const))

theorem bankChartWitness_inj {A : BankMap × ℂ → ℝ} : InjOn Prod.fst (bankChartWitness A) := by
  intro p hp q hq he
  apply Prod.ext he
  apply Prod.ext
  · apply ContinuousMap.ext
    intro z
    exact OnePoint.coe_injective ((hp.2.2.1 z).symm.trans ((congrArg (fun f : BankMap=>f (upperPt z)) he).trans (hq.2.2.1 z)))
  · apply ContinuousMap.ext
    have hEq : (p.2.2 : IGBlueprint.H → ℝ)=q.2.2 :=
      Continuous.ext_on (denseRange_denseSeq IGBlueprint.H) p.2.2.continuous q.2.2.continuous (by
        rintro _ ⟨n,rfl⟩
        exact (hp.2.2.2.2 n).trans ((congrArg (fun f : BankMap=>A (f,denseSeq IGBlueprint.H n)) he).trans (hq.2.2.2.2 n).symm))
    intro z; exact congrFun hEq z

/-- A Borel family of conformal charts with a continuous lift everywhere.
Every actual normalized bank chart is read exactly on its open domain;
the identity chart provides a total version outside the witnessed set. -/
theorem exists_bank_chart_code (s : Side) :
    ∃ c : BankMap → Chart,(∀ b,(c b).IsConformal) ∧
      (∀ z,MeasurableSet {b | z∈(c b).dom}) ∧
      (∀ z,Measurable (fun b=>(c b).1 z)) ∧
      (∀ z,Measurable (fun b=>(c b).2.2 z)) ∧
      (∀ b,ContinuousOn (c b).2.2 (c b).dom) ∧
      ∀ (p : Pocket) (C : Curve) (b : BankMap),p.ofChord C  →  p.side=s  → 
        EqOn (fillChart b) p.chart (closure half)  → 
        (c b).dom=p.dom ∧ EqOn (c b).2.1 (localCoord p.chart) IGBlueprint.H ∧
          EqOn (c b).1 (fun z=>value (InverseOn p.chart (closure half) (pt z))) p.dom ∧
          ∀ z∈IGBlueprint.H,(c b).2.2 ((c b).2.1 z)=p.arg z := by
  obtain ⟨A,hAm,hAe⟩ := exists_calibrated_arg s
  let E := bankChartWitness A
  let good := Prod.fst '' E
  have hEm : MeasurableSet E := measurableSet_bankChartWitness hAm
  have hg : MeasurableSet good := hEm.image_of_measurable_injOn measurable_fst bankChartWitness_inj
  let ψ : BankMap → BankLiftMap := fun b=>Classical.epsilon (fun l=>∃ u,(b,u,l)∈E)
  obtain ⟨L,hLm,hLe⟩ := AeFactor.exists_factor (ψ:=ψ) measurable_fst measurable_snd.snd hEm (by
    intro p hp
    have h := Classical.epsilon_spec (p:=fun l : BankLiftMap=>∃ u,(p.1,u,l)∈E) ⟨p.2.2,p.2.1,hp⟩
    obtain ⟨u,hu⟩ := h
    exact congrArg (fun p : BankMap × UpperMap × BankLiftMap=>p.2.2) (bankChartWitness_inj hp hu rfl))
  let F : BankMap → ℂ → ℂ := fun b z=>localCoord (fillChart b) z
  let G : BankMap → ℂ → ℂ := fun b z=>bankInverseValue (b,z)
  let lift : BankMap → ℂ → ℝ := fun b z=>if hz : G b z∈IGBlueprint.H then L b ⟨G b z,hz⟩ else 0
  let c : BankMap → Chart := fun b=>if b∈good then (G b,F b,lift b) else Chart.id
  have hGm (z : ℂ) : Measurable (fun b=>G b z) := measurable_bankInverseValue.comp (measurable_id.prodMk measurable_const)
  have hFm (z : ℂ) : Measurable (fun b=>F b z) := measurable_bankLocalCoord.comp (measurable_id.prodMk measurable_const)
  have hLiftm (z : ℂ) : Measurable (fun b=>lift b z) := by
    have hH : MeasurableSet {b | G b z∈IGBlueprint.H} := hGm z N1_1.isOpen_H.measurableSet
    let q : BankMap → IGBlueprint.H := fun b=>if h : G b z∈IGBlueprint.H then ⟨G b z,h⟩ else ⟨Complex.I,by simp [IGBlueprint.H,QuantumZipper.H]⟩
    have hq : Measurable q := by
      apply Measurable.subtype_mk
      have he : (fun b=>(q b:ℂ))=fun b=>if G b z∈IGBlueprint.H then G b z else Complex.I := by
        funext b; by_cases h : G b z∈IGBlueprint.H <;> simp [q,h]
      change Measurable (fun b=>(q b:ℂ))
      rw [he]
      exact Measurable.ite hH (hGm z) measurable_const
    have he : (fun b=>lift b z)=fun b=>if G b z∈IGBlueprint.H then L b (q b) else 0 := by
      funext b; by_cases h : G b z∈IGBlueprint.H <;> simp [lift,q,h]
    rw [he]
    exact Measurable.ite hH (continuous_eval.measurable.comp (hLm.prodMk hq)) measurable_const
  have hc (b : BankMap) : (c b).IsConformal := by
    by_cases hb : b∈good
    · obtain ⟨p,hp,rfl⟩ := hb
      have hF (z : ℂ) (hz : z∈IGBlueprint.H) : F p.1 z=p.2.1 ⟨z,hz⟩ := by
        change value (fillChart p.1 (pt z))=_
        rw [fill_at _ (subset_closure (N6_6.pt_mem_half hz))]
        change value (p.1 (upperPt ⟨z,hz⟩))=_
        rw [hp.2.2.1 ⟨z,hz⟩]
        rfl
      rw [show c p.1=(if p.1∈good then (G p.1,F p.1,lift p.1) else Chart.id) from rfl,if_pos (show p.1∈good from ⟨p,hp,rfl⟩)]
      refine ⟨hp.2.1.congr (fun z hz=>(hF z hz).trans (upper_on _ _).symm),?_,?_⟩
      · intro z hz
        change F p.1 z∈IGBlueprint.H
        rw [hF z hz]
        exact N1_1.pt_mem_half_iff.1 (hp.2.2.1 ⟨z,hz⟩ ▸ hp.2.2.2.1 ⟨z,hz⟩)
      · intro z hz
        change G p.1 (F p.1 z)=z
        unfold G
        rw [hF z hz,bankInverseValue_eq hp.1 (upperPt ⟨z,hz⟩) (hp.2.2.1 _)]
        rfl
    · simp only [c,if_neg hb]; exact Chart.isConformal_id
  have hmF (z : ℂ) : Measurable (fun b=>(c b).1 z) := by
    have he : (fun b=>(c b).1 z)=fun b=>if b∈good then G b z else z := by funext b; by_cases h : b∈good <;> simp [c,h,Chart.id]
    rw [he]
    exact Measurable.ite hg (hGm z) measurable_const
  have hmL (z : ℂ) : Measurable (fun b=>(c b).2.2 z) := by
    have he : (fun b=>(c b).2.2 z)=fun b=>if b∈good then lift b z else 0 := by funext b; by_cases h : b∈good <;> simp [c,h,Chart.id]
    rw [he]
    exact Measurable.ite hg (hLiftm z) measurable_const
  have hdom (z : ℂ) : MeasurableSet {b | z∈(c b).dom} := by
    have he : {b | z∈(c b).dom}=(good∩{b | G b z∈IGBlueprint.H ∧ F b (G b z)=z})∪
        (if z∈IGBlueprint.H then goodᶜ else ∅) := by
      ext b
      by_cases hb : b∈good
      · rw [mem_setOf_eq,(hc b).mem_dom_iff,show c b=(G b,F b,lift b) from if_pos hb]
        change (G b z∈IGBlueprint.H ∧ F b (G b z)=z) ↔
          (b∈good ∧ G b z∈IGBlueprint.H ∧ F b (G b z)=z) ∨
            b∈(if z∈IGBlueprint.H then goodᶜ else ∅)
        by_cases hz : z∈IGBlueprint.H
        · simp [hz,hb]
        · simp [hz,hb]
      · rw [mem_setOf_eq,(hc b).mem_dom_iff,show c b=Chart.id from if_neg hb]
        change (z∈IGBlueprint.H ∧ z=z) ↔
          (b∈good ∧ G b z∈IGBlueprint.H ∧ F b (G b z)=z) ∨
            b∈(if z∈IGBlueprint.H then goodᶜ else ∅)
        by_cases hz : z∈IGBlueprint.H
        · simp [hz,hb]
        · simp [hz,hb]
    rw [he]
    have hG := hGm z N1_1.isOpen_H.measurableSet
    have hF : Measurable (fun b=>F b (G b z)) := measurable_bankLocalCoord.comp (measurable_id.prodMk (hGm z))
    exact (hg.inter (hG.inter (measurableSet_eq_fun hF measurable_const))).union
      (by split <;> simp [hg.compl])
  have hLc (b : BankMap) : ContinuousOn (c b).2.2 (c b).dom := by
    by_cases hb : b∈good
    · have hmap : MapsTo ((c b).1) (c b).dom IGBlueprint.H := fun z hz=>(hc b).fwd_mem hz
      rw [continuousOn_iff_continuous_restrict]
      let J : (c b).dom → IGBlueprint.H := fun z=>⟨(c b).1 z,hmap z.2⟩
      have hJ : Continuous J := (continuousOn_iff_continuous_restrict.1 (hc b).differentiableOn_fwd.continuousOn).subtype_mk _
      have hEq : (fun z : (c b).dom=>(c b).2.2 z)=fun z=>L b (J z) := by
        funext z
        have h := hmap z.2
        change (c b).1 z∈IGBlueprint.H at h
        simp only [c,if_pos hb] at h ⊢
        simp [lift,J,c,hb,h]
      change Continuous (fun z : (c b).dom=>(c b).2.2 z)
      rw [hEq]
      exact (L b).continuous.comp hJ
    · simp only [c,if_neg hb]; exact continuous_const.continuousOn
  refine ⟨c,hc,hdom,hmF,hmL,hLc,fun p C b hp hs hb=>?_⟩
  let u : UpperMap := ⟨_,continuousOn_iff_continuous_restrict.1 (pocket_facts hp).1.continuousOn⟩
  let l : BankLiftMap := ⟨_,continuousOn_iff_continuous_restrict.1 (pocket_facts hp).2.2.2.2⟩
  have hF : EqOn (F b) (localCoord p.chart) IGBlueprint.H :=
    fun z hz=>congrArg value (hb (N1_1.pt_mem_cl hz.le))
  have hmem : (b,u,l)∈E := by
    refine ⟨fun x y he=>Subtype.ext (hp.2.2.2.2.1.2 x.2 y.2 (by rw [←hb x.2,←hb y.2]; simpa [fill_at] using he)),
      (pocket_facts hp).1.congr (fun z hz=>by change z∈IGBlueprint.H at hz; simp [upperVal,u,hz]),?_,?_,?_⟩
    · intro z
      rw [←fill_at b (upperPt z).2,hb (upperPt z).2]
      exact N17_2Chart.chart_pt (fun h=>N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp h).1) hp.2.2.2.2.1 z.2
    · intro z
      rw [←fill_at b (upperPt z).2,hb (upperPt z).2]
      exact (N6_6Region.dom_in hp (hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo (N6_6.pt_mem_half z.2))).1
    · intro n
      exact (hAe p C b hp hs hb (denseSeq IGBlueprint.H n).2).symm
  have hbG : b∈good := ⟨(b,u,l),hmem,rfl⟩
  have hc' : c b=(G b,F b,lift b) := if_pos hbG
  have hd : (c b).dom=p.dom := by
    apply TopologicalSpace.Opens.ext
    rw [(hc b).coe_dom,hc']
    change F b '' IGBlueprint.H=points p.dom
    rw [hF.image_eq]
    exact (pocket_facts hp).2.2.2.1
  refine ⟨hd,by rw [hc']; exact hF,?_,?_⟩
  · intro z hz
    rw [hc']
    exact (bankInverseValue_actual hp hb z).2 hz
  · intro z hz
    have hleft := (hc b).2.2 z hz
    rw [hc'] at hleft ⊢
    change G b (F b z)=z at hleft
    change lift b (F b z)=p.arg z
    unfold lift
    rw [hleft,dif_pos hz,←hLe (b,u,l) hmem]
    rfl

end IGBlueprint.Lib.N3_2
