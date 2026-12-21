import IGBlueprint.Lib.N3_2BankChartCode

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric TopologicalSpace
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open IGBlueprint InteractingSLE
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- A compact test region hitting the image of a bank boundary is a
closed event of the compact chart code. -/
def bankBoundaryHits (K : Set ℂ) : Set BankMap :=
  {b|∃ u : BankDomain,u.val∉half ∧ b u∈pt '' K}

theorem isClosed_bankBoundaryHits {K : Set ℂ} (hK : IsCompact K) :
    IsClosed (bankBoundaryHits K) := by
  have h₁ : IsClosed {p : BankMap×BankDomain|p.2.val∉half} :=
    N1_1.isOpen_half.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)
  have h₂ : IsClosed {p : BankMap×BankDomain|p.1 p.2∈pt '' K} :=
    (hK.image OnePoint.continuous_coe).isClosed.preimage continuous_eval
  have h := isClosedMap_fst_of_compactSpace _ (h₁.inter h₂)
  convert h using 1
  ext b
  simp [bankBoundaryHits,mem_image]

/-- A real closed ball is inside an actual coded bank chart exactly
when its center is inside and its points miss the compact bank image
of the boundary. The ball may touch neither bank nor corner. -/
theorem bank_compact_ball_iff {b : BankMap} {c : Chart} (hc : c.IsConformal)
    (hinj : Function.Injective b)
    (hmap : ∀ z : IGBlueprint.H,b (upperPt z)=pt (c.2.1 z))
    {z : ℂ} {r : ℝ} (hr : 0≤r) :
    closedBall z r⊆c.dom↔z∈c.dom ∧ b∉bankBoundaryHits (closedBall z r) := by
  have hsub : pt '' (c.dom:Set ℂ)⊆range b := by
    rintro _ ⟨w,hw,rfl⟩
    have h' : c.1 w∈IGBlueprint.H := hc.fwd_mem hw
    let u : IGBlueprint.H := ⟨c.1 w,h'⟩
    exact ⟨upperPt u,(hmap u).trans (congrArg pt (hc.inv_fwd hw))⟩
  have hcl : pt '' closure (c.dom:Set ℂ)⊆range b := by
    rintro _ ⟨w,hw,rfl⟩
    exact (closure_minimal hsub (isCompact_range b.continuous).isClosed)
      (mem_closure_image OnePoint.continuous_coe.continuousAt hw)
  have hsep : ∀ u : BankDomain,u.val∉half→b u∉pt '' (c.dom:Set ℂ) := by
    intro u hu he
    obtain ⟨w,hw,he⟩ := he
    let v : IGBlueprint.H := ⟨c.1 w,hc.fwd_mem hw⟩
    have hv := (hmap v).trans (congrArg pt (hc.inv_fwd hw))
    have h' := hinj (he.symm.trans hv.symm)
    exact hu (by rw [h']; exact N6_6.pt_mem_half v.2)
  constructor
  · intro h
    refine ⟨h (mem_closedBall_self hr),?_⟩
    rintro ⟨u,hu,w,hw,he⟩
    exact hsep u hu ⟨w,h hw,he⟩
  · rintro ⟨hz,hb⟩
    apply (convex_closedBall z r).isPreconnected.subset_of_closure_inter_subset c.dom.isOpen
      ⟨z,mem_closedBall_self hr,hz⟩
    intro w hw
    have hwC : w∈closedBall z r := hw.2
    have hwCl : w∈closure (c.dom:Set ℂ) := hw.1
    by_contra hn
    obtain ⟨u,hu⟩ := hcl ⟨w,hwCl,rfl⟩
    have hu' : u.val∉half := by
      intro huH
      obtain ⟨v,hv,he⟩ := huH
      let v' : IGBlueprint.H := ⟨v,hv⟩
      have hU : u=upperPt v' := Subtype.ext he.symm
      rw [hU,hmap] at hu
      have he' := OnePoint.coe_injective hu
      apply hn
      rw [←he']
      exact hc.inv_mem_dom hv
    exact hb ⟨u,hu',w,hwC,hu.symm⟩

open N5_3 N4_5J
local instance : LocallyCompactSpace IGBlueprint.H := N1_1.isOpen_H.locallyCompactSpace
local instance : Nonempty IGBlueprint.H := ⟨⟨Complex.I,by simp [IGBlueprint.H,QuantumZipper.H]⟩⟩

theorem exists_bank_chart_compact_code (s : Side) :
    ∃ c : BankMap → Chart,(∀ b,(c b).IsConformal) ∧
      (∀ z,MeasurableSet {b | z∈(c b).dom}) ∧
      (∀ z r,MeasurableSet {b | closedBall z r⊆((c b).dom : Set ℂ)}) ∧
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
  have hCm (z : ℂ) (r : ℝ) : MeasurableSet {b|closedBall z r⊆((c b).dom : Set ℂ)} := by
    by_cases hr : 0≤r
    · let E₁ := good ∩ ({b|z∈(c b).dom}∩(bankBoundaryHits (closedBall z r))ᶜ)
      let E₂ := if closedBall z r⊆(Chart.id.dom : Set ℂ) then goodᶜ else ∅
      have hE₁ : MeasurableSet E₁ := hg.inter ((hdom z).inter (isClosed_bankBoundaryHits (isCompact_closedBall z r)).measurableSet.compl)
      have hE₂ : MeasurableSet E₂ := by unfold E₂;split <;> simp [hg.compl]
      have he : {b|closedBall z r⊆((c b).dom : Set ℂ)}=E₁∪E₂ := by
        ext b
        by_cases hb : b∈good
        · obtain ⟨p,hp,rfl⟩ := hb
          have hb : p.1∈good := ⟨p,hp,rfl⟩
          have hmap (u : IGBlueprint.H) : p.1 (upperPt u)=pt ((c p.1).2.1 u) := by
            rw [show c p.1=(G p.1,F p.1,lift p.1) from if_pos hb]
            change p.1 (upperPt u)=pt (F p.1 u)
            have he := hp.2.2.1 u
            rw [he]
            congr 1
            change p.2.1 u=value (fillChart p.1 (pt (u:ℂ)))
            rw [fill_at _ (upperPt u).2]
            change p.2.1 u=value (p.1 (upperPt u))
            rw [he]
            rfl
          have hiff := bank_compact_ball_iff (hc p.1) hp.1 hmap hr (z:=z)
          simpa [E₁,E₂,hb] using hiff
        · have hc' : c b=Chart.id := if_neg hb
          simp [E₁,E₂,hb,hc']
      rw [he]
      exact hE₁.union hE₂
    · have he : closedBall z r=∅ := closedBall_eq_empty.2 (lt_of_not_ge hr)
      simp [he]
  refine ⟨c,hc,hdom,hCm,hmF,hmL,hLc,fun p C b hp hs hb=>?_⟩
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
