import IGBlueprint.Lib.N24_3ActualMarkedImage
import IGBlueprint.Lib.N24_3ActualReverseMarks
import IGBlueprint.Lib.N24_3CutOrderTransport
import IGBlueprint.Lib.N24_3ActualGroundedTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib N21_3 N23_1 N20_0
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- Equal physical hulls at an equal capacity have literally equal
canonical chart and real-logarithm reads. -/
theorem actual_exterior_reads_congr {e z : PlaneRay} {s : ℝ}
    (h : e.trace s=z.trace s) :
    e.inv s=z.inv s ∧ extQ e s=extQ z s ∧ extL e s=extL z s := by
  have hi : e.inv s=z.inv s := by unfold PlaneRay.inv;rw [h]
  have hj : e.jCoord s=z.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hi]
  have he : e.exterior s=z.exterior s := by unfold PlaneRay.exterior PlaneRay.domain;rw [h]
  refine ⟨hi,?_,?_⟩ <;>
    simp only [extQ,extL,extDisc,PlaneRay.extLog,hi,hj,he]

/-- Any continuous absolutely stopped geometric ray meets the
countable goodness test used in the total Borel image reads. -/
theorem goodCond_of_planeCont_geometric {e : PlaneRay} {T : ℝ}
    (he : e∈planeCont) (hg : e.geometricTo T) : GoodCond e := by
  refine ⟨he.1,fun k=>?_⟩
  obtain ⟨a,ha⟩ := eventually_atBot.1 (hg.1.eventually
    (closedBall_mem_nhds (0:ℂ) (show 0<1/((k:ℝ)+1) by positivity)))
  obtain ⟨N,hN⟩ := exists_nat_ge (-a)
  refine ⟨N,fun q=>?_⟩
  simpa [mem_closedBall,dist_zero_right] using ha q.1 (by linarith [q.2])

set_option maxHeartbeats 1000000 in
/-- The forward Borel marked image and the inverse-chart Borel
marked image recover the exact absolute source cutoff, with the
inverse physical capacity clock and unchanged full mark lifts. -/
theorem exists_inverse_marked_images {c : InteriorChart} (hc : c.good)
    (h0 : (0:ℂ)∈points c.U)
    (W : ℂ≃ₜℂ) (hW0 : W 0=0)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOU : O⊆points c.U) (hOconn : IsPreconnected (pt '' O)ᶜ)
    (hWF : EqOn W c.f O) :
    ∃ θ θ' : PlaneRay×ℝ→ℝ,Measurable θ ∧ Measurable θ' ∧
      (∀ e s,e∈planeCont→ GoodCond e→(hullNC e s).map W W.continuous∈ExteriorHull→
        θ (e,s)=hullCapacity ((hullNC e s).map W W.continuous)) ∧
      (∀ e s,e∈planeCont→ GoodCond e→(hullNC e s).map W.symm W.symm.continuous∈ExteriorHull→
        θ' (e,s)=hullCapacity ((hullNC e s).map W.symm W.symm.continuous)) ∧
      ∃ B B' : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ,Measurable B ∧ Measurable B' ∧
      ∀ (e : PlaneRay) (T : ℝ),e∈planeCont→ GoodCond e→ e.geometricTo T→ e.trace T⊆O→
        let y := markedTransport W θ B (e,T)
        let T' := θ (e,T)
        let z := markedTransport W.symm θ' B' (y,T')
        y∈planeCont ∧ GoodCond y ∧ rawMarkedTransport W θ B (e,T)∈planeCont ∧ y.geometricTo T' ∧ y.absolute T'=y ∧
        θ' (y,T')=T ∧ z=e.absolute T ∧
        (e.coherentTo T→ y.coherentTo T') ∧ (e.passiveTo T→ y.passiveTo T') ∧
        ∃ σ : ℝ≃oℝ,(∀ s≤T,σ s=θ (e,s) ∧ θ' (y,σ s)=s) ∧
          (∀ u,y.η u=W (e.η (min T (σ.symm u)))) ∧
          (∀ s≤T,∀ k,flowing k→∀ m,properData c.U m→∀ M : Fld c.U,
            e.grounded (Seed.flow k 0 0) m s M→
            y.grounded (Seed.flow k 0 0) (c.imageMean k m) (σ s) (c.write k M)) ∧
          ∃ A C : ℝ→ℂ→ℂ,PhysicalChartHistory e y T σ W c O A C ∧
            (∀ s≤T,(y.U (σ s),y.X (σ s))=imageMark (fun x=>x+closedArgument
              (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s)) ∧
            ∀ s≤T,A s (cis ((e.inward s).W 0))=cis (-y.U (σ s)) := by
  have hc' := reverse_chart_good hc h0
  have hW0' : W.symm 0=0 := (W.symm_apply_eq).2 hW0.symm
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨x,hx,rfl⟩
    rw [hWF hx]
    exact (chart_bijections hc).1.2.mapsTo (hOU hx)
  have hWrev : EqOn W.symm c.g (W '' O) := by
    rintro z ⟨x,hx,rfl⟩
    rw [W.symm_apply_apply,hWF hx,hc.2.2.2.2.2.1.1 (hOU hx)]
  have hOWc : IsCompact (closure (W '' O)) := by
    rw [←image_closure_of_isCompact hOc W.continuous.continuousOn]
    exact hOc.image W.continuous
  have hOWconn : IsPreconnected (pt '' (W '' O))ᶜ := by
    have h := hOconn.image W.onePointCongr W.onePointCongr.continuous.continuousOn
    rw [W.onePointCongr.image_compl,image_image] at h
    rw [image_image]
    exact h
  obtain ⟨θ,hθ,hθeq,B,hB,hF⟩ := exists_actual_marked_image hc W hW0 hO hOc hOU hOconn hWF
  obtain ⟨θ',hθ',hθeq',B',hB',hG⟩ := exists_actual_marked_image hc' W.symm hW0'
    (W.isOpenMap O hO) hOWc hOV hOWconn hWrev
  refine ⟨θ,θ',hθ,hθ',hθeq,hθeq',B,B',hB,hB',?_⟩
  intro e T hec heg heg' hTO y T' z
  obtain ⟨σ,hσ,hcap,hyη,hyc,hraw,hyg,hyabs,A,C,hAC,hyMarks,htip⟩ := hF e T hec heg heg' hTO
  have hT' : T'=σ T := (hσ T le_rfl).symm
  have hyGood := goodCond_of_planeCont_geometric hyc hyg
  have hytrace (s : ℝ) (hs : s≤T) : y.trace (σ s)=W '' e.trace s := by
    have hh := trace_chart_of_order_clock W hW0 σ.symm (e:=e) (y:=y) (t:=σ s)
      (fun u hu=>by
        rw [hyη,min_eq_right]
        rw [←σ.symm_apply_apply T]
        exact σ.symm.monotone (hu.trans (σ.monotone hs)))
    simpa using hh
  have hyTO : y.trace T'⊆W '' O := by rw [hT',hytrace T le_rfl];exact image_mono hTO
  obtain ⟨τ,hτ,hcap',hzη,hzc,hraw',hzg,hzabs,A',C',hA'C',hzMarks,-⟩ :=
    hG y T' hyc hyGood (hT'.symm ▸ hyg) hyTO
  have hztrace (s : ℝ) (hs : s≤T) : z.trace (τ (σ s))=e.trace s := by
    have hs' : σ s≤T' := by rw [hT'];exact σ.monotone hs
    have hh := trace_chart_of_order_clock W.symm hW0' τ.symm (e:=y) (y:=z) (t:=τ (σ s))
      (fun u hu=>by
        rw [hzη,min_eq_right]
        rw [←τ.symm_apply_apply T']
        exact τ.symm.monotone (hu.trans (τ.monotone hs')))
    rw [τ.symm_apply_apply,hytrace s hs,image_image] at hh
    simpa using hh
  have hinvClock (s : ℝ) (hs : s≤T) : τ (σ s)=s := by
    have hs' : σ s≤T' := by rw [hT'];exact σ.monotone hs
    exact capacity_eq_of_exterior_eq (zero_mem_trace z _) (zero_mem_trace e s)
      ((hzg.2.2.2 _ (τ.monotone hs')).2.1).1 ((heg'.2.2.2 s hs).2.1).1
      (congrArg unboundedComp (hztrace s hs))
  have hzT : τ T'=T := by rw [hT',hinvClock T le_rfl]
  have hzreads (s : ℝ) (hs : s≤T) : z.inv s=e.inv s ∧ extQ z s=extQ e s ∧ extL z s=extL e s := by
    have hh := hztrace s hs
    rw [hinvClock s hs] at hh
    exact actual_exterior_reads_congr hh
  have hηprefix (s : ℝ) (hs : s≤T) : z.η s=e.η s := by
    have hs' : σ s≤T' := by rw [hT'];exact σ.monotone hs
    have h : z.η (τ (σ s))=e.η s := by
      rw [hzη,τ.symm_apply_apply,min_eq_right hs',hyη,σ.symm_apply_apply,
        min_eq_right hs,W.symm_apply_apply]
    rwa [hinvClock s hs] at h
  let ell (s x : ℝ) := x+closedArgument
    (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)
  let ell' (u x : ℝ) := x+closedArgument
    (relativeArgument y z u (τ u) W.symm (totalChartArgument (reverseInteriorChart c)) (A' u)) (cis x)
  have hInvLift (s : ℝ) (hs : s≤T) : Function.LeftInverse (ell' (σ s)) (ell s) := by
    have hs' : σ s≤T' := by rw [hT'];exact σ.monotone hs
    obtain ⟨r,hr,hr1,hAd,hAi,hAn,hAcl⟩ := hAC.collar s hs
    obtain ⟨r',hr',hr'1,hBd,hBi,hBn,hBcl⟩ := hA'C'.collar (σ s) hs'
    obtain ⟨hi,hQ,hL⟩ := hzreads s hs
    have hBchart (v : ℂ) (hv : v∈D) :
        e.inv s (pt (A' (σ s) v))=W.symm.onePointCongr (y.inv (σ s) (pt v)) := by
      have hh := hA'C'.chart (σ s) hs' v hv
      rwa [hinvClock s hs,hi] at hh
    have hBA : LeftInvOn (A' (σ s)) (A s) D := by
      intro v hv
      apply OnePoint.coe_injective
      apply ((heg'.2.2.2 s hs).2.1).1.1.1.2.2.1.injOn
        (mem_image_of_mem pt ((hA'C'.bijA (σ s) hs').mapsTo ((hAC.bijA s hs).mapsTo hv)))
        (mem_image_of_mem pt hv)
      rw [hBchart _ ((hAC.bijA s hs).mapsTo hv),hAC.chart s hs v hv]
      exact W.onePointCongr.symm_apply_apply _
    have hC := actual_inverse_circle_lifts ((heg'.2.2.2 s hs).2.1).1
      ((hyg.2.2.2 _ (σ.monotone hs)).2.1).1 hc hc' W hO hOU hWF (hAC.contA s hs)
      (hAC.bijA s hs) (hA'C'.bijA (σ s) hs') hBA (hAC.chart s hs) hBchart (hAC.unit s hs)
      hr hr1 hr' hr'1 hAd hAi hAn hAcl hBd hBi hBn hBcl
    have hLift := (physical_chart_lift_history hc hO hOU hWF hAC heg'
      (fun u hu=>((hyg.2.2.2 u hu).2.1).1) s hs).2.1
    intro x
    change ell' (σ s) (ell s x)=x
    dsimp [ell',ell]
    rw [hinvClock s hs]
    have hrel : relativeArgument y z (σ s) s=relativeArgument y e (σ s) s := by
      funext W' a' A' w
      simp only [relativeArgument,hi,hQ,hL]
    rw [hrel,hLift x]
    have h := hC (cis x) (norm_cis x)
    try simp only [relativeArgument] at h
    rw [h]
    ring
  have hmarkPrefix (s : ℝ) (hs : s≤T) : (z.U s,z.X s)=(e.U s,e.X s) := by
    have hs' : σ s≤T' := by rw [hT'];exact σ.monotone hs
    have hb := hyMarks s hs
    have hd : (z.U (τ (σ s)),z.X (τ (σ s)))=imageMark (ell' (σ s)) (y.U (σ s)) (y.X (σ s)) :=
      hzMarks (σ s) hs'
    rw [hinvClock s hs] at hd
    rw [hd,←show (y.U (σ s),y.X (σ s)).1=y.U (σ s) from rfl,
      ←show (y.U (σ s),y.X (σ s)).2=y.X (σ s) from rfl,hb]
    exact imageMark_inverse (hInvLift s hs) (e.U s) (e.X s)
  have hzCut : z=e.absolute T := by
    have hzAbs : z.absolute T=z := by simpa only [hzT] using hzabs
    rw [←hzAbs]
    change (⟨z.U∘min T,z.X∘min T,z.η∘min T⟩ : PlaneRay)=⟨e.U∘min T,e.X∘min T,e.η∘min T⟩
    congr 1
    · funext s;exact congrArg Prod.fst (hmarkPrefix _ (min_le_left _ _))
    · funext s;exact congrArg Prod.snd (hmarkPrefix _ (min_le_left _ _))
    · funext s;exact hηprefix _ (min_le_left _ _)
  have hLift := physical_chart_lift_history hc hO hOU hWF hAC heg'
    (fun u hu=>((hyg.2.2.2 u hu).2.1).1)
  have hOrder (s : ℝ) (hs : s≤T) : ∃ E : ℝ≃oℝ,∀ x,E x=ell s x :=
    orderIso_of_circle_lift (hLift s hs).1 (hLift s hs).2.2.2 (hLift s hs).2.2.1
  have hCutOrder (s : ℝ) (hs : s≤T) :
      ∃ E : ℝ≃oℝ,y.cut (σ s)=E (e.cut s) ∧
        ∀ x,E x=physicalCutLift e y σ W c A s x := by
    obtain ⟨E,hE⟩ := hOrder s hs
    obtain ⟨F,-,-,hF,hRead⟩ := circle_cut_order (U:=e.U s) (X:=e.X s) E hE (hLift s hs).2.2.1
    refine ⟨F,?_,hRead⟩
    unfold PlaneRay.cut
    rw [hF]
    exact congrArg (fun p : ℝ×ℝ=>fullTurn-p.2) (hyMarks s hs)
  choose E hCut hCutRead using hCutOrder
  let φ (u : ℝ) : ℝ≃oℝ := if h : σ.symm u≤T then E (σ.symm u) h else OrderIso.refl ℝ
  have hφ (s : ℝ) (hs : s≤T) : φ (σ s)=E s hs := by simp [φ,hs]
  have hCut' (u : ℝ) (hu : u≤σ T) : y.cut u=φ u (e.cut (σ.symm u)) := by
    have hs : σ.symm u≤T := by rw [←σ.symm_apply_apply T];exact σ.symm.monotone hu
    simpa [φ,hs] using hCut (σ.symm u) hs
  have hForward := actual_old_history_forward heg' hyg hc W hO hOc hOconn hOU hWF
    (fun s hs=>(insert_subset_insert (image_mono (Iic_subset_Iic.2 hs))).trans hTO)
    (fun s hs=>(hytrace s hs).symm) hAC hyMarks

  have hzTraceRev (u : ℝ) (hu : u≤T') : W.symm '' y.trace u=z.trace (τ u) := by
    let s := σ.symm u
    have hs : s≤T := (σ.symm.monotone (hu.trans_eq hT')).trans_eq (σ.symm_apply_apply T)
    have hsu : σ s=u := σ.apply_symm_apply u
    rw [←hsu,hytrace s hs,hztrace s hs,image_image]
    simp
  have hBackward := actual_old_history_forward (hT'.symm ▸ hyg) hzg hc' W.symm
    (W.isOpenMap O hO) hOWc hOWconn hOV hWrev
    (fun u hu=>(insert_subset_insert (image_mono (Iic_subset_Iic.2 hu))).trans hyTO)
    hzTraceRev hA'C' hzMarks
  have hOldEq (s t : ℝ) (hst : s< t) (ht : t≤σ T) (x z₀ : ℝ) :
      y.oldPoint s t (φ s x) (φ t z₀)↔e.oldPoint (σ.symm s) (σ.symm t) x z₀ := by
    have hs₀ : σ.symm s≤T := by rw [←σ.symm_apply_apply T];exact σ.symm.monotone (hst.le.trans ht)
    have ht₀ : σ.symm t≤T := by rw [←σ.symm_apply_apply T];exact σ.symm.monotone ht
    have hCutF (u : ℝ) (hu : σ.symm u≤T) (v : ℝ) :
        φ u v=physicalCutLift e y σ W c A (σ.symm u) v := by simp [φ,hu,hCutRead _ hu]
    constructor
    · intro h
      have hh := hBackward s t hst (by rw [hT'];exact ht) _ _ h
      have hInv (u : ℝ) (hu : σ.symm u≤T) (x : ℝ) :
          physicalCutLift y z τ W.symm (reverseInteriorChart c) A' u (φ u x)=x := by
        obtain ⟨s₀,rfl⟩ : ∃ s₀,u=σ s₀ := ⟨σ.symm u,(σ.apply_symm_apply u).symm⟩
        rw [σ.symm_apply_apply] at hu
        rw [hCutF (σ s₀) (by rw [σ.symm_apply_apply];exact hu),σ.symm_apply_apply]
        have hU : y.U (σ s₀)= -ell s₀ (-e.U s₀) := by
          have hh := congrArg Prod.fst (hyMarks s₀ hu)
          simpa [imageMark,ell] using hh
        show ell' (σ s₀) ((ell s₀ (x-e.U s₀)-ell s₀ (-e.U s₀))-y.U (σ s₀))-ell' (σ s₀) (-y.U (σ s₀))=x
        exact inverse_cut_lifts (hInvLift s₀ hu) hU x
      rw [hInv s hs₀ x,hInv t ht₀ z₀] at hh
      have hτs : τ s=σ.symm s := by
        have h := hinvClock _ hs₀
        rwa [σ.apply_symm_apply] at h
      have hτt : τ t=σ.symm t := by
        have h := hinvClock _ ht₀
        rwa [σ.apply_symm_apply] at h
      rw [hτs,hτt] at hh
      change z.oldPoint (σ.symm s) (σ.symm t) x z₀ at hh
      rw [hzCut] at hh
      obtain ⟨g,hgx,hgz,hg⟩ := hh
      refine ⟨g,?_,?_,?_⟩
      · simpa [PlaneRay.absolute,min_eq_right hs₀] using hgx
      · simpa [PlaneRay.absolute,min_eq_right ht₀] using hgz
      · intro u hu
        simpa [PlaneRay.absolute,min_eq_right (hu.2.trans ht₀)] using hg u hu
    · intro h
      have hh := hForward (σ.symm s) (σ.symm t) (σ.symm.strictMono hst) ht₀ x z₀ h
      rw [σ.apply_symm_apply,σ.apply_symm_apply,←hCutF s hs₀,←hCutF t ht₀] at hh
      exact hh
  have hcoh : e.coherentTo T→ y.coherentTo T' := by
    rw [hT']
    intro h
    exact coherent_chart_transport σ.symm (by simpa using h) φ hCut' hOldEq
  have hpass : e.passiveTo T→ y.passiveTo T' := by
    rw [hT']
    intro h
    exact passive_chart_transport σ.symm (by simpa using h) φ hCut' hOldEq
  refine ⟨hyc,hyGood,hraw,?_,?_,?_,hzCut,hcoh,hpass,σ,?_,hyη,?_,A,C,hAC,hyMarks,htip⟩
  · simpa only [hT'] using hyg
  · simpa only [hT'] using hyabs
  · rw [←hτ T' le_rfl,hzT]
  · intro s hs
    exact ⟨hσ s hs,(hτ _ (by rw [hT'];exact σ.monotone hs)).symm.trans (hinvClock s hs)⟩

  · intro s hs k hk m hm M hGround
    exact actual_grounded_transport heg' hyg hec hyc hc W hW0 hO hOc hOconn hOU hWF
      (fun u hu=>(insert_subset_insert (image_mono (Iic_subset_Iic.2 hu))).trans hTO)
      (fun u hu=>(hytrace u hu).symm) hAC hyMarks hk hm s hs M hGround

end IGBlueprint.Lib.N24_3
