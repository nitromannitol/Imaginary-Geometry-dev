import IGBlueprint.Lib.N24_3ActualCausalRead
import IGBlueprint.Lib.N24_3PrescriptionTransport
import IGBlueprint.Lib.N24_3ProperRightGerm
import IGBlueprint.Lib.N24_3BufferedInterface
import IGBlueprint.Lib.N22_1AeMapSourceSigma

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N23_1 N20_0 N22_1 N21_2
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The raw mapped proper exit law, keeping the physical chart
history, the image-tip identity and the exact full real marks of
the same maps `R` and clock `σ`. -/
theorem actual_map_proper_exit_prescription_marked {c : InteriorChart} (hc : c.good)
    {k : ℝ} (hk : flowing k) {m : ℂ→ℝ} (hm : properData c.U m)
    {V : Window} (hV : exitWindow V c.U)
    (hUnique : ∃! J : Measure (ExitPair c.U),ExitPrescription (Seed.flow k 0 0) m V J)
    {J : Measure (ExitPair c.U)} (hJ : ExitPrescription (Seed.flow k 0 0) m V J) :
    ∃ W : ℂ≃ₜℂ,∃ O : Set ℂ,IsOpen O ∧ closure (points V)⊆O ∧ EqOn W c.f O ∧
      ∃ R S : PlaneRay→ PlaneRay,Measurable R ∧ Measurable S ∧
      ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image V)
        (J.map (fun x=>(R x.1,c.write k x.2))) ∧
      (∀ᵐ x∂J,∃ σ : ℝ≃oℝ,
        (R x.1).exitTime (c.image V)=σ (x.1.exitTime V) ∧
        (∀ u,(R x.1).η u=W (x.1.η (min (x.1.exitTime V) (σ.symm u)))) ∧
        ∃ A C : ℝ→ℂ→ℂ,
          PhysicalChartHistory x.1 (R x.1) (x.1.exitTime V) σ W c O A C ∧
          (∀ s≤x.1.exitTime V,((R x.1).U (σ s),(R x.1).X (σ s))=imageMark (fun t=>t+closedArgument
            (relativeArgument x.1 (R x.1) s (σ s) W (totalChartArgument c) (A s)) (cis t))
              (x.1.U s) (x.1.X s)) ∧
          ∀ s≤x.1.exitTime V,A s (cis ((x.1.inward s).W 0))=cis (-(R x.1).U (σ s))) ∧
      (∀ᵐ x∂J,S (R x.1)=x.1) := by
  let p := Seed.flow k 0 0
  let P := J.map Prod.fst
  obtain ⟨W,O,hO,hVO,hOc,hOUc,hWFc,hOconn,-⟩ :=
    buffered_chart_interface hc hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2
  have hOU := subset_closure.trans hOUc
  have hWF := hWFc.mono subset_closure
  have hW0 : W 0=0 := (hWF (hVO (subset_closure hV.1))).trans hc.2.2.1
  obtain ⟨θ,θ',hθ,hθ',hθeq,hθeq',B,B',hB,hB',hImages⟩ :=
    exists_inverse_marked_images hc hm.2.2.1 W hW0 hO hOc hOU hOconn hWF
  let R (e : PlaneRay) := markedTransport W θ B (e,(planeContinuous e).exitTime V)
  have hR : Measurable R := (measurable_markedTransport W hθ hB).comp
    (measurable_id.prodMk (measurable_exitTime_version V))
  let Q := J.map (fun x=>(R x.1,c.write k x.2))
  have hQm : Measurable (fun x : ExitPair c.U=>(R x.1,c.write k x.2)) :=
    (hR.comp measurable_fst).prodMk ((measurable_chart_write hc k).comp measurable_snd)
  have hWindow : points (c.image V)=W '' points V := by
    rw [(image_points hc (subset_closure.trans hV.2.2.2)).1]
    exact image_congr (fun z hz=>(hWF (hVO (subset_closure hz))).symm)
  letI : IsProbabilityMeasure J := hJ.1.1
  let E (x : ExitPair c.U) : PlaneCode×Fld c.U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld c.U) : ExitPair c.U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hDE : D∘E=ᵐ[J] id := (exit_continuous hJ).mono fun x hx=>Prod.ext (decodePlane_encode hx) rfl
  let Jc := J.map E
  letI : IsProbabilityMeasure Jc := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hJc : Jc.map D=J := by
    change (J.map E).map D=J
    rw [Measure.map_map hD hE,Measure.map_congr hDE]
    exact Measure.map_id
  letI : StandardBorelSpace (PlaneCode×Fld c.U) := StandardBorelSpace.prod
  have hGood : ∀ᵐ e∂P,e∈planeCont ∧ e.stoppedAt V ∧ e.admissibleTo (e.exitTime V) ∧
      (p.ρ=0→ e.passiveTo (e.exitTime V)) := by
    have hA : ∀ᵐ x∂Jc,(D x).1∈planeCont ∧ (D x).1.stoppedAt V ∧
        (D x).1.admissibleTo ((D x).1.exitTime V) ∧ (p.ρ=0→(D x).1.passiveTo ((D x).1.exitTime V)) :=
      ae_of_ae_map (p:=fun y : ExitPair c.U=>y.1∈planeCont ∧ y.1.stoppedAt V ∧
          y.1.admissibleTo (y.1.exitTime V) ∧ (p.ρ=0→y.1.passiveTo (y.1.exitTime V))) hD.aemeasurable (by
        rw [hJc]
        filter_upwards [exit_continuous hJ,hJ.2.1] with x hx hy
        exact ⟨hx,hy⟩)
    have hmap := ae_map_continuous_ray_sigmaFinite (P:=Jc) (R:=fun x=>(D x).1)
      (A:=fun e=>e∈planeCont ∧ e.stoppedAt V ∧ e.admissibleTo (e.exitTime V) ∧
        (p.ρ=0→ e.passiveTo (e.exitTime V)))
      ((measurable_fst.comp hD).aemeasurable) (hA.mono fun _ h=>h.1) hA
    rw [show (fun x=>(D x).1)=Prod.fst∘D from rfl,←Measure.map_map measurable_fst hD,hJc] at hmap
    exact hmap
  have hInput (e : PlaneRay) (he : e∈planeCont) (hstop : e.stoppedAt V)
      (hgeom : e.admissibleTo (e.exitTime V)) :
      GoodCond e ∧ e.trace (e.exitTime V)⊆O :=
    ⟨goodCond_of_planeCont_geometric he hgeom.1,(stopped_trace_subset_closure hV.1 hstop hgeom le_rfl).trans hVO⟩
  have hImage_data (e : PlaneRay) (he : e∈planeCont) (hstop : e.stoppedAt V)
      (hgeom : e.admissibleTo (e.exitTime V)) :=
    hImages e (e.exitTime V) he (hInput e he hstop hgeom).1 hgeom.1 (hInput e he hstop hgeom).2
  have hGeom : ∀ᵐ x∂J,let y := R x.1;let t := y.exitTime (c.image V);
      y.stoppedAt (c.image V) ∧ y.admissibleTo t ∧ (p.ρ=0→ y.passiveTo t) := by
    filter_upwards [exit_continuous hJ,hJ.2.1] with x hx hy
    obtain ⟨hyc,hyGood,hraw,hyg,hyAbs,hBack,hInv,hCoh,hPass,σ,hσ,hη,hGround,-⟩ :=
      hImage_data x.1 hx hy.1 hy.2.1
    have hT := (hσ _ le_rfl).1
    have hStop := stopped_chart_of_order_clock hWindow hy.1 σ.symm
      (by rw [←hT,σ.symm_apply_apply]) hη hyAbs
    simpa [R,planeContinuous,hx,hStop.2] using
      (show (markedTransport W θ B (x.1,x.1.exitTime V)).stoppedAt (c.image V) ∧
        (markedTransport W θ B (x.1,x.1.exitTime V)).admissibleTo (θ (x.1,x.1.exitTime V)) ∧
        (p.ρ=0→(markedTransport W θ B (x.1,x.1.exitTime V)).passiveTo (θ (x.1,x.1.exitTime V))) from
        ⟨hStop.1,⟨hyg,hCoh hy.2.1.2⟩,fun hp=>hPass (hy.2.2 hp)⟩)
  have hTc : ∀ᵐ x∂J,R x.1∈planeCont := by
    filter_upwards [exit_continuous hJ,hJ.2.1] with x hx hy
    simpa [R,planeContinuous,hx] using (hImage_data x.1 hx hy.1 hy.2.1).1
  have hRaw (e : PlaneRay) (T : ℝ) (he : e∈planeCont) (hg : GoodCond e)
      (hgeo : e.geometricTo T) (hTO : e.trace T⊆O) :
      rawMarkedTransport W θ B (e,T)∈planeCont := (hImages e T he hg hgeo hTO).2.2.1
  have hPrefix : ∀ r q,∃ D : PlaneRay→ PlaneRay,Measurable D ∧
      ∀ᵐ e∂P,q≤ extendedImageClock θ V (e,r)→(R e).absolute q=D (e.absolute r) := by
    intro r q
    obtain ⟨D,hD,hDe⟩ := actual_marked_prefix_reader hW0 hθ hθeq hB hRaw V r q
    refine ⟨D,hD,?_⟩
    filter_upwards [hGood] with e he
    simpa [R,planeContinuous,he.1] using hDe e he.1
      (hInput e he.1 he.2.1 he.2.2.1).1 he.2.1 he.2.2.1.1 (hInput e he.1 he.2.1 he.2.2.1).2
  have hClock : ∀ r,∃ C : PlaneRay→ℝ,Measurable C ∧
      ∀ᵐ e∂P,extendedImageClock θ V (e,r)=C (e.absolute r) := by
    intro r
    obtain ⟨C,hC,hCe⟩ := image_clock_prefix_reader (V:=V) hW0 hθ hθeq r
    refine ⟨C,hC,?_⟩
    filter_upwards [hGood] with e he
    exact (hCe e he.1 (hInput e he.1 he.2.1 he.2.2.1).1 he.2.1 he.2.2.1.1).symm
  have hExt (e : PlaneRay) (he : e∈planeCont) (hstop : e.stoppedAt V)
      (hgeom : e.admissibleTo (e.exitTime V)) :
      StrictMono (fun r=>extendedImageClock θ V (e,r)) ∧
      Function.Surjective (fun r=>extendedImageClock θ V (e,r)) := by
    have hh := actual_cut_clock_properties hW0 hθeq he (hInput e he hstop hgeom).1 hgeom.1
    simpa [extendedImageClock,cutImageClock,planeContinuous,he] using hh.2
  have hStops : ∀ τ,exitStop (c.image V) Q τ →
      ∃ α : PlaneRay→ℝ,exitStop V J α ∧
        ∃ f g : ℝ×PlaneRay→ℝ×PlaneRay,Measurable f ∧ Measurable g ∧
          (∀ᵐ x∂J,(τ (R x.1),(R x.1).absolute (τ (R x.1)))=f (α x.1,x.1.absolute (α x.1))) ∧
          (∀ᵐ x∂J,(α x.1,x.1.absolute (α x.1))=g (τ (R x.1),(R x.1).absolute (τ (R x.1)))) ∧
          (∀ᵐ x∂J,IsOpen (points c.U\x.1.trace (α x.1)) ∧
            IsOpen (points c.V\(R x.1).trace (τ (R x.1))) ∧
            c.g '' (points c.V\(R x.1).trace (τ (R x.1)))=points c.U\x.1.trace (α x.1)) ∧
          (∀ᵐ x∂J,∀ M : Fld c.U,x.1.grounded p m (α x.1) M→
            (R x.1).grounded p (c.imageMean k m) (τ (R x.1)) (c.write k M)) := by
    intro τ hτ
    have hMap : Q.map Prod.fst=P.map R := by
      rw [Measure.map_map measurable_fst hQm,Measure.map_map hR measurable_fst];rfl
    have hτ' : RecordStop (P.map R) PlaneRay.absolute τ := hMap ▸ hτ.1
    let α (e : PlaneRay) := inverseClockRead (extendedImageClock θ V) (e,τ (R e))
    have hα (e : PlaneRay) (he : e∈planeCont) (hstop : e.stoppedAt V)
        (hgeom : e.admissibleTo (e.exitTime V)) :
        extendedImageClock θ V (e,α e)=τ (R e) := by
      obtain ⟨s,hs⟩ := (hExt e he hstop hgeom).2 (τ (R e))
      dsimp [α]
      rw [←hs,inverseClockRead_eq (hExt e he hstop hgeom).1]
    have hCmp (r : ℝ) : ∀ᵐ e∂P,α e< r↔τ (R e)< extendedImageClock θ V (e,r) := by
      filter_upwards [hGood] with e he
      rw [←hα e he.1 he.2.1 he.2.2.1]
      exact (hExt e he.1 he.2.1 he.2.2.1).1.lt_iff_lt.symm
    have hRead (r : ℝ) : ∃ C : PlaneRay→ℝ,Measurable C ∧
        (∀ᵐ e∂P,extendedImageClock θ V (e,r)=C (e.absolute r)) ∧
        ∀ q : ℚ,∃ D : PlaneRay→ PlaneRay,Measurable D ∧
          ∀ᵐ e∂P,(q:ℝ)≤ extendedImageClock θ V (e,r)→(R e).absolute q=D (e.absolute r) := by
      obtain ⟨C,hC,hCe⟩ := hClock r
      exact ⟨C,hC,hCe,fun q : ℚ=>hPrefix r q⟩
    have hStrict := strict_inverse_clock_stop hR hτ'
      (fun r=>(measurable_extendedImageClock hθ V |>.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      hCmp hRead
    have hRC := proper_exit_right_germ p (PlaneTurn.flow_good hk) hm hV hUnique hJ
    have hRecord := recordStop_of_strict_right_germ (hGood.mono fun _ he=>he.1) hRC hStrict
    have hτBound : ∀ᵐ x∂J,τ (R x.1)≤(R x.1).exitTime (c.image V) := by
      exact ae_of_ae_map hQm.aemeasurable hτ.2
    have hαBound : ∀ᵐ x∂J,α x.1≤ x.1.exitTime V := by
      filter_upwards [exit_continuous hJ,hJ.2.1,hτBound] with x hx hy hb
      obtain ⟨-, -, -, -, hyAbs, -, -, -, -, σ,hσ,hη,-⟩ := hImage_data x.1 hx hy.1 hy.2.1
      have hT := (hσ _ le_rfl).1
      have hExit := (stopped_chart_of_order_clock hWindow hy.1 σ.symm
        (by rw [←hT,σ.symm_apply_apply]) hη hyAbs).2
      rw [show (R x.1).exitTime (c.image V)=θ (x.1,x.1.exitTime V) by simpa [R,planeContinuous,hx] using hExit] at hb
      apply (hExt x.1 hx hy.1 hy.2.1).1.le_iff_le.1
      rw [hα x.1 hx hy.1 hy.2.1]
      simpa [extendedImageClock,planeContinuous,hx] using hb
    let f (x : ℝ×PlaneRay) := (θ (x.2,x.1),markedTransport W θ B (x.2,x.1))
    let g (x : ℝ×PlaneRay) := (θ' (x.2,x.1),markedTransport W.symm θ' B' (x.2,x.1))
    have hf : Measurable f := (hθ.comp measurable_swap).prodMk
      ((measurable_markedTransport W hθ hB).comp measurable_swap)
    have hg : Measurable g := (hθ'.comp measurable_swap).prodMk
      ((measurable_markedTransport W.symm hθ' hB').comp measurable_swap)
    -- Actual prefix comparison and inverse read at the recovered source stop.
    have hData : ∀ᵐ x∂J,
        (τ (R x.1),(R x.1).absolute (τ (R x.1)))=f (α x.1,x.1.absolute (α x.1)) ∧
        (α x.1,x.1.absolute (α x.1))=g (τ (R x.1),(R x.1).absolute (τ (R x.1))) ∧
        IsOpen (points c.U\x.1.trace (α x.1)) ∧
        IsOpen (points c.V\(R x.1).trace (τ (R x.1))) ∧
        c.g '' (points c.V\(R x.1).trace (τ (R x.1)))=points c.U\x.1.trace (α x.1) ∧
        (∀ M : Fld c.U,x.1.grounded p m (α x.1) M→
          (R x.1).grounded p (c.imageMean k m) (τ (R x.1)) (c.write k M)) := by
      filter_upwards [exit_continuous hJ,hJ.2.1,hαBound] with x hx hy hb
      let s := α x.1
      let t := τ (R x.1)
      let T := x.1.exitTime V
      let e := x.1
      obtain ⟨hyc,hyGood,hraw,hyg,hyAbs,hBack,hInv,hCoh,hPass,σ,hσ,hη,hGround,-⟩ :=
        hImage_data e hx hy.1 hy.2.1
      have hsT : s≤T := hb
      have hθs : θ (e,s)=t := by
        have hh := hα e hx hy.1 hy.2.1
        have hex : e∈planeCont := hx
        have hsT' : α e≤e.exitTime V := hb
        change θ (e,α e)=τ (R e)
        simpa [extendedImageClock,planeContinuous,hex,min_eq_left hsT',max_eq_left (sub_nonpos.2 hsT')] using hh
      have hσs : σ s=t := (hσ s hsT).1.trans hθs
      have hpc := planeCont_absolute hx s
      have hpg := goodCond_absolute (hInput e hx hy.1 hy.2.1).1 s
      have hpgeo := N30_1PastGeometry.geometricTo_absolute hy.2.1.1 hsT
      have hpO : (e.absolute s).trace s⊆O := by
        rw [trace_absolute,min_self]
        exact (stopped_trace_subset_closure hV.1 hy.1 hy.2.1 hsT).trans hVO
      have hHull : hullNC (e.absolute s) s=hullNC e s := by
        rw [hullNC_absolute (hInput e hx hy.1 hy.2.1).1,min_self]
      have hEx := image_hull_exterior (goodRay_of_goodCond (hInput e hx hy.1 hy.2.1).1)
        (N30_1PastGeometry.geometricTo_mono hy.2.1.1 hsT) W hW0
      have hθs' : θ (e.absolute s,s)=t := by
        rw [hθeq (e.absolute s) s hpc hpg (hHull.symm ▸ hEx),hHull,
          ←hθeq e s hx (hInput e hx hy.1 hy.2.1).1 hEx,hθs]
      obtain ⟨hpc',hpg',hraw',hpgeo',hpAbs,hBack',hInv',-, -,σ',hσ',hη',-⟩ :=
        hImages (e.absolute s) s hpc hpg hpgeo hpO
      obtain ⟨-,hmono,hsurj⟩ := actual_cut_clock_properties hW0 hθeq hx
        (hInput e hx hy.1 hy.2.1).1 hy.2.1.1
      obtain ⟨-,hm',-⟩ := actual_cut_clock_properties hW0 hθeq hpc hpg hpgeo
      have hθeqs (u : ℝ) (hu : u≤ min s T) : θ (e,u)=θ (e.absolute s,u) := by
        have hExu := image_hull_exterior (goodRay_of_goodCond (hInput e hx hy.1 hy.2.1).1)
          (N30_1PastGeometry.geometricTo_mono hy.2.1.1 (hu.trans (min_le_right _ _))) W hW0
        have hHu : hullNC (e.absolute s) u=hullNC e u := by
          rw [hullNC_absolute (hInput e hx hy.1 hy.2.1).1,min_eq_right (hu.trans (min_le_left _ _))]
        rw [hθeq e u hx (hInput e hx hy.1 hy.2.1).1 hExu,hθeq (e.absolute s) u hpc hpg (hHu.symm ▸ hExu),hHu]
      have hq : t≤ cutImageClock θ ((e,T),s) := by
        simp [cutImageClock,min_eq_left hsT,max_eq_left (sub_nonpos.2 hsT),hθs]
      have hPref := markedTransport_prefix_eq hx (hInput e hx hy.1 hy.2.1).1 hmono
        (by rw [show min s (x.1.exitTime V)=s from min_eq_left hsT];exact hm') hsurj hθeqs hraw
        (by rw [show min s (x.1.exitTime V)=s from min_eq_left hsT];exact hraw') hq
      rw [min_eq_left hsT,←hθs',hpAbs,hθs'] at hPref
      have hRpref : (R e).absolute t=markedTransport W θ B (e.absolute s,s) := by
        have hex : e∈planeCont := hx
        change (markedTransport W θ B (e,(planeContinuous e).exitTime V)).absolute t=_
        rw [show planeContinuous e=e from if_pos hex]
        exact hPref
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · exact Prod.ext hθs'.symm hRpref
      · rw [show (τ (R e),(R e).absolute t)=(t,markedTransport W θ B (e.absolute s,s)) by rw [hRpref]]
        simp [g,←hθs',hBack',hInv',absolute_absolute]
        exact ⟨rfl,rfl⟩
      · exact c.U.isOpen.sdiff (compact_trace_of_continuous_prefix hy.2.1.1.1 hy.2.1.1.2.2.1 hsT).isClosed
      · change IsOpen (points c.V\(R e).trace t)
        rw [show R e=markedTransport W θ B (e,T) by
          change markedTransport W θ B (e,(planeContinuous e).exitTime V)=_
          rw [show planeContinuous e=e from if_pos (show e∈planeCont from hx)],←hσs]
        exact c.V.isOpen.sdiff
          (compact_trace_of_continuous_prefix hyg.1 hyg.2.2.1 ((σ.monotone hsT).trans_eq (hσ T le_rfl).1)).isClosed
      · have htr := trace_chart_of_order_clock W hW0 σ.symm (e:=e) (y:=R e) (t:=t)
          (fun u hu=>by
            rw [show R e=markedTransport W θ B (e,T) by
              change markedTransport W θ B (e,(planeContinuous e).exitTime V)=_
              rw [show planeContinuous e=e from if_pos (show e∈planeCont from hx)],hη,min_eq_right]
            change σ.symm u≤T
            rw [←σ.symm_apply_apply T]
            exact σ.symm.monotone (hu.trans (by rw [←hσs];exact σ.monotone hsT)))
        rw [←hσs,σ.symm_apply_apply] at htr
        have hKU : e.trace s⊆points c.U :=
          ((stopped_trace_subset_closure hV.1 hy.1 hy.2.1 hsT).trans hVO).trans hOU
        have hIm : c.f '' e.trace s=(R e).trace t := by
          rw [←hσs,htr]
          exact image_congr (fun z hz=>(hWF (hVO (stopped_trace_subset_closure hV.1 hy.1 hy.2.1 hsT hz))).symm)
        ext z₀
        constructor
        · rintro ⟨w,hw,rfl⟩
          exact ⟨(chart_bijections hc).2.2.mapsTo hw.1,fun h=>hw.2 (hIm ▸ ⟨_,h,hc.2.2.2.2.2.1.2 hw.1⟩)⟩
        · intro hz
          refine ⟨c.f z₀,⟨(chart_bijections hc).1.2.mapsTo hz.1,?_⟩,hc.2.2.2.2.2.1.1 hz.1⟩
          rw [←hIm]
          rintro ⟨w,hw,heq⟩
          exact hz.2 ((chart_bijections hc).1.2.injOn (hKU hw) hz.1 heq ▸ hw)
      · intro M hM
        change (R e).grounded p (c.imageMean k m) t (c.write k M)
        rw [show R e=markedTransport W θ B (e,T) by
          change markedTransport W θ B (e,(planeContinuous e).exitTime V)=_
          rw [show planeContinuous e=e from if_pos (show e∈planeCont from hx)],←hσs]
        exact hGround s hsT k hk m hm M hM
    exact ⟨α,⟨hRecord,hαBound⟩,f,g,hf,hg,hData.mono (fun _ h=>h.1),
      hData.mono (fun _ h=>h.2.1),hData.mono (fun _ h=>⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩),
      hData.mono (fun _ h=>h.2.2.2.2.2)⟩
  have hQ := map_proper_exit_prescription hc hm.2.2.2.2 hJ hR hTc hGeom hStops
  let S (y : PlaneRay) := markedTransport W.symm θ' B' (y,(planeContinuous y).exitTime (c.image V))
  have hS : Measurable S := (measurable_markedTransport W.symm hθ' hB').comp
    (measurable_id.prodMk (measurable_exitTime_version (c.image V)))
  have hInv : ∀ᵐ x∂J,S (R x.1)=x.1 := by
    filter_upwards [exit_continuous hJ,hJ.2.1] with x hx hy
    obtain ⟨hyc,hyGood,hraw,hyg,hyAbs,hBack,hInv,hCoh,hPass,σ,hσ,hη,hGround,-⟩ :=
      hImage_data x.1 hx hy.1 hy.2.1
    have hT := (hσ _ le_rfl).1
    have hStop := stopped_chart_of_order_clock hWindow hy.1 σ.symm
      (by rw [←hT,σ.symm_apply_apply]) hη hyAbs
    have hAbs : x.1.absolute (x.1.exitTime V)=x.1 := hy.1.2.2
    have h : S (R x.1)=x.1.absolute (x.1.exitTime V) := by
      simpa [S,R,planeContinuous,hx,hyc,hStop.2] using hInv
    exact h.trans hAbs
  refine ⟨W,O,hO,hVO,hWF,R,S,hR,hS,hQ,?_,hInv⟩
  filter_upwards [exit_continuous hJ,hJ.2.1] with x hx hy
  obtain ⟨-, -, -, -, hyAbs, -, -, -, -, σ,hσ,hη,-,A,C,hAC,hMarks,htip⟩ := hImage_data x.1 hx hy.1 hy.2.1
  have hT := (hσ _ le_rfl).1
  have hStop := stopped_chart_of_order_clock hWindow hy.1 σ.symm
    (by rw [←hT,σ.symm_apply_apply]) hη hyAbs
  have hRx : R x.1=markedTransport W θ B (x.1,x.1.exitTime V) := by simp [R,planeContinuous,hx]
  rw [hRx]
  exact ⟨σ,by simpa [←hT] using hStop.2,hη,A,C,hAC,hMarks,htip⟩


/-- The same transport without the marked data. -/
theorem actual_map_proper_exit_prescription {c : InteriorChart} (hc : c.good)
    {k : ℝ} (hk : flowing k) {m : ℂ→ℝ} (hm : properData c.U m)
    {V : Window} (hV : exitWindow V c.U)
    (hUnique : ∃! J : Measure (ExitPair c.U),ExitPrescription (Seed.flow k 0 0) m V J)
    {J : Measure (ExitPair c.U)} (hJ : ExitPrescription (Seed.flow k 0 0) m V J) :
    ∃ W : ℂ≃ₜℂ,∃ R S : PlaneRay→ PlaneRay,Measurable R ∧ Measurable S ∧
      ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image V)
        (J.map (fun x=>(R x.1,c.write k x.2))) ∧
      (∀ᵐ x∂J,∃ σ : ℝ≃oℝ,
        (R x.1).exitTime (c.image V)=σ (x.1.exitTime V) ∧
        ∀ u,(R x.1).η u=W (x.1.η (min (x.1.exitTime V) (σ.symm u)))) ∧
      (∀ᵐ x∂J,S (R x.1)=x.1) ∧ EqOn W c.f (closure (points V)) := by
  obtain ⟨W,O,-,hVO,hWF,R,S,hR,hS,hQ,hPath,hInv⟩ :=
    actual_map_proper_exit_prescription_marked hc hk hm hV hUnique hJ
  refine ⟨W,R,S,hR,hS,hQ,?_,hInv,hWF.mono hVO⟩
  filter_upwards [hPath] with x hx
  obtain ⟨σ,h1,h2,-⟩ := hx
  exact ⟨σ,h1,h2⟩

end IGBlueprint.Lib.N24_3
