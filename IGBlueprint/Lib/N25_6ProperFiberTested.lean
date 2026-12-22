import IGBlueprint.Lib.N25_6ProperFiberPair
import IGBlueprint.Lib.N25_6RetainedRead
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N25_6FieldTransport
import IGBlueprint.Lib.N25_6RawWindowRead
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N30_1PastGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

/-- The chart at the actual marked cut is determined by the full
absolute prefix. This also fixes the compact containment test. -/
theorem inv_absolute_at (e : PlaneRay) (s : ℝ) : (e.absolute s).inv s=e.inv s := by
  unfold PlaneRay.inv
  rw [trace_absolute,min_self]

/-- Transfer the tested compact joint from the genuine full absolute
radial restart to the proper conditional sample, using their exact
retained conditional equivalence. All hypotheses describe one fiber,
so the argument applies to every admissible chart and nest there. -/
theorem tested_proper_fiber {U V A : Window} (hAU : A≤U) (hVA : V≤A)
    (p : Seed) (y : MarkedHistory) (o : Opening) (N : Nest) (hu : o.usable N)
    (hMap : MapsTo (localCoord (y.2.inv y.1)∘o.f)
      (closure (points N.outer.inside)) (points V))
    {P : Measure (PlaneCode×Fld U)} {Q : Measure (PlaneCode×PlaneField)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hEq : Equivalent (P.map (properRetainedCode A)) (Q.map (absoluteRetainedCode V A)))
    (hP : ∀ᵐ x∂P,(decodePlane x.1).geometricTo y.1 ∧ (decodePlane x.1).absolute y.1=y.2)
    (hQ : ∀ᵐ x∂Q, let e:=decodePlane x.1
      e.generated ∧ e.absolute y.1=y.2 ∧ y.1≤e.exitTime V ∧ e.η (e.exitTime V)∉points V ∧
      Continuous (e.inward y.1).tip ∧ (∀ t,(e.inward y.1).tip t∈closure D) ∧
      (e.inward y.1).tip 0=o.f 0 ∧ Tendsto (e.inward y.1).tip atTop (𝓝 0))
    {μ : Measure RawDiskPair}
    (hRead : AEMeasurable (fun x=>absoluteDiskRead p y.1 (planeFieldDecode x)) Q)
    (hReadLaw : Q.map (fun x=>absoluteDiskRead p y.1 (planeFieldDecode x))=μ)
    (hMeas : AEMeasurable (rawWindowRead o N p.q p.b) μ)
    (hTest : o.tested N p.q (μ.map (rawWindowRead o N p.q p.b))) :
    o.tested N p.q ((P.map planeFieldDecode).map (o.fromExit N p y.1)) := by
  let r := properRetainedCode (U:=U) A
  let s := absoluteRetainedCode V A
  let T (x : PlaneCode×Fld A) := o.fromExit N p y.1 (planeFieldDecode x)
  let F (x : PlaneCode×Fld U) := o.fromExit N p y.1 (planeFieldDecode x)
  let G (x : PlaneCode×PlaneField) := rawWindowRead o N p.q p.b
    (absoluteDiskRead p y.1 (planeFieldDecode x))
  let R (x : PlaneCode×PlaneField) := absoluteDiskRead p y.1 (planeFieldDecode x)
  let M := rawWindowRead o N p.q p.b
  have hMR : AEMeasurable M (Q.map R) := hReadLaw.symm ▸ hMeas
  have hGm : AEMeasurable G Q := hMR.comp_aemeasurable hRead
  have hF : F=ᵐ[P]T∘r := by
    filter_upwards [hP] with x hx
    have hm : MapsTo (localCoord ((decodePlane x.1).inv y.1)∘o.f)
        (closure (points N.outer.inside)) (points V) := by
      have he : (decodePlane x.1).inv y.1=y.2.inv y.1 := by rw [←hx.2,inv_absolute_at]
      rwa [he]
    have h := fromExit_restrict hAU hVA p o N hu y.1 (planeFieldDecode x) hx.1 hm
    change o.fromExit N p y.1 (planeFieldDecode x)=
      o.fromExit N p y.1 (decodePlane x.1,InteractingSLE.GFF.restrictDist A x.2)
    rw [h,N25_2.restrictField_eq hAU]
    rfl
  have hGT : G=ᵐ[Q]T∘s := by
    filter_upwards [hQ] with x hx
    have hx' : (decodePlane x.1).generated ∧ (decodePlane x.1).absolute y.1=y.2 ∧
        y.1≤(decodePlane x.1).exitTime V ∧
        (decodePlane x.1).η ((decodePlane x.1).exitTime V)∉points V ∧
        Continuous ((decodePlane x.1).inward y.1).tip ∧
        (∀ t,((decodePlane x.1).inward y.1).tip t∈closure D) ∧
        ((decodePlane x.1).inward y.1).tip 0=o.f 0 ∧
        Tendsto ((decodePlane x.1).inward y.1).tip atTop (𝓝 0) := hx
    obtain ⟨hgen,habs,hst,hExit,hrc,hrD,hr0,hrEnd⟩ := hx'
    have hc : (decodePlane x.1).exitRay V∈planeCont := by
      have h : decodePlane x.1∈planeCont := decodePlane_cont x.1
      have hmin : Continuous (fun t : ℝ=>min ((decodePlane x.1).exitTime V) t) :=
        continuous_const.min continuous_id
      exact ⟨⟨h.1.1.comp hmin,h.1.2.comp hmin⟩,h.2.comp hmin⟩
    have hgeo : ((decodePlane x.1).exitRay V).geometricTo y.1 :=
      N30_1PastGeometry.geometricTo_mono
        (N30_1PastGeometry.geometricTo_absolute (hgen _) le_rfl) hst
    have hinv : ((decodePlane x.1).exitRay V).inv y.1=(decodePlane x.1).inv y.1 := by
      unfold PlaneRay.inv PlaneRay.exitRay
      rw [N22_1.trace_absolute,min_eq_right hst]
    have hm0 : MapsTo (localCoord ((decodePlane x.1).inv y.1)∘o.f)
        (closure (points N.outer.inside)) (points V) := by
      have he : (decodePlane x.1).inv y.1=y.2.inv y.1 := by rw [←habs,inv_absolute_at]
      rwa [he]
    have hm1 : MapsTo (localCoord (((decodePlane x.1).exitRay V).inv y.1)∘o.f)
        (closure (points N.outer.inside)) (points V) := by rwa [hinv]
    have hclip := fromExit_clip_eq_raw (p:=p) (o:=o) (N:=N) hu hgen hst hExit hm0
      hrc hrD hr0 hrEnd x.2
    have hres := fromExit_restrict (U:=⊤) (le_top : A≤⊤) hVA p o N hu y.1
      ((decodePlane x.1).exitRay V,x.2) hgeo hm1
    change rawWindowRead o N p.q p.b (absoluteDiskRead p y.1 (decodePlane x.1,x.2))=
      o.fromExit N p y.1
        (decodePlane (encodePlane ((decodePlane x.1).exitRay V)),InteractingSLE.GFF.restrictDist A x.2)
    rw [decodePlane_encode hc,←hclip]
    exact hres.trans (congrArg (fun T => o.fromExit N p y.1 ((decodePlane x.1).exitRay V, T))
      (N25_2.restrictField_eq (le_top : A≤⊤) x.2))
  have hT : AEMeasurable T (Q.map s) := by
    refine AeFactor.aemeasurable_of_factor (measurable_absoluteRetainedCode V A)
      hGm.measurable_mk ?_
    filter_upwards [hGT,hGm.ae_eq_mk] with x hx hx'
    exact hx'.symm.trans hx
  have hFmeas : AEMeasurable F P :=
    ((hT.mono_ac hEq.1).comp_measurable (measurable_properRetainedCode A)).congr hF.symm
  have hQG : Q.map G=μ.map M := by
    change Q.map (M∘R)=μ.map M
    rw [←AEMeasurable.map_map_of_aemeasurable hMR hRead,hReadLaw]
  have hFtest : o.tested N p.q (P.map F) :=
    tested_of_retained_read (measurable_properRetainedCode A)
      (measurable_absoluteRetainedCode V A) hEq o N p.q hT hF hGT (by rw [hQG];exact hTest)
  have hCodeRead : AEMeasurable F (P.map (planeFieldCode∘planeFieldDecode)) := by
    apply AeFactor.aemeasurable_of_factor (measurable_planeFieldCode.comp measurable_planeFieldDecode)
      hFmeas.measurable_mk
    filter_upwards [hFmeas.ae_eq_mk] with x hx
    change hFmeas.mk F x=F (planeFieldCode (planeFieldDecode x))
    rw [←hx]
    change o.fromExit N p y.1 (planeFieldDecode x)=
      o.fromExit N p y.1 (planeFieldDecode (planeFieldCode (planeFieldDecode x)))
    rw [planeFieldDecode_code (decodePlane_cont x.1)]
  rw [←Measure.map_map measurable_planeFieldCode measurable_planeFieldDecode] at hCodeRead
  have hDecode : AEMeasurable (o.fromExit N p y.1) (P.map planeFieldDecode) := by
    apply (hCodeRead.comp_measurable measurable_planeFieldCode).congr
    have hc : ∀ᵐ x∂P.map planeFieldDecode,x.1∈planeCont :=
      (ae_map_iff measurable_planeFieldDecode.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2
        (ae_of_all _ fun x=>decodePlane_cont x.1)
    filter_upwards [hc] with x hx
    change o.fromExit N p y.1 (planeFieldDecode (planeFieldCode x))=o.fromExit N p y.1 x
    rw [planeFieldDecode_code hx]
  rw [AEMeasurable.map_map_of_aemeasurable hDecode measurable_planeFieldDecode.aemeasurable]
  exact hFtest

end IGBlueprint.Lib.N25_6
