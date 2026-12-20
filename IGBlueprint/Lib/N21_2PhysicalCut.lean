import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N21_2PullField

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint
open InteractingSLE.Sec2.Assembly (PCode)

set_option maxHeartbeats 500000 in
theorem exists_measurable_code_representative {p : Seed} (hp : p.good) :
    ∃ (E : Set PlaneCode), ∃ (_ : StandardBorelSpace E) (_ : Nonempty E)
      (f : PlaneRay → E), Measurable f ∧
      (∀ c : E,(decodePlane c.1).generated) ∧
      (∀ᵐ a∂p.rayLaw,decodePlane (f a).1=a) := by
  obtain ⟨E,hE,hGood,hfull⟩ := exists_good_plane_codes p hp
  have hPL := N21_3.rayLaw_planeLaw p hp
  letI := hPL.1
  have hne : E.Nonempty := by
    obtain ⟨e,he⟩ := hfull.exists
    exact ⟨encodePlane e,he⟩
  letI : Nonempty E := hne.to_subtype
  letI : StandardBorelSpace E := hE.standardBorel
  let d : E := Classical.choice inferInstance
  let c (e : PlaneRay) : E := if h : encodePlane e∈E then ⟨encodePlane e,h⟩ else d
  have hcm : Measurable c := by
    have hval : Measurable (fun e : PlaneRay=>(c e:PlaneCode)) := by
      have he : (fun e : PlaneRay=>(c e:PlaneCode))=fun e=>if encodePlane e∈E then encodePlane e else (d:PlaneCode) := by
        funext e
        by_cases h : encodePlane e∈E <;> simp [c,h]
      rw [he]
      exact Measurable.ite (measurable_encodePlane hE) measurable_encodePlane measurable_const
    exact Measurable.subtype_mk hval
  let e (c : E) := decodePlane c.1
  have hem : Measurable e := measurable_decodePlane.comp measurable_subtype_coe
  have heg (c : E) : (e c).generated := (hGood c.1 c.2).1
  have heq : ∀ᵐ a∂p.rayLaw,e (c a)=a := by
    filter_upwards [hfull,hPL.2.1] with a ha hgen
    have hdec := decodePlane_encode (e:=a) ⟨N20_0.continuous_of_generated hgen.1,hgen.2.1⟩
    simpa only [e,c,dif_pos ha] using hdec
  exact ⟨E,inferInstance,inferInstance,c,hcm,heg,heq⟩

set_option maxHeartbeats 500000 in
theorem aemeasurable_exterior_pull_of_family {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {p : Seed} {Q : Measure (PlaneRay × DiskField)}
    (hQ : Q.map Prod.fst=p.rayLaw) {c : PlaneRay → Ω} (hc : Measurable c)
    {e : Ω → PlaneRay} (he : Measurable e) (heg : ∀ x,(e x).generated)
    (heq : ∀ᵐ a∂p.rayLaw,e (c a)=a) (s : ℝ) (V : Window)
    (hV : ∀ a : PlaneRay,a.generated→points V⊆a.exterior s) :
    AEMeasurable (fun x : PlaneRay × DiskField=>pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2) Q := by
  have heq' : ∀ᵐ x∂Q,e (c x.1)=x.1 := by
    have hh : ∀ᵐ a ∂Q.map (Prod.fst : PlaneRay × DiskField→PlaneRay),e (c a)=a := by rw [hQ];exact heq
    exact ae_of_ae_map (f:=Prod.fst) (p:=fun a : PlaneRay=>e (c a)=a) measurable_fst.aemeasurable hh
  let F (x : Ω × DiskField) : Fld V := pullAdd V ((e x.1).jCoord s) ((e x.1).chartTerm p s) x.2
  let G (x : PlaneRay × DiskField) : Ω × DiskField := (c x.1,x.2)
  let H (x : PlaneRay × DiskField) : Fld V := pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2
  have hm : Measurable F := measurable_exterior_pull (e:=e) he heg p s V (fun x=>hV (e x) (heg x))
  have hG : Measurable G := (hc.comp measurable_fst).prodMk measurable_snd
  have hM : Measurable (F ∘ G) := hm.comp hG
  have hEq : F ∘ G =ᵐ[Q] H := by
    filter_upwards [heq'] with x hx
    change pullAdd V ((e (c x.1)).jCoord s) ((e (c x.1)).chartTerm p s) x.2=
      pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2
    exact congrArg (fun a : PlaneRay=>pullAdd V (a.jCoord s) (a.chartTerm p s) x.2) hx
  change AEMeasurable H Q
  exact hM.aemeasurable.congr hEq

set_option maxHeartbeats 500000 in
theorem aemeasurable_exterior_pull {p : Seed} (hp : p.good) {Q : Measure (PlaneRay × DiskField)}
    (hQ : Q.map Prod.fst=p.rayLaw) (s : ℝ) (V : Window)
    (hV : ∀ e : PlaneRay,e.generated→points V⊆e.exterior s) :
    AEMeasurable (fun x : PlaneRay × DiskField=>pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2) Q := by
  obtain ⟨E,hSB,hNE,c,hcm,heg,heq⟩ := exists_measurable_code_representative (p:=p) hp
  letI : StandardBorelSpace E := hSB
  letI : Nonempty E := hNE
  let e (c : E) := decodePlane c.1
  have hem : Measurable e := measurable_decodePlane.comp measurable_subtype_coe
  exact aemeasurable_exterior_pull_of_family (Ω:=E) (p:=p) (Q:=Q) hQ hcm hem heg heq s V hV

end IGBlueprint.Lib.N21_2
