import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N21_2SequenceUnique
import IGBlueprint.Lib.N21_2AeDescendPred

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Compatible continuous-ray laws with a common field admit a single
sequence realization. The ray restrictions need only be measurable under
the relevant marginals. -/
theorem exists_ray_field_sequence (μ : ℕ→Measure (PlaneRay×Y))
    [∀ n,IsProbabilityMeasure (μ n)] (r : ℕ→PlaneRay→PlaneRay)
    (hc : ∀ n,∀ᵐ x∂(μ n),x.1∈N20_0.planeCont)
    (hr : ∀ n,AEMeasurable (fun x : PlaneRay×Y=>(r n x.1,x.2)) (μ (n+1)))
    (hm : ∀ n,(μ (n+1)).map (fun x : PlaneRay×Y=>(r n x.1,x.2))=μ n) :
    ∃ J : Measure ((ℕ→PlaneRay)×Y),IsProbabilityMeasure J ∧
      (∀ n,J.map (fun x=>(x.1 n,x.2))=μ n) ∧
      (∀ᵐ x∂J,∀ n,r n (x.1 (n+1))=x.1 n) := by
  let E (x : PlaneRay×Y) : PlaneCode×Y := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Y) : PlaneRay×Y := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hDE (n : ℕ) : D ∘ E =ᵐ[μ n] id := by
    filter_upwards [hc n] with x hx
    exact Prod.ext (decodePlane_encode hx) rfl
  let ν (n : ℕ) := (μ n).map E
  let f (n : ℕ) := (hr n).mk _
  have hf (n : ℕ) : Measurable (f n) := (hr n).measurable_mk
  let R (n : ℕ) := E ∘ f n ∘ D
  have hR (n : ℕ) : Measurable (R n) := hE.comp ((hf n).comp hD)
  have hν (n : ℕ) : (ν (n+1)).map (R n)=ν n := by
    have he : R n ∘ E =ᵐ[μ (n+1)] E ∘ (fun x : PlaneRay×Y=>(r n x.1,x.2)) := by
      filter_upwards [hDE (n+1),(hr n).ae_eq_mk] with x hx hy
      change E (f n (D (E x)))=E (r n x.1,x.2)
      change D (E x)=x at hx
      change (r n x.1,x.2)=f n x at hy
      rw [hx,←hy]
    change ((μ (n+1)).map E).map (R n)=(μ n).map E
    rw [Measure.map_map (hR n) hE,Measure.map_congr he,←AEMeasurable.map_map_of_aemeasurable hE.aemeasurable (hr n),hm n]
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode×Y) := fun _=>inferInstance
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode×Y) := fun _=>StandardBorelSpace.prod
  letI : ∀ n : ℕ, Nonempty (PlaneCode×Y) := fun _=>inferInstance
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  obtain ⟨P,hP,hPn,hPc⟩ := @exists_compatible_sequence (fun _ : ℕ=>PlaneCode×Y) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod) (fun _=>inferInstance) ν (fun n=>inferInstance) R hR hν
  letI := hP
  have hcoord (n : ℕ) : Measurable (fun x : ℕ→PlaneCode×Y=>x n) :=
    @measurable_pi_apply ℕ (fun _=>PlaneCode×Y) (fun _=>inferInstance) n
  have hmaxcoord (n : ℕ) : Measurable (fun x : (ℕ→PlaneRay)×Y=>(x.1 n,x.2)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hLaw (n : ℕ) : P.map (D ∘ fun x=>x n)=μ n := by
    rw [←Measure.map_map hD (hcoord n),hPn n]
    change ((μ n).map E).map D=μ n
    rw [Measure.map_map hD hE,Measure.map_congr (hDE n),Measure.map_id]
  have hfa (n : ℕ) : ∀ᵐ x∂P,f n (D (x (n+1)))=(r n (D (x (n+1))).1,(D (x (n+1))).2) := by
    have hh : ∀ᵐ z∂(μ (n+1)),f n z=(r n z.1,z.2) := (hr n).ae_eq_mk.symm
    rw [←hLaw (n+1)] at hh
    exact ae_of_ae_map (hD.comp (hcoord (n+1))).aemeasurable hh
  have hdec (n : ℕ) : ∀ᵐ x∂P,D (E (f n (D (x (n+1)))))=f n (D (x (n+1))) := by
    have hfmap : (μ (n+1)).map (f n)=μ n := (Measure.map_congr (hr n).ae_eq_mk.symm).trans (hm n)
    have hh := ae_of_ae_map (hf n).aemeasurable (hfmap.symm ▸ hDE n)
    exact ae_of_ae_map (hD.comp (hcoord (n+1))).aemeasurable ((hLaw (n+1)).symm ▸ hh)
  have hstep : ∀ᵐ x∂P,∀ n,D (x n)=(r n (decodePlane (x (n+1)).1),(x (n+1)).2) := by
    filter_upwards [hPc,ae_all_iff.2 hfa,ae_all_iff.2 hdec] with x hx hy hz
    intro n
    rw [←hx n]
    exact (hz n).trans (hy n)
  let I (x : ℕ→PlaneCode×Y) : (ℕ→PlaneRay)×Y := (fun n=>decodePlane (x n).1,(x 0).2)
  have hI : Measurable I := (Measurable.of_eval fun n=>measurable_decodePlane.comp (hcoord n).fst).prodMk (hcoord 0).snd
  let J := P.map I
  have hField : ∀ᵐ x∂P,∀ n,(x n).2=(x 0).2 := by
    filter_upwards [hstep] with x hx
    intro n
    induction n with
    | zero=>rfl
    | succ n ih=>exact (congrArg Prod.snd (hx n)).symm.trans ih
  have hJ (n : ℕ) : J.map (fun x=>(x.1 n,x.2))=μ n := by
    change (P.map I).map (fun x=>(x.1 n,x.2))=μ n
    rw [Measure.map_map (hmaxcoord n) hI]
    refine (Measure.map_congr ?_).trans (hLaw n)
    filter_upwards [hField] with x hx
    exact Prod.ext rfl (hx n).symm
  refine ⟨J,(Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance,hJ,?_⟩
  let A (x : (ℕ→PlaneRay)×Y) : ℕ→PlaneCode×Y := fun n=>E (x.1 n,x.2)
  let B (x : ℕ→PlaneCode×Y) : (ℕ→PlaneRay)×Y := I x
  have hA : Measurable A := @Measurable.of_eval _ ℕ (fun _=>PlaneCode×Y) _ (fun _=>inferInstance) _ (fun n=>hE.comp (hmaxcoord n))
  have hBA : ∀ᵐ x∂J,B (A x)=x := by
    have hcont (n : ℕ) : ∀ᵐ x∂J,x.1 n∈N20_0.planeCont :=
      ae_of_ae_map (hmaxcoord n).aemeasurable ((hJ n).symm ▸ hc n)
    filter_upwards [ae_all_iff.2 hcont] with x hx
    exact Prod.ext (funext fun n=>decodePlane_encode (hx n)) rfl
  have hPred : ∀ᵐ x∂P,∀ n,r n ((B (A (I x))).1 (n+1))=(B (A (I x))).1 n := by
    filter_upwards [hstep,ae_of_ae_map hI.aemeasurable hBA] with x hx hy
    rw [hy]
    intro n
    exact (congrArg Prod.fst (hx n)).symm
  letI : StandardBorelSpace (ℕ→PlaneCode×Y) := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×Y) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  have hPred' := ae_map_pred_standard (P:=P) (p:=fun c : ℕ→PlaneCode×Y=>∀ n,r n ((B c).1 (n+1))=(B c).1 n) (hA.comp hI) hPred
  rw [←Measure.map_map hA hI] at hPred'
  filter_upwards [ae_of_ae_map hA.aemeasurable hPred',hBA] with x hx hy
  rwa [hy] at hx

end IGBlueprint.Lib.N22_1
