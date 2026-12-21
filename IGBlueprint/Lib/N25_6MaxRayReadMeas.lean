import IGBlueprint.Lib.N25_6MaxFiberCode
import IGBlueprint.Lib.N22_1AeMapSourceSigma

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

/-- Arbitrary propositions about the entire continuous maximal ray
descend to its ray marginal, including on a restricted finite law.
The countable sequence of continuous-path codes is used before
forgetting the single retained field. -/
theorem ae_ray_of_maxPair {U : Window} {P : Measure (MaxPair U)} [IsFiniteMeasure P]
    (hc : ∀ᵐ x∂P,∀ n,x.1 n∈planeCont)
    {Q : Ray→Prop} (hQ : ∀ᵐ x∂P,Q x.1) : ∀ᵐ γ∂P.map Prod.fst,Q γ := by
  let C := (ℕ→PlaneCode)×Fld U
  letI : StandardBorelSpace (ℕ→PlaneCode) := @StandardBorelSpace.pi_countable ℕ inferInstance
    (fun _=>PlaneCode) (fun _=>inferInstance) (fun _=>inferInstance)
  letI : StandardBorelSpace C := StandardBorelSpace.prod
  letI : Nonempty C := ⟨((fun _=>default),0)⟩
  let encode (γ : Ray) : ℕ→PlaneCode := fun n=>encodePlane (γ n)
  let decode (c : ℕ→PlaneCode) : Ray := fun n=>decodePlane (c n)
  have he : Measurable encode := measurable_pi_iff.2 fun n=>
    measurable_encodePlane.comp (measurable_pi_apply n)
  let P' := P.map (maxPairCode (U:=U))
  haveI : IsFiniteMeasure P' := Measure.isFiniteMeasure_map _ _
  have hP' : P'.map maxPairDecode=P := by
    rw [Measure.map_map measurable_maxPairDecode measurable_maxPairCode]
    exact (Measure.map_congr (show maxPairDecode∘maxPairCode =ᵐ[P] id from
      hc.mono fun _ h=>maxPairDecode_code h)).trans Measure.map_id
  have hQ' : ∀ᵐ x : C ∂P', Q (decode x.1) :=
    ae_of_ae_map measurable_maxPairDecode.aemeasurable (hP'.symm ▸ hQ)
  have hCode := ae_map_pred_source_sigmaFinite
    (P:=P') (f:=(Prod.fst : C→ℕ→PlaneCode)) measurable_fst
    (p:=Q∘decode) hQ'
  have hCodeEq : P'.map Prod.fst=(P.map Prod.fst).map encode := by
    rw [Measure.map_map measurable_fst measurable_maxPairCode,
      Measure.map_map he measurable_fst]
    rfl
  rw [hCodeEq] at hCode
  have hCont : ∀ᵐ γ∂P.map Prod.fst,∀ n,γ n∈planeCont := by
    apply (ae_map_iff measurable_fst.aemeasurable ?_).2 hc
    rw [show {γ : Ray | ∀ n,γ n∈planeCont} =
      ⋂ n : ℕ,(fun γ : Ray=>γ n) ⁻¹' planeCont by ext γ;simp]
    exact MeasurableSet.iInter fun n=>measurableSet_planeCont.preimage (measurable_pi_apply n)
  filter_upwards [ae_of_ae_map he.aemeasurable hCode,hCont] with γ hγ hcont
  change Q (decode (encode γ)) at hγ
  have hEq : decode (encode γ)=γ := funext fun n=>decodePlane_encode (hcont n)
  rwa [hEq] at hγ

end IGBlueprint.Lib.N25_6
