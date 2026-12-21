import IGBlueprint.Lib.N28_2OrdinaryRecruit
import IGBlueprint.Lib.N28_2HelperCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2

/-- An already recruited ordinary receiver has an absolutely
continuous full maximal marginal. Recruit another complete ordinary
array conditioned on that very receiver, so 27.3 holds for it and
its new confined companions without changing the original experiment. -/
theorem rerecruit_ordinary_array {X : Type*} [MeasurableSpace X]
    {V : Window} (hV : Greenian V) (hVtop : V≠⊤) (hConn : IsConnected (points V))
    {k β : ℝ} (hk : flowing k) (P : Measure X) [IsProbabilityMeasure P]
    (z : ℕ→ℂ) (hz : ∀ n,z n∈points V)
    (hW : ∀ n,Greenian (around V (z n))) (hWtop : ∀ n,around V (z n)≠⊤)
    (hWConn : ∀ n,IsConnected (points (around V (z n))))
    (F : X→MaxPair (around V (z 0))) (hF : Measurable F)
    (hAC : P.map F≪maximal (.flow k 0 0) (around V (z 0)) (fun _ => β*chi k)) :
    ∃ (μ : Measure (Fld V × (ℕ→ℕ→PlaneCode)))
      (Q : Measure (X × (Fld V × (ℕ→ℕ→PlaneCode)))),
      OrdinaryFamily (.proper V (fun _ => 0)) k μ z (fun _ => β) Prod.fst
        (fun x n => rayDecode (x.2 n)) ∧
      IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧ Q.map Prod.snd≪μ ∧
      ∀ᵐ x ∂Q, F x.1=(rayDecode (x.2.2 0),moveField (around V (z 0)) (z 0) (β*chi k) x.2.1) := by
  obtain ⟨μ,hFam⟩ := exists_ordinary_array hV hVtop hConn k hk z (fun _ => β) hz hW hWtop hWConn
  letI : IsProbabilityMeasure μ := hFam.2.2.1
  let f := fun x : Fld V × (ℕ→ℕ→PlaneCode) =>
    (rayDecode (x.2 0),moveField (around V (z 0)) (z 0) (β*chi k) x.1)
  let M := maximal (.flow k 0 0) (around V (z 0)) (fun _ => β*chi k)
  have hRef : HasLawOn μ f M := by
    have hs := hFam.2.2.2.2.1 0
    simpa only [f,RaySample,Background.proper,if_neg hVtop,zero_add,show (Seed.flow k 0 0).σ=chi k from rfl] using hs.2.2
  let E := encodeMaxPair (U:=around V (z 0))
  have hE : Measurable E := measurable_encodeMaxPair _
  let G := E ∘ f
  have hG : AEMeasurable G μ := hE.comp_aemeasurable hRef.1
  let G' := hG.mk G
  have hGm : Measurable G' := hG.measurable_mk
  have hG'law : μ.map G' = M.map E := by
    rw [← Measure.map_congr hG.ae_eq_mk,← AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hRef.1,hRef.2]
  have hLaw : P.map (E ∘ F)≪μ.map G' := by
    rw [hG'law,← Measure.map_map hE hF]
    exact hAC.map hE
  obtain ⟨Q,hQ,hQP,hQμ,hMatch⟩ := lift_reference_ac (hE.comp hF) hGm hLaw
  letI := hQ
  have hCar : ∀ᵐ x ∂M,∀ n,x.1 n∈N20_0.planeCont :=
    (maximal_reference_law (ordinary_seed_calibration hk).1
      (show properData (around V (z 0)) (fun _ => β*chi k) from
        ⟨hW 0,hWConn 0,by simpa only [sub_self] using (around_translate_bij hVtop (z 0)).2.mapsTo (hz 0),
          hWtop 0,fun _ _ => InnerProductSpace.harmonicAt_const _⟩)).2.2
  have hGoodF := ae_of_ae_map measurable_fst.aemeasurable (hQP.symm ▸ ae_of_ae_map hF.aemeasurable (hAC.ae_le hCar))
  have hGoodG := ae_of_ae_map measurable_snd.aemeasurable (hQμ.ae_le (ae_of_ae_map hRef.1 (hRef.2.symm ▸ hCar)))
  have hVersion := ae_of_ae_map measurable_snd.aemeasurable (hQμ.ae_le hG.ae_eq_mk)
  refine ⟨μ,Q,hFam,hQ,hQP,hQμ,?_⟩
  filter_upwards [hMatch,hGoodF,hGoodG,hVersion] with x hx hxf hxg hxv
  change G' x.2=E (F x.1) at hx
  rw [← hxv] at hx
  have hh := congrArg (decodeMaxPair (U:=around V (z 0))) hx
  change decodeMaxPair (encodeMaxPair (f x.2))=decodeMaxPair (encodeMaxPair (F x.1)) at hh
  rw [decode_encodeMaxPair hxg,decode_encodeMaxPair hxf] at hh
  exact hh.symm

end IGBlueprint.Lib.N28_2
