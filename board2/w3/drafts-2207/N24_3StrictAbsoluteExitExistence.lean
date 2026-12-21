import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N24_3StrictAbsoluteStopTransport
import IGBlueprint.Lib.N24_3StrictAbsoluteLaw

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N22_1 N20_0 N21_2 N25_2 LQGMetric

/-- The genuine absolute entrance intensity restricted to its first exit
has the complete marked laws and the original unpinned field marginal. -/
theorem exists_strict_absolute_exit_with_source (p : Seed) (hp : p.good) {U V : Window}
    (hV : exitWindow V U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) :
    ∃ Q : Measure N21_2.EntranceSample,∃ _ : IsProbabilityMeasure Q,∃ F : N21_2.EntranceSample→PlaneField,
      Measurable F ∧ Q.map (entranceJoin p)=entrance p ∧
      (∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2) ∧
      let S := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
      let I := absoluteSampler p F
      let J := S.map (fun x=>((I x).1.exitRay V,(I x).2))
      StrictAbsoluteExitLaw p V J ∧ J.map Prod.snd=(P.prod volume).map (model 1 h) := by
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hMarg,hFin,hCan,hGiven⟩ := exists_strict_absolute_law_with_lift p hp hh
  letI := hQ
  let T := Q.prod (Measure.count : Measure ℤ)
  let S := ENNReal.ofReal p.r • T
  let I := absoluteSampler p F
  let R := Prod.fst ∘ I
  let G := Prod.snd ∘ I
  have hI : Measurable I := measurable_absoluteSampler p hF
  have hR : Measurable R := measurable_fst.comp hI
  have hG : Measurable G := measurable_snd.comp hI
  have hJ : S.map I=ENNReal.ofReal p.r • T.map I := Measure.map_smul _ hI.aemeasurable
  have hMarg' : S.map G=(P.prod volume).map (model 1 h) := by
    rw [←Measure.map_map measurable_snd hI,hJ,hMarg]
  haveI : SigmaFinite (S.map G) := hMarg'.symm ▸ sigmaFinite_unpinned_model hh.measurable mass_entrancePlaneAnchor
  have hc : ∀ᵐ x∂S,R x∈planeCont := ae_of_all _ fun x=>liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have hcan : ∀ᵐ x∂S,∀ t,(R x).canonicalTo t := ae_of_ae_map hI.aemeasurable (hJ.symm ▸ hCan)
  have hGeom : ∀ᵐ x∂S,Tendsto (R x).η atBot (𝓝 0) ∧ ∃ t,(R x).η t∉points V := by
    filter_upwards [hcan] with x hx
    have hGe : (R x).generated := fun t=>(hx t).1
    exact ⟨(hGe 0).1,generated_has_exit hGe hV.1 (hV.2.2.1.isBounded.subset subset_closure)⟩
  have hStopped : ∀ᵐ x∂S,((R x).exitRay V).stoppedAt V ∧
      ((R x).exitRay V).admissibleTo (((R x).exitRay V).exitTime V) ∧
      (p.ρ=0→((R x).exitRay V).passiveTo (((R x).exitRay V).exitTime V)) := by
    filter_upwards [hcan,hGeom,hc] with x hx hg hcx
    obtain ⟨hT,hStop⟩ := exitRay_stopped_of_hit hV.1 hcx.1.2 hg.1 hg.2
    refine ⟨hStop,?_,?_⟩
    · rw [hT]
      exact admissibleTo_absolute ⟨(hx ((R x).exitTime V)).1,(hx ((R x).exitTime V)).2.1⟩ le_rfl
    · intro _
      rw [hT]
      exact passiveTo_absolute (hx ((R x).exitTime V)).2 le_rfl
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (N21_2.EntranceSample×ℤ) := StandardBorelSpace.prod
  let J := S.map (fun x=>((R x).exitRay V,G x))
  have hMap : AEMeasurable (fun x=>((R x).exitRay V,G x)) S :=
    (aemeasurable_exitRay hR hc V).prodMk hG.aemeasurable
  refine ⟨Q,hQ,F,hF,hJoin,hRed,strict_absolute_exit_law_of_stop hR hG p V hV.1 hc hGeom hStopped ?_,?_⟩
  · intro τ hτ
    have hRay : S.map R=(ENNReal.ofReal p.r • T.map I).map Prod.fst := by
      rw [←hJ,Measure.map_map measurable_fst hI]
    obtain ⟨K,hK,M,hM,hLaw,hChar,hRep⟩ := hGiven τ (hRay ▸ hτ)
    letI := hK
    have hLaw' : Given (S.map I) (markedObservation τ) Prod.snd K := hJ.symm ▸ hLaw
    have hPull := given_pull_ae hI K hLaw'
    have hpos : ENNReal.ofReal p.r≠0 := ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp)
    have hAc : T.map I ≪ ENNReal.ofReal p.r • T.map I := by
      intro A hA
      exact (mul_eq_zero.1 hA).resolve_left hpos
    have hτ₀ := (strictPlaneRecordStop_mono_ac (hAc.map measurable_fst) (hRay ▸ hτ)).1
    have hFin₀ := sigmaFinite_markedObservation p hF hτ₀
    have hObs : AEMeasurable (markedObservation τ) (T.map I) :=
      hLaw.1.mono_ac hAc
    have hFin' : SigmaFinite ((S.map I).map (markedObservation τ)) := by
      rw [hJ,Measure.map_smul _ hObs]
      letI := hFin₀
      rw [←ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r:=p.r))]
      change SigmaFinite ((ENNReal.ofReal p.r).toNNReal • (T.map I).map (markedObservation τ))
      exact inferInstance
    refine ⟨?_,K,hK,M,hM,hPull,?_,?_⟩
    · change SigmaFinite (S.map (markedObservation τ∘I))
      rw [←AEMeasurable.map_map_of_aemeasurable hLaw'.1 hI.aemeasurable]
      exact hFin'
    · intro φ
      exact ae_of_ae_map hI.aemeasurable (hJ.symm ▸ hChar φ)
    · exact ae_of_ae_map hI.aemeasurable (hJ.symm ▸ hRep)
  · change J.map Prod.snd=_
    rw [show J=S.map (fun x=>((R x).exitRay V,G x)) from rfl,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hMap]
    exact hMarg'

/-- The genuine absolute entrance intensity restricted to its first exit
has the complete marked laws and the original unpinned field marginal. -/
theorem exists_strict_absolute_exit (p : Seed) (hp : p.good) {U V : Window}
    (hV : exitWindow V U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) :
    ∃ J : Measure (PlaneRay×PlaneField), StrictAbsoluteExitLaw p V J ∧
      J.map Prod.snd=(P.prod volume).map (model 1 h) := by
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hLaw,hMarg⟩ := exists_strict_absolute_exit_with_source p hp hV hh
  exact ⟨_,hLaw,hMarg⟩

end IGBlueprint.Lib.N24_3
