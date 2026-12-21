import IGBlueprint.Lib.N28_2StoppedChain
import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N28_2PlaneSample

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N22_1 N20_0 LQGMetric InteractingSLE.GFF

/-- The actual proper exit prescription is dominated by the genuine
absolutely lifted stopped entrance ray marginal. The verified forward
seam transfer, together with the original 22.1 uniqueness proposition,
therefore transports the full finite return chain, including its
marked retained-circle record rule, to every proper compact exit. -/
theorem ae_proper_exit_return_chains {p : Seed} (hp : p.good) (hk : p.q<4) (hc : p.ρ<avoid p.q)
    {U V : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x ∂exitJoint p m V U,prefixReturnChains x.1 (x.1.exitTime V) := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hLaw,hMarg⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance
    (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  let X := N21_2.EntranceSample×ℤ
  letI : StandardBorelSpace X := StandardBorelSpace.prod
  let S : Measure X := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
  haveI : SigmaFinite S := by
    dsimp [S]
    rw [← ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r:=p.r))]
    change SigmaFinite ((ENNReal.ofReal p.r).toNNReal • (Q.prod (Measure.count : Measure ℤ)))
    infer_instance
  let g (x : X) := (entranceJoin p x.1).1
  let a (x : X) := (absoluteSampler p F x).1
  let e (x : X) := (a x).exitRay V
  have ha : Measurable a := measurable_fst.comp (measurable_absoluteSampler p hF)
  have haCont (x : X) : a x∈planeCont := liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have he : AEMeasurable e S := aemeasurable_exitRay ha (ae_of_all _ haCont) V
  have hGen := ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => h.1)
  have hQEvent : ∀ᵐ x ∂Q,
      ((entranceJoin p x).1).generated ∧
      ∀ L T : ℝ, ∃ n : ℕ,∃ c : ℕ→ℝ,c 0<min L T ∧ ((entranceJoin p x).1).clean (c 0) ∧ c n≤T ∧
      (∀ i<n,((entranceJoin p x).1).nextLoop (c i) (c (i+1))) ∧
      (∀ i≤n,((entranceJoin p x).1).intervalRule (c i)) ∧ InjOn (entranceJoin p x).1.η (Icc (c n) T) := by
    have hh := N29_1.ae_entrance_fst hp (hGen.and (ae_finite_clean_chain (n28_1 p hp hk hc)))
    exact ae_of_ae_map (measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hh)
  have hProd : (Q.prod (Measure.count : Measure ℤ)).map Prod.fst≪Q := by
    rw [Measure.map_fst_prod]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hProdEvent := ae_of_ae_map measurable_fst.aemeasurable (hProd.ae_le hQEvent)
  have hSAC : S≪Q.prod (Measure.count : Measure ℤ) :=
    Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hSEvent := hSAC.ae_le hProdEvent
  have hEEvent : ∀ᵐ x ∂S,prefixReturnChains (e x) ((e x).exitTime V) := by
    filter_upwards [hSEvent] with x hx
    have hhit := generated_has_exit hx.1 hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    have hη : (a x).η=(g x).η := rfl
    obtain ⟨hT,_⟩ := exitRay_stopped_of_hit hV.1 (haCont x).1.2
      (by rw [hη]; exact (hx.1 0).1) (by rw [hη]; exact hhit)
    change prefixReturnChains ((a x).exitRay V) ((a x).exitRay V).exitTime V
    rw [hT]
    exact prefixReturnChains_of_plane hx.2 x.2 ((a x).exitTime V)
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U≤U)
  obtain ⟨J,hJ,hAC,_⟩ := forward_absolute_exit_graph_ac hh hU hV G hLaw hMarg
  have hJUnique := ((n22_1 p U m hp hU).1 V hV).1
  have heq : exitJoint p m V U=J := hJUnique.unique (Classical.epsilon_spec (p:=ExitPrescription p m V) ⟨J,hJ⟩) hJ
  have hSmap : (S.map (fun x => (e x,(absoluteSampler p F x).2))).map Prod.fst=S.map e :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (he.prodMk (measurable_snd.comp (measurable_absoluteSampler p hF)).aemeasurable)
  have hAc : J.map Prod.fst≪S.map e := hSmap ▸ hAC
  have hECont : ∀ᵐ x ∂S,e x∈planeCont := ae_of_all _ fun x=>
    ⟨⟨(haCont x).1.1.comp (continuous_const.min continuous_id),(haCont x).1.2.comp (continuous_const.min continuous_id)⟩,
      (haCont x).2.comp (continuous_const.min continuous_id)⟩
  have hEvent := ae_map_continuous_ray_sigmaFinite he hECont hEEvent
  rw [heq]
  exact ae_of_ae_map measurable_fst.aemeasurable (hAc.ae_le hEvent)

end IGBlueprint.Lib.N28_2
