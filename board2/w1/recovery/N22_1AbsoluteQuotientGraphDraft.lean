import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt
import IGBlueprint.Lib.N22_1AbsoluteGraph
import IGBlueprint.Lib.N22_1PeriodGraphTilt
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1AbsoluteStopTransport
import IGBlueprint.Lib.N21_2AnchorRestrict

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- The graph of the actual stopped sample descends from the absolute
retained field to its single height quotient, using all integer lifts. -/
theorem absolute_quotient_graph {p : Seed} (hp : p.good) {U V A : Window} (hV : exitWindow V U)
    (hA : (points A).Nonempty) (hGraph : PlaneGraph p)
    {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    {F : N21_2.EntranceSample→PlaneField} (hF : Measurable F)
    (hJoin : Q.map (entranceJoin p)=entrance p)
    (hRed : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2) :
    let T := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
    let I (x : N21_2.EntranceSample×ℤ) := ((absoluteSampler p F x).1.exitRay V,(absoluteSampler p F x).2)
    let S := T.map I
    SigmaFinite S →
    (Recovers S Prod.snd (fun x=>x.1.exitPath V)) ∧
      (Recovers S (restrictDist A∘Prod.snd) (fun x=>x.1.exitPath V) →
        Recovers S (fun x=>reduceField p.r (restrictDist A x.2)) (fun x=>x.1.exitPath V)) := by
  intro T I S hS
  letI := hS
  let Q₀ := Q.prod (Measure.count : Measure ℤ)
  have hI₀ := measurable_absoluteSampler p hF
  have hCont : ∀ᵐ x∂T,(absoluteSampler p F x).1∈planeCont :=
    ae_of_all _ fun x=>liftRay_cont (decodePlane_cont (x.1.1 0).1) x.2
  have hI : AEMeasurable I T :=
    (aemeasurable_exitRay (measurable_fst.comp hI₀) hCont V).prodMk
      (measurable_snd.comp hI₀).aemeasurable
  have hIc : ∀ᵐ x∂T,(I x).1∈planeCont := by
    filter_upwards [hCont] with x hx
    exact ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),hx.1.2.comp (continuous_const.min continuous_id)⟩,
      hx.2.comp (continuous_const.min continuous_id)⟩
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (N21_2.EntranceSample×ℤ) := StandardBorelSpace.prod
  obtain ⟨f,hfm,hf⟩ := absolute_graph_reader hp hV hGraph hJoin hRed
  have hfT : ∀ᵐ x∂T,f (reduceField p.r (I x).2)=(I x).1.exitPath V :=
    Measure.smul_absolutelyContinuous.ae_le hf
  constructor
  · refine ⟨measurable_snd.aemeasurable,f∘reduceField p.r,hfm.comp (measurable_reduce _),?_⟩
    exact ae_map_continuous_pair_sigmaFinite hI hIc hfT
  · rintro ⟨_,g,hgm,hg⟩
    have hpos : ENNReal.ofReal p.r≠0 := ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp)
    have hAC : Q₀≪T := by intro B hB;exact (mul_eq_zero.1 hB).resolve_left hpos
    have hBoth : ∀ᵐ z∂Q₀,g (restrictDist A (I z).2)=f (reduceField p.r (I z).2) := by
      apply hAC.ae_le
      filter_upwards [ae_of_ae_map hI (show ∀ᵐ y∂S,g (restrictDist A y.2)=y.1.exitPath V from hg),hfT] with z hz hfz
      exact hz.trans hfz.symm
    let Fₐ (x : N21_2.EntranceSample) := restrictDist A (F x)
    have hFₐ : Measurable Fₐ := (measurable_restrictDist A).comp hF
    have hRestrict (z : N21_2.EntranceSample×ℤ) :
        restrictDist A (I z).2=shift (Fₐ z.1) ((z.2:ℝ)*p.r) := by
      change restrictDist A (shift (F z.1) ((z.2:ℝ)*p.r))=_
      rw [←restrictField_eq (le_top : A≤⊤),restrict_shift le_top,restrictField_eq le_top]
    let C (x : N21_2.EntranceSample) := f (reduceField p.r (F x))
    have hAll : ∀ᵐ z∂Q₀,g (shift (Fₐ z.1) ((z.2:ℝ)*p.r))=C z.1 := by
      filter_upwards [hBoth] with z hz
      rw [←hRestrict,hz]
      change f (reduceField p.r (shift (F z.1) ((z.2:ℝ)*p.r)))=f (reduceField p.r (F z.1))
      rw [(reduce_eq_iff_window.2 ⟨z.2,rfl⟩).symm]
    obtain ⟨φ,hφ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hA
    obtain ⟨_,v,hvm,hv⟩ := period_graph_tilt (seed_r_pos hp) φ hφ hFₐ hgm hAll
      (T:=T) Measure.smul_absolutelyContinuous
    refine ⟨((show Measurable (reduceField (U:=A) p.r) from fun _ h=>h).comp ((measurable_restrictDist A).comp measurable_snd)).aemeasurable,v,hvm,?_⟩
    apply ae_map_continuous_pair_sigmaFinite hI hIc
    filter_upwards [hv,hfT] with z hz hfz
    rw [hRestrict]
    change v (reduceField p.r (shift (Fₐ z.1) ((z.2:ℝ)*p.r)))=_
    rw [hz,←hfz]
    change f (reduceField p.r (F z.1))=f (reduceField p.r (shift (F z.1) ((z.2:ℝ)*p.r)))
    rw [(reduce_eq_iff_window.2 ⟨z.2,rfl⟩)]

end IGBlueprint.Lib.N22_1
