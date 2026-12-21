import IGBlueprint.Lib.N21_2AssemblyRestart
import IGBlueprint.Lib.N21_2PlaneResidual
import IGBlueprint.Lib.N21_2Descend

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

def punctureAnchor : Test punctured := by
  let b : ContDiffBump ((1/2:ℝ):ℂ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  refine ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,?_⟩
  rw [b.tsupport_normed_eq]
  change Metric.closedBall ((1/2:ℝ):ℂ) b.rOut ⊆ points punctured
  rw [points_punctured_disk]
  intro z hz
  have hn : ‖z-((1/2:ℝ):ℂ)‖≤1/4 := by simpa [b,Metric.mem_closedBall,dist_eq_norm] using hz
  have hC : ‖((1/2:ℝ):ℂ)‖=1/2 := by norm_num
  refine ⟨?_,?_⟩
  · have h := norm_add_le (z-((1/2:ℝ):ℂ)) ((1/2:ℝ):ℂ)
    rw [sub_add_cancel,hC] at h
    exact mem_ball_zero_iff.2 (by linarith)
  · intro h
    have h0 : z=0 := h
    subst z
    rw [zero_sub,norm_neg,hC] at hn
    norm_num at hn

theorem mass_punctureAnchor : mass punctureAnchor=1 := by
  unfold punctureAnchor mass
  exact ContDiffBump.integral_normed (μ:=(volume:Measure ℂ)) _

/-- Push the assembled stopped law to the frozen plane-pair space.
Countable codes provide a measurable version of its actual quotient
rechart on the image law. -/
theorem given_entranceJoin (p : Seed) (hp : p.good)
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : (Q.map (sequenceCut 0 ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    {τ : PlaneRay→ℝ} (hτ : AEMeasurable τ p.rayLaw)
    {K : CutRec→Measure (Radial×ModField punctured p.r)}
    (h : Given Q (fun x=>(entranceJoin p x).1.record p.ρ (τ (entranceJoin p x).1))
      (fun x=>((entranceJoin p x).1.inward (τ (entranceJoin p x).1),
        (entranceJoin p x).1.rechart p (τ (entranceJoin p x).1) (entranceJoin p x).2)) K) :
    let J := Q.map (entranceJoin p)
    Given J (fun x=>x.1.record p.ρ (τ x.1))
      (fun x=>(x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2)) K := by
  intro J
  let I := entranceJoin p
  have hIm := measurable_entranceJoin p
  have hf : J.map Prod.fst=p.rayLaw := by
    rw [show J=Q.map I from rfl,Measure.map_map measurable_fst hIm]
    change Q.map (Prod.fst ∘ sequenceCut 0 ∘ (Prod.fst : EntranceSample→EntranceSequence))=p.rayLaw
    rw [← Measure.map_map measurable_fst ((measurable_sequenceCut 0).comp measurable_fst)]
    exact hQ
  have hPL := N21_3.rayLaw_planeLaw p hp
  have hAE : ∀ᵐ x∂J,x.1.generated ∧ Continuous x.1.X ∧ x.1.normalized :=
    ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ hPL.2.1)
  let A := anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor
  let B := anchorLift (seed_r_pos hp) mass_punctureAnchor
  let C := PlaneCode×PlaneField
  let E (x : PlanePair p) : C := (encodePlane x.1,A x.2)
  let D (x : C) : PlanePair p := (decodePlane x.1,reduceField p.r x.2)
  have hEm : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk ((measurable_anchorLift _ _).comp measurable_snd)
  have hDE : ∀ᵐ x∂J,D (E x)=x := by
    filter_upwards [hAE] with x hx
    exact Prod.ext (decodePlane_encode ⟨N20_0.continuous_of_generated hx.1,hx.2.1⟩) (reduce_anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor x.2)
  let G (x : PlanePair p) := (x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2)
  let F (x : PlanePair p) := x.1.record p.ρ (τ x.1)
  have hG : AEMeasurable (G ∘ I) Q := h.2.1
  have hF : AEMeasurable F J := by
    let σ := hτ.mk τ
    have hσ : Measurable σ := hτ.measurable_mk
    have hσae : σ=ᵐ[p.rayLaw] τ := hτ.ae_eq_mk.symm
    have hs : ∀ᵐ x∂J,σ x.1=τ x.1 := ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ hσae)
    have hm := N20_0.measurable_record_of_cont (measurable_decodePlane.comp (measurable_encodePlane.comp measurable_fst))
      (fun x : PlanePair p=>decodePlane_cont (encodePlane x.1)) (hσ.comp measurable_fst) p.ρ
    refine hm.aemeasurable.congr ?_
    filter_upwards [hAE,hs] with x hx hsx
    change (decodePlane (encodePlane x.1)).record p.ρ (σ x.1)=F x
    rw [decodePlane_encode ⟨N20_0.continuous_of_generated hx.1,hx.2.1⟩,hsx]
  let g (c : C) : RadialCode×Fld punctured := (encodeRadial (G (D c)).1,B (G (D c)).2)
  have hgC : AEMeasurable (g ∘ E ∘ I) Q := by
    have hm : Measurable (fun z : Radial×ModField punctured p.r=>(encodeRadial z.1,B z.2)) :=
      (measurable_encodeRadial.comp measurable_fst).prodMk ((measurable_anchorLift _ _).comp measurable_snd)
    refine (hm.comp_aemeasurable hG).congr ?_
    filter_upwards [ae_of_ae_map hIm.aemeasurable hDE] with x hx
    change (encodeRadial (G (I x)).1,B (G (I x)).2)=(encodeRadial (G (D (E (I x)))).1,B (G (D (E (I x)))).2)
    rw [hx]
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  have hg : AEMeasurable g (J.map E) := by
    rw [show J=Q.map I from rfl,Measure.map_map hEm hIm]
    exact aemeasurable_descend (hEm.comp hIm) hgC
  let g' (x : RadialCode×Fld punctured) : Radial×ModField punctured p.r :=
    (decodeRadial x.1,reduceField p.r x.2)
  have hg'm : Measurable g' := (measurable_decodeRadial.comp measurable_fst).prodMk
    ((show Measurable (reduceField (U:=punctured) p.r) from fun _ h=>h).comp measurable_snd)
  have hGj : AEMeasurable G J := by
    refine ((hg'm.comp_aemeasurable hg).comp_measurable hEm).congr ?_
    filter_upwards [hAE,hDE] with x hx he
    have hc : (G x).1∈RadTransfer.Cont := by
      have hw : Continuous (x.1.inward (τ x.1)).W := inward_continuous_W hx.1 _
      refine ⟨hw,fun i=>?_⟩
      by_cases hi : i=0
      · subst i;exact hw.sub (hx.2.1.comp (continuous_const.add NNReal.continuous_coe))
      · change Continuous (fun t : ℝ≥0=>if i=0 then (x.1.inward (τ x.1)).W t-x.1.X (τ x.1+t) else 0)
        simp only [if_neg hi]
        exact continuous_const
    change (decodeRadial (encodeRadial (G (D (E x))).1),reduceField p.r (B (G (D (E x))).2))=G x
    rw [he,decodeRadial_encode hc,reduce_anchorLift]
  exact given_map_of_comp_ae hIm hF hGj h

end IGBlueprint.Lib.N21_2
