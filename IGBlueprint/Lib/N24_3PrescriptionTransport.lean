import IGBlueprint.Lib.N24_3GreenPush
import IGBlueprint.Lib.N24_3Green
import IGBlueprint.Lib.N22_1AbsoluteRead
import InteractingSLE.Spec.Restart.ChartGauss

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 N22_1 N20_0 LQGMetric

/-- Equality of the completed record sigma fields from the two
actual inverse Borel record readers. -/
theorem chart_record_readSigma_eq {Ω H H' : Type} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace H'] {P : Measure Ω}
    {R : Ω→H} {S : Ω→H'} {f : H→H'} {g : H'→H}
    (hf : Measurable f) (hg : Measurable g)
    (he : S=ᵐ[P] f∘R) (he' : R=ᵐ[P] g∘S) :
    readSigma P R=readSigma P S := by
  apply le_antisymm
  · rw [disk_readSigma_congr he']
    exact readSigma_mono P (observed_comp_le hg)
  · rw [disk_readSigma_congr he]
    exact readSigma_mono P (observed_comp_le hf)

/-- Transport the actual proper joint exit prescription from the two
record readers, exact admissibility and the grounded mean identity.
The output is the raw mapped joint law required by the 24.3 and
Q016 local-kernel proofs. -/
theorem map_proper_exit_prescription {c : InteriorChart} (hc : c.good) {k : ℝ}
    {m : ℂ→ℝ} (hm : Harmonic (points c.U) m) {B : Window}
    {J : Measure (ExitPair c.U)}
    (hJ : ExitPrescription (Seed.flow k 0 0) m B J)
    {T : PlaneRay→PlaneRay} (hT : Measurable T)
    (hTc : ∀ᵐ x∂J,T x.1∈planeCont)
    (hGeom : ∀ᵐ x∂J,let e:=T x.1;let t:=e.exitTime (c.image B);
      e.stoppedAt (c.image B) ∧ e.admissibleTo t ∧ ((Seed.flow k 0 0).ρ=0→e.passiveTo t))
    (hStops : ∀ τ,exitStop (c.image B) (J.map (fun x=>(T x.1,c.write k x.2))) τ →
      ∃ σ : PlaneRay→ℝ,exitStop B J σ ∧
        ∃ f g : ℝ×PlaneRay→ℝ×PlaneRay,Measurable f ∧ Measurable g ∧
          (∀ᵐ x∂J,(τ (T x.1),(T x.1).absolute (τ (T x.1)))=f (σ x.1,x.1.absolute (σ x.1))) ∧
          (∀ᵐ x∂J,(σ x.1,x.1.absolute (σ x.1))=g (τ (T x.1),(T x.1).absolute (τ (T x.1)))) ∧
          (∀ᵐ x∂J,IsOpen (points c.U\x.1.trace (σ x.1)) ∧
            IsOpen (points c.V\(T x.1).trace (τ (T x.1))) ∧
            c.g '' (points c.V\(T x.1).trace (τ (T x.1)))=points c.U\x.1.trace (σ x.1)) ∧
          (∀ᵐ x∂J,∀ M : Fld c.U,x.1.grounded (Seed.flow k 0 0) m (σ x.1) M →
            (T x.1).grounded (Seed.flow k 0 0) (c.imageMean k m) (τ (T x.1)) (c.write k M))) :
    ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image B)
      (J.map (fun x=>(T x.1,c.write k x.2))) := by
  let p := Seed.flow k 0 0
  let I (x : ExitPair c.U) : ExitPair c.V := (T x.1,c.write k x.2)
  let Q := J.map I
  have hIm : Measurable I := (hT.comp measurable_fst).prodMk
    ((measurable_chart_write hc k).comp measurable_snd)
  letI : IsProbabilityMeasure J := hJ.1.1
  letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hIm.aemeasurable).2 inferInstance
  have hJc := exit_continuous hJ
  have hQG : GFF Q Prod.snd (c.imageMean k m) := by
    have hG := chart_write_GFF hc k hm hJ.1
    refine ⟨inferInstance,measurable_snd,?_⟩
    exact InteractingSLE.Restart.isZBGFFProcess_map hIm
      (fun φ=>(measurable_distOn_apply φ).comp measurable_snd |>.sub_const _) hG.2.2
  have hQc : ∀ᵐ x∂Q,x.1∈planeCont :=
    (ae_map_iff hIm.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2 hTc
  refine ⟨hQG,ae_map_chartExit_pred hIm.aemeasurable hJc hTc hGeom,?_⟩
  intro τ hτ
  obtain ⟨σ,hσ,f,g,hf,hg,hfEq,hgEq,hA,hGround⟩ := hStops τ hτ
  let R (x : ExitPair c.U) := (σ x.1,x.1.absolute (σ x.1))
  let S (x : ExitPair c.V) := (τ x.1,x.1.absolute (τ x.1))
  let D (x : ExitPair c.V) := points c.V\x.1.trace (τ x.1)
  let D₀ (x : ExitPair c.U) := points c.U\x.1.trace (σ x.1)
  obtain ⟨M,hM,hMG⟩ := hJ.2.2 σ hσ
  have hRm : AEMeasurable R J := (hσ.1.1.comp_measurable measurable_fst).prodMk
    (aemeasurable_absolute measurable_fst hJc (hσ.1.1.comp_measurable measurable_fst))
  have hSm : AEMeasurable S Q := (hτ.1.1.comp_measurable measurable_fst).prodMk
    (aemeasurable_absolute measurable_fst hQc (hτ.1.1.comp_measurable measurable_fst))
  have hRead : readSigma J R=readSigma J (S∘I) :=
    chart_record_readSigma_eq hf hg hfEq hgEq
  have hChart := chart_greenGiven hc k hMG (A':=D∘I) (hA.mono fun x hx=>
    ⟨hx.1,hx.2.1,diff_subset,hx.2.2⟩)
  rw [hRead] at hChart
  obtain ⟨N,hN,hNG⟩ := greenGiven_push_chartExit hIm.aemeasurable hJc hTc
    (hSm.comp_measurable hIm) hSm (EventuallyEq.rfl)
    ((measurable_chart_write hc k).comp measurable_snd).aemeasurable
    (ae_of_all _ fun x=>rfl) (EventuallyEq.rfl) hChart
  refine ⟨N,?_ ,hNG⟩
  apply ae_map_chartExit_pred hIm.aemeasurable hJc hTc
  filter_upwards [hM,hGround,hN] with x hx hG hn
  change (T x.1).grounded p (c.imageMean k m) (τ (T x.1)) ((N∘I) x)
  rw [←hn]
  exact hG (M x) hx

end IGBlueprint.Lib.N24_3
