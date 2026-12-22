import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N22_1ExitWitnessComplete
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N20_0Density
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N25_6MaxOrdinary

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

/-- Every fixed cut of the actual stationary plane law has an interior
separator, hence every rational cut on one common event does. -/
theorem rayLaw_rational_separated (p : Seed) (hp : p.good) :
    ∀ᵐ e∂p.rayLaw,∀ s : ℚ,e.X s∈Ioo 0 (2*π) := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  letI : IsProbabilityMeasure uniformPhase := circleAngleLaw_map_phase ▸
    (Measure.isProbabilityMeasure_map_iff measurable_circlePhase.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure (gapLaw p.q p.ρ p.μ) := (gapLaw_probability hp.1 hp.2).1
  apply ae_all_iff.2
  intro s
  have hObs := ((N24_5.planeLaw_rayLaw hp).2.2 (s:ℝ)).2.1
  have hX : p.rayLaw.map (fun e=>e.X (s:ℝ))=gapLaw p.q p.ρ p.μ := by
    rw [show (fun e : PlaneRay=>e.X (s:ℝ))=Prod.snd∘(fun e=> (e.phase p.ρ (s:ℝ),e.X (s:ℝ))) from rfl,
      ←Measure.map_map measurable_snd (measurable_plane_phase_gap p.ρ s),hObs.2,Measure.map_snd_prod,measure_univ,one_smul]
  have hE : ∀ᵐ x∂gapLaw p.q p.ρ p.μ,x∈Ioo 0 (2*π) := ae_iff.2 (gapLaw_probability hp.1 hp.2).2
  exact ae_of_ae_map ((measurable_pi_apply (s:ℝ)).comp measurable_planeX).aemeasurable (hX.symm ▸ hE)

/-- The actual unique proper compact-exit ray has the same separated
rational cuts before its exit. This uses absolute continuity of the
full marked ray from the forward seam, retaining its separator. -/
theorem proper_rational_separated (p : Seed) (hp : p.good) {U V : Window} {m : ℂ→ℝ}
    (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x∂exitJoint p m V U,∀ s : ℚ,(s:ℝ)≤x.1.exitTime V→x.1.X s∈Ioo 0 (2*π) := by
  obtain ⟨Ω,mΩ,bΩ,nΩ,ν,sν,nν,Φ,g,hΦ,hg,hProb,hLaw,hAC,hRead⟩ :=
    exitFullWitness p hp U V m hU hV
  letI := mΩ
  letI := bΩ
  letI := nΩ
  letI := hProb
  letI : IsProbabilityMeasure (ν.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hSep : ∀ᵐ ω∂ν,∀ s : ℚ,(g ω).X s∈Ioo 0 (2*π) :=
    ae_of_ae_map hg.aemeasurable (hAC.ae_le (rayLaw_rational_separated p hp))
  have hGen : ∀ᵐ ω∂ν,(g ω).generated :=
    ae_of_ae_map hg.aemeasurable (hAC.ae_le ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h=>h.1))
  have hSource : ∀ᵐ ω∂ν,∀ s : ℚ,(s:ℝ)≤(Φ ω).1.exitTime V→(Φ ω).1.X s∈Ioo 0 (2*π) := by
    filter_upwards [hSep,hGen,hRead] with ω hS hG hR
    obtain ⟨i,hi⟩:=hR.2
    let e:=liftRay (g ω) i
    have he : e.generated:=fun T=>liftRay_geometric (hG T) i
    have hhit:=generated_has_exit he hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    have htime:=(exitRay_stopped_of_hit hV.1 (N20_0.continuous_of_generated he).2 (he 0).1 hhit).1
    intro s hs
    change (Φ ω).1=e.exitRay V at hi
    rw [hi,htime] at hs
    rw [hi]
    change (g ω).X (min (e.exitTime V) (s:ℝ))∈Ioo 0 (2*π)
    rw [min_eq_right hs]
    exact hS s
  rw [←hLaw]
  exact ae_map_continuous_pair_sigmaFinite hΦ.aemeasurable (hRead.mono fun _ h=>h.1) hSource

/-- Separated rational cuts hold throughout one conull maximal sample,
including the actual atClock reader used by every later opening. -/
theorem maximal_rational_separated (p : Seed) (hp : p.good) {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hEx : Exhausts U (exhauster U)) {J : Measure (MaxPair U)}
    (hMax : Maximal p U m (exhauster U) J) :
    ∀ᵐ x∂J,∀ s : ℚ,Ray.live U x.1 s→(Ray.atClock U x.1 s).X s∈Ioo 0 (2*π) := by
  have hAll (n : ℕ) : ∀ᵐ x∂J,∀ s : ℚ,(s:ℝ)≤Ray.endTime U x.1 n→(x.1 n).X s∈Ioo 0 (2*π) := by
    have h := proper_rational_separated p hp hU (hEx.1 n).1
    have hLevel := hMax.2.2 n
    rw [←hLevel.2] at h
    exact ae_of_ae_map hLevel.1 h
  filter_upwards [ae_all_iff.2 hAll] with x hx
  intro s hs
  let n := sInf {n | (s:ℝ)≤Ray.endTime U x.1 n}
  have hn : (s:ℝ)≤Ray.endTime U x.1 n := Nat.sInf_mem hs
  change (x.1 n).X (min (s:ℝ) s)∈Ioo 0 (2*π)
  rw [min_self]
  exact hx n s hn

end IGBlueprint.Lib.N25_6
