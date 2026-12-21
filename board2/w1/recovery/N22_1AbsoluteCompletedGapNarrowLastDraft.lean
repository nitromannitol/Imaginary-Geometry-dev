import IGBlueprint.Lib.N22_1AbsoluteExitFuture
import IGBlueprint.Lib.N22_1CanonicalExtendedGapEquation

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter

/-- Continue the actual stopped gap using the same bilateral sample
as the completed center, preserving every genuine early-cut equation. -/
theorem exists_absolute_completed_gap {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ t,Measurable (X t)) ∧ (∀ z,Continuous (fun t=>X t z)) ∧
      (∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→X t z=z.1.1.X t ∧
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t) ∧
      ∀ s : ℝ,(∀ᵐ x∂J,s≤x.1.exitTime V)→
        (∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
          ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=
            cotInt (fun u=>x.1.X (s+u)) t)→
        ∀ᵐ z∂P,GoodGap p.q p.ρ p.μ (X s z)
          (fun u=>C (s+u) z-C s z) (fun u=>X (s+u) z) := by
  intro P C
  letI := hJ.1
  obtain ⟨H,hH,hNoise,hEvent⟩ := absolute_exit_future hp hJ hν
  let X (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := canonicalExtendedGap p V z.1.1 (H z) t
  have hXm (t : ℝ) : Measurable (X t) :=
    (measurable_canonicalExtendedGap p hp V t).comp (measurable_fst.fst.prodMk hH)
  have hXc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>X t z) :=
    continuous_canonicalExtendedGap p hp V z.1.1 (H z)
  have hPGood : ∀ᵐ z∂P,z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) :=
    Measure.quasiMeasurePreserving_fst.ae hJ.2.1
  have hPre : ∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→X t z=z.1.1.X t ∧
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t := by
    filter_upwards [hPGood] with z hz t ht
    exact canonical_extended_gap_prefix hp (continuous_stopped_plane hz.1 hz.2.1) z.2 (H z) ht
  refine ⟨X,hXm,hXc,hPre,?_⟩
  intro s hs hForce
  have hPS : ∀ᵐ z∂P,s≤z.1.1.exitTime V := Measure.quasiMeasurePreserving_fst.ae hs
  have hPF : ∀ᵐ z∂P,noCollisionTime (fun t=>z.1.1.X (s+t)) (z.1.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(z.1.1.exitTime V-s).toNNReal→z.1.1.V (s+t)-z.1.1.V s=
        cotInt (fun u=>z.1.1.X (s+u)) t := Measure.quasiMeasurePreserving_fst.ae hForce
  filter_upwards [hPGood,hPS,hPF,hEvent] with z hz hs hf he
  have hc := continuous_stopped_plane hz.1 hz.2.1
  have hEvent' : (z.1.1.X (z.1.1.exitTime V),H z)∈canonicalGapEvent p.q p.ρ p.μ := by
    simpa only [planeContinuous,if_pos hc] using he
  have hNoise' (u : ℝ≥0) : canonBM0 u (H z)=entranceFuture bilateralNoise (z.1.1.exitTime V) u z.2 := by
    simpa only [planeContinuous,if_pos hc] using hNoise z u
  have hRange (t : ℝ) (ht : t≤z.1.1.exitTime V) : z.1.1.X t∈Icc 0 (2*π) := by
    simpa [fullTurn] using (hz.2.1.1.2.2.2 t ht).1
  have hN (t : ℝ≥0) (ht : t≤(z.1.1.exitTime V-s).toNNReal) :
      noCollisionTime (fun u=>z.1.1.X (s+u)) t := noCollisionTime_mono hf.1 ht
  exact canonical_extended_gap_equation hp hc z.2 (H z) hs hRange hN hf.2 hEvent' hNoise'

end IGBlueprint.Lib.N22_1
