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
  refine ⟨X,fun t=>(measurable_canonicalExtendedGap p hp V t).comp (measurable_fst.fst.prodMk hH),
    fun z=>continuous_canonicalExtendedGap p hp V z.1.1 (H z),?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ.2.1] with z hz t ht
    exact canonical_extended_gap_prefix hp (continuous_stopped_plane hz.1 hz.2.1) z.2 (H z) ht
  · intro s hs hForce
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ.2.1,Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_fst.ae hForce,hEvent] with z hz hs hf he
    have hc := continuous_stopped_plane hz.1 hz.2.1
    have hEvent' : (z.1.1.X (z.1.1.exitTime V),H z)∈canonicalGapEvent p.q p.ρ p.μ := by
      simpa only [planeContinuous,if_pos hc] using he
    have hNoise' (u : ℝ≥0) : canonBM0 u (H z)=entranceFuture bilateralNoise (z.1.1.exitTime V) u z.2 := by
      simpa only [planeContinuous,if_pos hc] using hNoise z u
    exact canonical_extended_gap_equation hp hc z.2 (H z) hs
      (fun t ht=>by simpa [fullTurn] using (hz.2.1.1.2.2.2 t ht).1)
      (fun t ht=>noCollisionTime_mono hf.1 ht) hf.2 hEvent' hNoise'

end IGBlueprint.Lib.N22_1
