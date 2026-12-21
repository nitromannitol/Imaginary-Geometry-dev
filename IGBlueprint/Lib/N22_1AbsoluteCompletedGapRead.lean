import IGBlueprint.Lib.N22_1AbsoluteExitFuture
import IGBlueprint.Lib.N22_1CanonicalExtendedGapEquation

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter gapPath

/-- All canonical completions retain the actual pre-exit angles. -/
theorem absolute_completed_gap_prefix {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath) :
    ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      canonicalExtendedGap p V z.1.1 (H z) t=z.1.1.X t ∧
      extendedDriver p (completedAbsoluteCenter p V z.1.1 z.2) (canonicalExtendedGap p V z.1.1 (H z)) t=z.1.1.U t := by
  letI := hJ.1
  have hPGood : ∀ᵐ z∂J.prod ν,z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) :=
    Measure.quasiMeasurePreserving_fst.ae hJ.2.1
  filter_upwards [hPGood] with z hz t ht
  exact canonical_extended_gap_prefix hp (continuous_stopped_plane hz.1 hz.2.1) z.2 (H z) ht

/-- The actual exit-future certificate and pre-exit integral
identify the entire continued gap at any earlier admissible cut. -/
theorem absolute_completed_gap_good {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath)
    (hNoise : ∀ z u,canonBM0 u (H z)=entranceFuture bilateralNoise ((planeContinuous z.1.1).exitTime V) u z.2)
    (hEvent : ∀ᵐ z∂J.prod ν,((planeContinuous z.1.1).X ((planeContinuous z.1.1).exitTime V),H z)
      ∈canonicalGapEvent p.q p.ρ p.μ)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hForce : ∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t) :
    ∀ᵐ z∂J.prod ν,GoodGap p.q p.ρ p.μ (canonicalExtendedGap p V z.1.1 (H z) s)
      (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
      (fun u=>canonicalExtendedGap p V z.1.1 (H z) (s+u)) := by
  letI := hJ.1
  have hPGood : ∀ᵐ z∂J.prod ν,z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) :=
    Measure.quasiMeasurePreserving_fst.ae hJ.2.1
  have hPS : ∀ᵐ z∂J.prod ν,s≤z.1.1.exitTime V := Measure.quasiMeasurePreserving_fst.ae hs
  have hPF : ∀ᵐ z∂J.prod ν,noCollisionTime (fun t=>z.1.1.X (s+t)) (z.1.1.exitTime V-s).toNNReal ∧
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
