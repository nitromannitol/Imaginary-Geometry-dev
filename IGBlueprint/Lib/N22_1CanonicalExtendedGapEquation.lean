import IGBlueprint.Lib.N22_1CanonicalExtendedGap
import IGBlueprint.Lib.N22_1CompletedGapEquation
import IGBlueprint.Lib.N22_1CompletedCenterRead

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer QuantumZipper.RS

attribute [local irreducible] gapPath canonicalGapVersion

/-- The canonical continuation retains exactly both actual pre-exit
angles, in terms of the one completed absolute center. -/
theorem canonical_extended_gap_prefix {p : Seed} (hp : p.good) {V : Window} {e : PlaneRay}
    (he : e∈planeCont) (w : CPath×CPath) (v : CPath) {t : ℝ} (ht : t≤e.exitTime V) :
    canonicalExtendedGap p V e v t=e.X t ∧
      extendedDriver p (completedAbsoluteCenter p V e w) (canonicalExtendedGap p V e v) t=e.U t := by
  have h := extended_angles_prefix p hp e (e.exitTime V) (fun u=>bilateralNoise u w)
    (canonicalGapVersion p.q p.ρ p.μ (e.X (e.exitTime V),v)) ht
  have hC : completedAbsoluteCenter p V e w=extendedCenter p e (e.exitTime V) (fun u=>bilateralNoise u w) := by
    funext u
    simp only [completedAbsoluteCenter,planeContinuous,if_pos he]
  have hX : canonicalExtendedGap p V e v=extendedGap e (e.exitTime V)
      (canonicalGapVersion p.q p.ρ p.μ (e.X (e.exitTime V),v)) := by
    funext u
    simp only [canonicalExtendedGap,planeContinuous,if_pos he]
  rw [hC,hX]
  exact ⟨h.2,h.1⟩

/-- The actual force integral and the canonical future certificate
give the full absolute gap equation from any earlier valid cut. -/
theorem canonical_extended_gap_equation {p : Seed} (hp : p.good) {V : Window} {e : PlaneRay}
    (he : e∈planeCont) (w : CPath×CPath) (v : CPath) {s : ℝ} (hs : s≤e.exitTime V)
    (hRange : ∀ t≤e.exitTime V,e.X t∈Icc 0 (2*π))
    (hn : ∀ t : ℝ≥0,t≤(e.exitTime V-s).toNNReal→noCollisionTime (fun u=>e.X (s+u)) t)
    (hForce : ∀ t : ℝ≥0,t≤(e.exitTime V-s).toNNReal→e.V (s+t)-e.V s=cotInt (fun u=>e.X (s+u)) t)
    (hEvent : (e.X (e.exitTime V),v)∈canonicalGapEvent p.q p.ρ p.μ)
    (hNoise : ∀ u : ℝ≥0,canonBM0 u v=entranceFuture bilateralNoise (e.exitTime V) u w) :
    GoodGap p.q p.ρ p.μ (canonicalExtendedGap p V e v s)
      (fun u=>completedAbsoluteCenter p V e w (s+u)-completedAbsoluteCenter p V e w s)
      (fun u=>canonicalExtendedGap p V e v (s+u)) := by
  have hG := goodGap_of_canonicalGapEvent hp.2 hEvent
  have hEq : (fun u=>canonBM0 u v)=fun u : ℝ≥0=>bilateralNoise (e.exitTime V+u) w-bilateralNoise (e.exitTime V) w := funext hNoise
  have hG' : GoodGap p.q p.ρ p.μ (e.X (e.exitTime V))
      (fun u : ℝ≥0=>bilateralNoise (e.exitTime V+u) w-bilateralNoise (e.exitTime V) w)
      (canonicalGapVersion p.q p.ρ p.μ (e.X (e.exitTime V),v)) := by
    rw [canonicalGapVersion,if_pos hEvent,←hEq]
    exact hG
  have h := completed_gap_equation hp hs he.1.1 he.2 hRange hn hForce (continuous_bilateralNoise w) hG'
  have h0 := (canonical_extended_gap_prefix hp he w v hs).1
  rw [h0]
  simpa only [canonicalExtendedGap,completedAbsoluteCenter,planeContinuous,if_pos he] using h

end IGBlueprint.Lib.N22_1
