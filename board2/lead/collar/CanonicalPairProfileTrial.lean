import IGBlueprint.Lib.N4_1ActiveStageMean
import IGBlueprint.Lib.N4_1ActualPairBoundary

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

/-- An active discrepancy read from a common reference profile; lost
points have zero discrepancy, including swallowed sets of positive area. -/
def canonicalLaunchDiscrepancy (q : ℝ) (A : Launch) (a : Stage) (s : ℝ≥0)
    (R : ℂ → ℝ) (ψ : ℂ → ℂ) (α : ℂ → ℝ) (z : ℂ) : ℝ :=
  if localCoord A.embed z∈fwdHull (fun r : ℝ => a.W r.toNNReal) s then 0
  else closedLaunchMean q A a s z-R (ψ (localCoord A.embed z))+
    chi q*(α (localCoord A.embed z)+A.arg z)

/-- Common reference values and calibrated lifts cancel identically on
the physical active set; the discrepancy is zero on the common lost set. -/
theorem canonical_pair_profile {N : Nest} {A B : Launch} (ha : A.valid N) (hb : B.valid N)
    {q : ℝ} {a b : Stage} {s t : ℝ≥0} {R : ℂ → ℝ} {ψ φ : ℂ → ℂ} {α β : ℂ → ℝ}
    (hchart : EqOn (ψ ∘ localCoord A.embed) (φ ∘ localCoord B.embed) (points N.outer.inside))
    (hlift : EqOn (fun z => α (localCoord A.embed z)+A.arg z)
      (fun z => β (localCoord B.embed z)+B.arg z) (points N.outer.inside))
    (hfill : ∀ z∈closure (points N.outer.inside),
       localCoord A.embed z∈fwdHull (fun r : ℝ => a.W r.toNNReal) s ↔
       localCoord B.embed z∈fwdHull (fun r : ℝ => b.W r.toNNReal) t) :
    let δ := fun z => canonicalLaunchDiscrepancy q A a s R ψ α z-
      canonicalLaunchDiscrepancy q B b t R φ β z
    (∀ z∈points N.outer.inside,localCoord A.embed z∈H\fwdHull (fun r : ℝ => a.W r.toNNReal) s →
      δ z=closedLaunchMean q A a s z-closedLaunchMean q B b t z) ∧
    (∀ z∈points N.outer.inside,localCoord A.embed z∈fwdHull (fun r : ℝ => a.W r.toNNReal) s →
      δ z=0) := by
  intro δ
  constructor
  · intro z hz hza
    have hzb : localCoord B.embed z∉fwdHull (fun r : ℝ => b.W r.toNNReal) t :=
      fun h => hza.2 ((hfill z (subset_closure hz)).2 h)
    have hc := hchart hz
    have hl : α (localCoord A.embed z)+A.arg z=β (localCoord B.embed z)+B.arg z := hlift hz
    change ψ (localCoord A.embed z)=φ (localCoord B.embed z) at hc
    unfold δ canonicalLaunchDiscrepancy
    rw [if_neg hza.2,if_neg hzb,hc,hl]
    ring
  · intro z hz hza
    have hzb := (hfill z (subset_closure hz)).1 hza
    unfold δ canonicalLaunchDiscrepancy
    rw [if_pos hza,if_pos hzb,sub_self]

/-- Express the same canonical discrepancy in the centered forward
coordinate. No boundary evaluation of the reference profile is used. -/
def canonicalCenteredDiscrepancy (q : ℝ) (A : Launch) (a : Stage) (s : ℝ≥0)
    (R : ℂ → ℝ) (ψ : ℂ → ℂ) (α : ℂ → ℝ) (y : ℂ) : ℝ :=
  let W := fun r : ℝ => a.W r.toNNReal
  let z := fwdMapInv W s y
  (a.reword A.word s).mean q y-chi q*(logDerivFwd W s z).im-R (ψ z)+chi q*α z

theorem canonical_centered_read {A : Launch} {q : ℝ} {a : Stage} {s : ℝ≥0}
    (haw : Continuous a.W) (ha0 : a.W 0=0) {R : ℂ → ℝ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} {z : ℂ}
    (hz : localCoord A.embed z∈H\fwdHull (fun r : ℝ => a.W r.toNNReal) s) :
    canonicalLaunchDiscrepancy q A a s R ψ α z =
      canonicalCenteredDiscrepancy q A a s R ψ α (fwdMap (fun r : ℝ => a.W r.toNNReal) s (localCoord A.embed z)) := by
  let W := fun r : ℝ => a.W r.toNNReal
  have hW : Continuous W := haw.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W] using ha0
  unfold canonicalLaunchDiscrepancy canonicalCenteredDiscrepancy closedLaunchMean
  rw [if_neg hz.2]
  dsimp only []
  have he := RS.fwdMapInv_fwdMap hW hW0 s.coe_nonneg hz
  change fwdMapInv (fun r : ℝ => a.W r.toNNReal) s (fwdMap (fun r : ℝ => a.W r.toNNReal) s (localCoord A.embed z))=localCoord A.embed z at he
  rw [he]
  ring

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.canonical_pair_profile
#print axioms IGBlueprint.Lib.N4_1.canonical_centered_read
