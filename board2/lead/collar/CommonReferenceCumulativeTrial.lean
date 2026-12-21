import IGBlueprint.Lib.N4_1AmbientReferenceActiveRead
import IGBlueprint.Lib.N6_1Side
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N4_1MeanExpansion

set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N4_1
open N6_1

/-- Equal cumulative force weights identify all finite weighted
functions of the original marks on either side, even at duplicate marks. -/
theorem common_weighted_mark_sums {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (hc : ∀ s r, w.cum s r=v.cum s r) (f g : ℝ → ℝ) :
    (∑ i,w.ρL i*f (w.xL i))=(∑ i,v.ρL i*f (v.xL i)) ∧
    (∑ i,w.ρR i*g (w.xR i))=(∑ i,v.ρR i*g (v.xR i)) := by
  have hsum {l₁ l₂ : Marks} (h₁ : ∀ p∈l₁,0≤p.1) (h₂ : ∀ p∈l₂,0≤p.1)
      (he : ∀ y,ccum l₁ y=ccum l₂ y) (F : ℝ → ℝ) : msum l₁ F=msum l₂ F := by
    exact msum_eq_of_cum (S:=(∅:Finset Unit)) (α:=fun _=>0) (β:=fun _=>0)
      h₁ h₂ (by simp) (by simp) (he 0) (fun y _ _ => he y) (ψ:=F) (by simp)
  have hlw : ∀ p∈negM w.left,0≤p.1 := fun p hp => neg_nonpos.mp
    (show -p.1≤0 from N14_1.left_nonpos hw (mem_negM hp))
  have hlv : ∀ p∈negM v.left,0≤p.1 := fun p hp => neg_nonpos.mp
    (show -p.1≤0 from N14_1.left_nonpos hv (mem_negM hp))
  have hrw : ∀ p∈w.right,0≤p.1 := fun _ => N14_1.right_nonneg hw
  have hrv : ∀ p∈v.right,0≤p.1 := fun _ => N14_1.right_nonneg hv
  have hl : ∀ y,ccum (negM w.left) y=ccum (negM v.left) y := by
    intro y
    rw [ccum_negM,ccum_negM]
    exact hc .left y
  have hr : ∀ y,ccum w.right y=ccum v.right y := fun y => hc .right y
  have h := hsum hlw hlv hl (fun x => f (-x))
  simp only [msum_negM,neg_neg] at h
  exact ⟨h,hsum hrw hrv hr g⟩

/-- The Borel restarted reference profile depends only on the common
normalized driver's record and the cumulative weights. -/
theorem common_reference_active_mean {Y : Type} (q : ℝ) {w v : Word}
    (hw : w.ordered) (hv : v.ordered) (hc : ∀ s r, w.cum s r=v.cum s r)
    (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) :
    ambientReferenceActiveMean q w R d z=ambientReferenceActiveMean q v R d z := by
  let W := (R d).2
  let T := (R d).1.toNNReal
  let f := ambientLiveForward (fun t (_ : Unit) => W t) () z T
  have ⟨hL,hR⟩ := common_weighted_mark_sums hw hv hc
    (fun x => arg (f-(min 0 (recordLeft x W T-W T):ℝ))/π)
    (fun x => 1-arg (f-(max 0 (recordRight x W T-W T):ℝ))/π)
  unfold ambientReferenceActiveMean ambientActiveMean
  dsimp only []
  change (if 0<f.im then lam q*(1-2*(arg f/π) -
      (∑ i,w.ρL i*(arg (f-(min 0 (recordLeft (w.xL i) W T-W T):ℝ))/π))+
      (∑ i,w.ρR i*(1-arg (f-(max 0 (recordRight (w.xR i) W T-W T):ℝ))/π)))-
      chi q*(ambientLiveLog (fun t (_ : Unit) => W t) (fun _=>T) () z).im else 0) = _
  rw [hL,hR]

/-- The same cumulative identity gives equality of the initial
harmonic reference mean at every point of the upper half-plane. -/
theorem common_reference_initial_mean {q : ℝ} {w v : Word}
    (hw : w.ordered) (hv : v.ordered) (hc : ∀ s r,w.cum s r=v.cum s r)
    {z : ℂ} (hz : z∈H) : w.mean q z=v.mean q z := by
  obtain ⟨hL,hR⟩ := common_weighted_mark_sums hw hv hc
    (fun x => arg (z-x)/π) (fun x => 1-arg (z-x)/π)
  rw [mean_expansion w q hw hz,mean_expansion v q hv hz,hL,hR]

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.common_weighted_mark_sums
#print axioms IGBlueprint.Lib.N4_1.common_reference_active_mean
#print axioms IGBlueprint.Lib.N4_1.common_reference_initial_mean
