import IGBlueprint.Lib.N4_1MeanExpansion
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N4_1AmbientAffineRead
import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N15_1Markov

set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1
open N61_1 N15_1M

/-- The harmonic mean respects positive scaling of the entire ordered
force word. -/
theorem word_mean_wdil {c : ℝ} (hc : 0<c) {w : Word} (hw : w.ordered)
    (q : ℝ) {z : ℂ} (hz : z∈H) : (wdil c w).mean q ((c:ℂ)*z)=w.mean q z := by
  have hcz : (c:ℂ)*z∈H := by change 0<((c:ℂ)*z).im; rw [im_ofReal_mul]; exact mul_pos hc hz
  rw [mean_expansion _ _ (ordered_wdil hc hw) hcz,mean_expansion _ _ hw hz]
  have harg (x : ℝ) : arg ((c:ℂ)*z-(c*x:ℝ))=arg (z-x) := by
    rw [ofReal_mul,←mul_sub]
    exact arg_real_mul _ hc
  have hL : (∑ i,(wdil c w).ρL i * (arg ((c:ℂ)*z-(wdil c w).xL i)/π))=
      ∑ i,w.ρL i * (arg (z-w.xL i)/π) := by
    rw [xL_wdil,ρL_wdil,←Equiv.sum_comp (finCongr (length_left c w).symm)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [harg]
    rfl
  have hR : (∑ i,(wdil c w).ρR i * (1-arg ((c:ℂ)*z-(wdil c w).xR i)/π))=
      ∑ i,w.ρR i * (1-arg (z-w.xR i)/π) := by
    rw [xR_wdil,ρR_wdil,←Equiv.sum_comp (finCongr (length_right c w).symm)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [harg]
    rfl
  rw [hL,hR,arg_real_mul z hc]

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.word_mean_wdil
