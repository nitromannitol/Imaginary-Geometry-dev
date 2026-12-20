import IGBlueprint.Lib.N4_1MeanExpansion
import IGBlueprint.Lib.N15_1Markov

/-! Index restarted means by the original force labels. -/
set_option autoImplicit false
noncomputable section
open Complex QuantumZipper
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1
open N15_1M

variable (a : Stage) (w : Word) (t : ℝ≥0) (z : ℂ)

theorem restart_left_sum :
    (∑ i, (a.reword w t).ρL i * arg (z-(a.reword w t).xL i)) =
      ∑ i, w.ρL i * arg (z-((a.toDrive.left w i t - a.W t : ℝ) : ℂ)) := by
  simp_rw [xL_rw,ρL_rw]
  exact Fin.sum_congr' (fun i => w.ρL i * arg (z-((a.toDrive.left w i t - a.W t : ℝ) : ℂ)))
    length_left_rw

theorem restart_right_sum :
    (∑ i, (a.reword w t).ρR i * (π-arg (z-(a.reword w t).xR i))) =
      ∑ i, w.ρR i * (π-arg (z-((a.toDrive.right w i t - a.W t : ℝ) : ℂ))) := by
  simp_rw [xR_rw,ρR_rw]
  exact Fin.sum_congr' (fun i => w.ρR i * (π-arg (z-((a.toDrive.right w i t - a.W t : ℝ) : ℂ))))
    length_right_rw

variable {a w t z} {b : Stage} {v : Word} {s : ℝ≥0} {y : ℂ}

theorem difference_of_restarts (q : ℝ) {C L R : ℝ}
    (hw : (a.reword w t).ordered) (hv : (b.reword v s).ordered)
    (hz : z ∈ H) (hy : y ∈ H)
    (hL : |(∑ i, w.ρL i * arg (z-((a.toDrive.left w i t - a.W t : ℝ) : ℂ))) -
      (∑ i, v.ρL i * arg (y-((b.toDrive.left v i s - b.W s : ℝ) : ℂ)))| ≤ L * z.im)
    (hR : |(∑ i, w.ρR i * (π-arg (z-((a.toDrive.right w i t - a.W t : ℝ) : ℂ)))) -
      (∑ i, v.ρR i * (π-arg (y-((b.toDrive.right v i s - b.W s : ℝ) : ℂ))))| ≤ R * z.im)
    (hd : |arg z - arg y| ≤ C * z.im) :
    |(a.reword w t).mean q z - (b.reword v s).mean q y| ≤
      (|lam q / π| * (2*C + L + R)) * z.im := by
  rw [← restart_left_sum,← restart_left_sum] at hL
  rw [← restart_right_sum,← restart_right_sum] at hR
  convert difference_of_means hw hv hz hy q hL hR hd using 1
  ring

end IGBlueprint.Lib.N4_1
