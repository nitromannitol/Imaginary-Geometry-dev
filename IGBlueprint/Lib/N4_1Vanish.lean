import IGBlueprint.Lib.N4_1RestartMeans

/-! The corrected mean vanishes at loss. Uniform estimates on each
weighted bank are enough even when no individual label has a limit. -/
set_option autoImplicit false
noncomputable section
open Filter Topology Complex QuantumZipper
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1

theorem corrected_restart_bound {a b : Stage} {w v : Word} {t s : ℝ≥0} {z y : ℂ}
    (q : ℝ) {A B L R C F : ℝ}
    (hm : |(a.reword w t).mean q z - (b.reword v s).mean q y| ≤
      (|lam q / π| * (2*C + L + R)) * z.im)
    (ha : |A - B| ≤ F * z.im) :
    |((a.reword w t).mean q z - chi q * A) - ((b.reword v s).mean q y - chi q * B)| ≤
      (|lam q / π| * (2*C + L + R) + |chi q| * F) * z.im := by
  rw [sub_sub_sub_comm,← mul_sub,add_mul,mul_assoc |chi q|]
  refine (abs_sub _ _).trans (add_le_add hm ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem corrected_restart_tendsto {ι : Type*} {l : Filter ι} (q : ℝ)
    (a b : Stage) (w v : Word) (t s : ι → ℝ≥0) (z y : ι → ℂ) (A B : ι → ℝ)
    {C L R F : ℝ} (hlim : Tendsto (fun i => (z i).im) l (𝓝 0))
    (h : ∀ᶠ i in l, (a.reword w (t i)).ordered ∧ (b.reword v (s i)).ordered ∧
      z i ∈ H ∧ y i ∈ H ∧ |arg (z i) - arg (y i)| ≤ C * (z i).im ∧
      |A i - B i| ≤ F * (z i).im ∧
      |(∑ j, w.ρL j * arg (z i-((a.toDrive.left w j (t i) - a.W (t i) : ℝ) : ℂ))) -
        (∑ j, v.ρL j * arg (y i-((b.toDrive.left v j (s i) - b.W (s i) : ℝ) : ℂ)))| ≤ L * (z i).im ∧
      |(∑ j, w.ρR j * (π-arg (z i-((a.toDrive.right w j (t i) - a.W (t i) : ℝ) : ℂ)))) -
        (∑ j, v.ρR j * (π-arg (y i-((b.toDrive.right v j (s i) - b.W (s i) : ℝ) : ℂ))))| ≤ R * (z i).im) :
    Tendsto (fun i => ((a.reword w (t i)).mean q (z i) - chi q * A i) -
      ((b.reword v (s i)).mean q (y i) - chi q * B i)) l (𝓝 0) := by
  have hb := hlim.const_mul (|lam q / π| * (2*C + L + R) + |chi q| * F)
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [h] with i hi
  obtain ⟨hw,hv,hz,hy,hd,ha,hL,hR⟩ := hi
  rw [Real.norm_eq_abs]
  exact corrected_restart_bound q (difference_of_restarts q hw hv hz hy hL hR hd) ha

end IGBlueprint.Lib.N4_1
