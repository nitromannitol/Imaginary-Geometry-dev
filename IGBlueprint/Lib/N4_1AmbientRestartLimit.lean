import IGBlueprint.Lib.N4_1Vanish

/-! Convergence of the actual shared and remote jump differences and
of the normalized winding difference suffices for convergence of the
corrected restarted mean, without a prescribed rate. -/
set_option autoImplicit false
noncomputable section
open Filter Topology Complex QuantumZipper
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1

theorem ambient_corrected_restart_limit {ι : Type*} {L : Filter ι} (q : ℝ)
    (a b : Stage) (w v : Word) (t s : ι → ℝ≥0) (z y : ι → ℂ) (A B : ι → ℝ)
    (hactive : ∀ᶠ i in L, (a.reword w (t i)).ordered ∧ (b.reword v (s i)).ordered ∧ z i∈H ∧ y i∈H)
    (hdriver : Tendsto (fun i => arg (z i)-arg (y i)) L (𝓝 0))
    (hwind : Tendsto (fun i => A i-B i) L (𝓝 0))
    (hleft : Tendsto (fun i => (∑ j,w.ρL j*arg (z i-((a.toDrive.left w j (t i)-a.W (t i):ℝ):ℂ))) -
      (∑ j,v.ρL j*arg (y i-((b.toDrive.left v j (s i)-b.W (s i):ℝ):ℂ)))) L (𝓝 0))
    (hright : Tendsto (fun i => (∑ j,w.ρR j*(π-arg (z i-((a.toDrive.right w j (t i)-a.W (t i):ℝ):ℂ)))) -
      (∑ j,v.ρR j*(π-arg (y i-((b.toDrive.right v j (s i)-b.W (s i):ℝ):ℂ))))) L (𝓝 0)) :
    Tendsto (fun i => ((a.reword w (t i)).mean q (z i)-chi q*A i)-
      ((b.reword v (s i)).mean q (y i)-chi q*B i)) L (𝓝 0) := by
  have hc := (((hdriver.abs.const_mul 2).add hleft.abs).add hright.abs).const_mul |lam q/π|
  have hb := hc.add (hwind.abs.const_mul |chi q|)
  simp only [abs_zero,mul_zero,add_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hactive] with i hi
  obtain ⟨hw,hv,hz,hy⟩ := hi
  rw [Real.norm_eq_abs,sub_sub_sub_comm,←mul_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← restart_left_sum a w (t i) (z i),← restart_left_sum b v (s i) (y i),
      ← restart_right_sum a w (t i) (z i),← restart_right_sum b v (s i) (y i)]
    exact difference_of_means hw hv hz hy q le_rfl le_rfl le_rfl
  · rw [abs_mul]

end IGBlueprint.Lib.N4_1
