import IGBlueprint.Lib.N3_2CombinedRetargetClock

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N3_2

/-- The composed target-normalized complex flow has the same
capacity speed as the retargeted real marks. This algebra applies
to every surviving interior point of the actual frozen hull chart. -/
theorem combined_complex_velocity {A O α J : ℝ} {Z : ℂ}
    (hAO : A ≠ O) (hZ : Z ≠ (A : ℂ)) (hO : Z ≠ (O : ℂ)) (hα : α ≠ 0) :
    let H : ℂ := (α : ℂ)/((O:ℂ)-A)
    let M : ℂ := (α : ℂ)/((O:ℂ)-Z)
    let v : ℂ := ((α:ℂ)*J/((O:ℂ)-A)^2)^2
    -2*(α:ℂ)*J^2/((O:ℂ)-A)^3+
      (-2*(α:ℂ)*J^2/((O:ℂ)-A)^2)/((O:ℂ)-Z)-
      (α:ℂ)*(2*(J:ℂ)^2/((O:ℂ)-A)-2*(J:ℂ)^2/(Z-A))/((O:ℂ)-Z)^2 =
      2*v/(M-H) := by
  intro H M v
  have hOA : (O:ℂ)-(A:ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hAO.symm)
  have hOZ : (O:ℂ)-Z ≠ 0 := sub_ne_zero.2 hO.symm
  have hZA : Z-(A:ℂ) ≠ 0 := sub_ne_zero.2 hZ
  have hαc : (α:ℂ) ≠ 0 := by exact_mod_cast hα
  have hMH : M-H=(α:ℂ)*(Z-A)/(((O:ℂ)-Z)*((O:ℂ)-A)) := by
    dsimp [M,H]
    field_simp [hOA,hOZ]
    ring
  rw [hMH]
  dsimp [v]
  field_simp [hOA,hOZ,hZA,hαc]
  ring

/-- The normalization maps upper-half-plane points into the upper
half-plane, so the moving pole and driver cannot be encountered
while the original point survives. -/
theorem combined_retarget_im {α β O : ℝ} {Z : ℂ} (hα : 0<α) (hZ : 0<Z.im) :
    0<((β:ℂ)+(α:ℂ)/((O:ℂ)-Z)).im := by
  have hn : 0<normSq ((O:ℂ)-Z) := normSq_pos.2 (by
    intro h; have hi := congrArg Complex.im h; simp at hi; linarith)
  simp only [add_im,ofReal_im,zero_add,div_im,ofReal_re,sub_im,zero_sub]
  exact div_pos (by nlinarith) hn

end IGBlueprint.Lib.N3_2
