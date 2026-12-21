import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N59_2

/-- The Jacobian-pushed test is represented by the inverse chart on
any open local inverse neighborhood. -/
theorem local_push_formula {U V : Window} {F G : ℂ→ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hF : DifferentiableOn ℂ F O) (hG : DifferentiableOn ℂ G (points V))
    (hFG : ∀ z∈points V,F (G z)=z)
    (hGF : ∀ w∈O,F w∈points V → G (F w)=w)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆G '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V → P φ (G z)*‖deriv G z‖^2=φ z)
    (φ : Test V) {w : ℂ} (hw : w∈O) : P φ w=φ (F w)*‖deriv F w‖^2 := by
  by_cases hz : F w∈points V
  · have hp := hPj φ (F w) hz
    rw [hGF w hw hz] at hp
    have hFd := (hF w hw).differentiableAt (hO.mem_nhds hw)
    have hnear := hFd.continuousAt.eventually_mem (V.isOpen.mem_nhds hz)
    have he : G ∘ F =ᶠ[𝓝 w] id := ((hO.eventually_mem hw).and hnear).mono fun z hz => hGF z hz.1 hz.2
    have hderG := (hG _ hz).differentiableAt (V.isOpen.mem_nhds hz)
    have hj := ((hderG.hasDerivAt.comp w hFd.hasDerivAt).congr_of_eventuallyEq he.symm).deriv
    have hmul : deriv G (F w)*deriv F w=1 := by rw [←hj]; exact (hasDerivAt_id w).deriv
    have hn := congrArg (fun z : ℂ => ‖z‖^2) hmul
    rw [norm_mul,mul_pow,norm_one,one_pow] at hn
    calc
      P φ w = P φ w*(‖deriv G (F w)‖^2*‖deriv F w‖^2) := by rw [hn,mul_one]
      _ = _ := by rw [←mul_assoc,hp]
  · have hφ : φ (F w)=0 := image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
    have hP : P φ w=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      obtain ⟨z,hz',he⟩ := hPs φ h
      exact hz (by rw [←he,hFG z hz']; exact hz')
    rw [hφ,hP,zero_mul]

end IGBlueprint.Lib.N59_2
