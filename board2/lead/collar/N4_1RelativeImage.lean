import InteractingSLE.Spec.Sec7.R5LfReflect

/-! The open mapping theorem in the interior and Schwarz reflection
on a real contact give relative half-plane neighborhoods in the
image of a compact buffered chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem relative_image_halfball {K : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f K)
    (hi : InjOn f K) (hH : MapsTo f (K∩H) H)
    (hR : ∀ z∈K, z.im=0 → (f z).im=0)
    {x : ℂ} (hx : x∈Hbar) {r : ℝ} (hr : 0<r)
    (hK : ball x r ∩ Hbar⊆K) (hd : DifferentiableOn ℂ f (ball x r ∩ H)) :
    ∃ ε>0, ball (f x) ε ∩ H⊆f '' K := by
  have hx' : 0≤x.im := hx
  rcases hx'.eq_or_lt with he|he
  · have hxreal : x=((x.re:ℝ):ℂ) := Complex.ext rfl (by simpa using he.symm)
    rw [hxreal] at hK hd ⊢
    let U := ball (x.re:ℂ) r
    have hsub : H∩U⊆K := fun z hz => hK ⟨hz.2,QuantumZipper.H_subset_Hbar hz.1⟩
    obtain ⟨ε,hε,hball⟩ := Sec7.R5Lift.exists_halfBall_subset_image_of_reflect hr
      (hd.mono (by intro z hz; exact ⟨hz.2,hz.1⟩))
      (hc.mono (by intro z hz; exact hK ⟨hz.2,hz.1⟩))
      (fun z hz h => hR z (hK ⟨hz,show 0≤z.im by rw [h]⟩) h)
      (fun z hz => hH ⟨hsub hz,hz.1⟩) (hi.mono hsub)
    exact ⟨ε,hε,fun z hz => image_mono hsub (hball ⟨hz.2,hz.1⟩)⟩
  · have hB : IsOpen (ball x r∩H) := isOpen_ball.inter isOpen_H
    have hsub : ball x r∩H⊆K := fun z hz => hK ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
    have ho := QuantumZipper.CA.isOpen_image_of_injOn' hB hd (hi.mono hsub)
    have hmem : f x∈f '' (ball x r∩H) := ⟨x,⟨mem_ball_self hr,he⟩,rfl⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 ho _ hmem
    exact ⟨ε,hε,fun z hz => image_mono hsub (hball hz.1)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.relative_image_halfball
