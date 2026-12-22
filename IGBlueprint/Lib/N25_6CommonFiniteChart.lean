import IGBlueprint.Lib.N25_6FiniteCrosscut

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA
open N4_6ReceiveCoord

/-- A pole can be chosen away from both marked boundary values using
three fixed rotations. -/
theorem rotation_avoids_two (p q : ℂ) :
    ∃ ω : ℂ,‖ω‖=1∧ω*p≠1∧ω*q≠1 := by
  by_cases h₀ : p=1∨q=1
  · rcases h₀ with hp|hq
    · by_cases h : -q=1
      · refine ⟨I,norm_I,?_,?_⟩
        · rw [hp,mul_one];exact fun h=>by simpa using congrArg Complex.re h
        · have hq' : q= -1 := by linear_combination -h
          rw [hq',mul_neg,mul_one];exact fun h=>by simpa using congrArg Complex.re h
      · exact ⟨-1,by simp,by rw [hp];norm_num,by simpa using h⟩
    · by_cases h : -p=1
      · refine ⟨I,norm_I,?_,?_⟩
        · have hp' : p= -1 := by linear_combination -h
          rw [hp',mul_neg,mul_one];exact fun h=>by simpa using congrArg Complex.re h
        · rw [hq,mul_one];exact fun h=>by simpa using congrArg Complex.re h
      · exact ⟨-1,by simp,by simpa using h,by rw [hq];norm_num⟩
  · exact ⟨1,norm_one,by simpa using (not_or.1 h₀).1,
      by simpa using (not_or.1 h₀).2⟩

/-- The finite coordinate and its actual inverse, with the pole
rotation fixed once for both endpoint collars. -/
theorem common_finite_chart {U : Set ℂ} (hU : IsOpen U) {ψ F : ℂ→ℂ}
    (hψ : SupercriticalConformalCovariance.IsConformalBijection ψ U (ball (0:ℂ) 1))
    (hFleft : ∀ z∈U,F (ψ z)=z) (hFmap : MapsTo F (ball (0:ℂ) 1) U)
    {ω : ℂ} (hω : ‖ω‖=1) :
    let P := fun z=>cayleyInv (ω*ψ z)
    let f := fun z=>F (ω⁻¹*cayley z)
    SupercriticalConformalCovariance.IsConformalBijection P U H∧SupercriticalConformalCovariance.IsConformalBijection f H U∧
      (∀ z∈U,f (P z)=z)∧(∀ z∈H,P (f z)=z) := by
  intro P f
  have hωn : ω≠0 := norm_ne_zero_iff.1 (by rw [hω];norm_num)
  have hP : SupercriticalConformalCovariance.IsConformalBijection P U H :=
    isConformalBijection_comp isConformalBijection_cayleyInv (disk_rotate hψ hω)
  have hleft : ∀ z∈U,f (P z)=z := by
    intro z hz
    have hn : ω*ψ z≠1 := by
      intro he
      have h:=congrArg norm he
      rw [norm_mul,hω,one_mul,norm_one] at h
      exact (mem_ball_zero_iff.1 (hψ.2.mapsTo hz)).ne h
    change F (ω⁻¹*cayley (cayleyInv (ω*ψ z)))=z
    rw [cayley_cayleyInv hn,←mul_assoc,inv_mul_cancel₀ hωn,one_mul,hFleft z hz]
  have hfMap : MapsTo f H U := by
    intro z hz
    apply hFmap
    rw [mem_ball_zero_iff,norm_mul,norm_inv,hω,inv_one,one_mul]
    exact mem_ball_zero_iff.1 (cayley_mem_ball hz)
  have he : EqOn f (Function.invFunOn P U) H := by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=hP.2.surjOn hz
    rw [hleft y hy,hP.2.injOn.leftInvOn_invFunOn hy]
  have hf' := isConformalBijection_invFunOn hU hP
  have hf : SupercriticalConformalCovariance.IsConformalBijection f H U :=
    ⟨hf'.1.congr he,hf'.2.congr he.symm⟩
  refine ⟨hP,hf,hleft,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩:=hP.2.surjOn hz
  rw [hleft y hy]

/-- Continuous protected endpoint limits in the disk chart become
continuous finite real endpoint limits in the common rotated chart. -/
theorem finite_endpoint_limits {γ : ℝ→ℂ} {ψ : ℂ→ℂ} {p q ω : ℂ}
    (hp : ‖p‖=1) (hq : ‖q‖=1) (hpq : p≠q)
    (hω : ‖ω‖=1) (hnp : ω*p≠1) (hnq : ω*q≠1)
    (h₀ : Tendsto (ψ∘γ) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 p))
    (h₁ : Tendsto (ψ∘γ) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 q)) :
    let a := cayleyInv (ω*p)
    let b := cayleyInv (ω*q)
    let P := fun z=>cayleyInv (ω*ψ z)
    a.im=0∧b.im=0∧a≠b∧
      Tendsto (P∘γ) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 a)∧
      Tendsto (P∘γ) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 b) := by
  intro a b P
  have ha : a.im=0 := by dsimp [a];rw [im_cayleyInv,norm_mul,hω,hp,one_mul];norm_num
  have hb : b.im=0 := by dsimp [b];rw [im_cayleyInv,norm_mul,hω,hq,one_mul];norm_num
  have hab : a≠b := by
    intro he
    have h:=congrArg cayley he
    change cayley (cayleyInv (ω*p))=cayley (cayleyInv (ω*q)) at h
    rw [cayley_cayleyInv hnp,cayley_cayleyInv hnq] at h
    exact hpq (mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hω];norm_num)) h)
  exact ⟨ha,hb,hab,
    (differentiableAt_cayleyInv hnp).continuousAt.tendsto.comp (tendsto_const_nhds.mul h₀),
    (differentiableAt_cayleyInv hnq).continuousAt.tendsto.comp (tendsto_const_nhds.mul h₁)⟩

end IGBlueprint.Lib.N25_6
