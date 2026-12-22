import IGBlueprint.Lib.N25_6SlitTubeReflection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA SupercriticalConformalCovariance
open scoped ComplexConjugate

/-- The reflected inverse disk coordinate at a protected analytic
collar actually takes nearby interior points back to that collar.
This also supplies the extension at the marked prime end. -/
theorem disk_collar_inverse {U : Set ℂ} {ψ F J P G : ℂ→ℂ} {r : ℝ}
    (hr : 0<r) (hψ : IsConformalBijection ψ U (ball (0:ℂ) 1))
    (hFleft : ∀ z∈U,F (ψ z)=z) (hFmap : MapsTo F (ball (0:ℂ) 1) U)
    (hJ : DifferentiableOn ℂ J (ball 0 r)) (hJi : InjOn J (ball 0 r))
    (hJmap : MapsTo J (ball 0 r∩H) U)
    (hPleft : ∀ z∈ball 0 r∩H,P (J z)=z) (hJP : ∀ z∈U,J (P z)=z)
    (hG : DifferentiableOn ℂ G (ball 0 r))
    (hGe : EqOn G (ψ∘J) (ball 0 r∩H))
    (hGr : ∀ z∈ball 0 r,z.im=0→‖G z‖=1) :
    let β := -conj (G 0)
    ∃ ε>0,∃ V : ℂ→ℂ,DifferentiableOn ℂ V (ball 0 ε)∧V 0=0∧
      MapsTo V (ball 0 ε) (ball 0 r)∧
      MapsTo V (ball 0 ε∩H) (ball 0 r∩H)∧
      (∀ z∈ball 0 ε,z.im=0→(V z).im=0)∧
      (∀ z∈ball 0 ε∩H,J (V z)=F (β⁻¹*cayley z)) := by
  intro β
  have hG0 := hGr 0 (mem_ball_self hr) (by simp)
  have hβ : ‖β‖=1 := by simp [β,hG0]
  have hβne : β≠0 := norm_ne_zero_iff.1 (by rw [hβ];norm_num)
  have hβ0 : β*G 0= -1 := by
    change -conj (G 0)*G 0= -1
    rw [neg_mul,mul_comm (conj (G 0)) (G 0),mul_conj',hG0]
    norm_num
  have hβc : ContinuousAt (fun z=>β*G z) 0 :=
    continuousAt_const.mul ((hG.continuousOn.continuousAt (ball_mem_nhds _ hr)))
  obtain ⟨ε₀,hε₀,hε₀n⟩ := Metric.eventually_nhds_iff.1
    (hβc.tendsto.eventually ((isOpen_ne (x:=(1:ℂ))).mem_nhds (by rw [hβ0];norm_num)))
  let r' := min ε₀ r/2
  have hr' : 0<r' := half_pos (lt_min hε₀ hr)
  have hsub : ball (0:ℂ) r'⊆ball 0 r := ball_subset_ball (by dsimp [r'];linarith [min_le_right ε₀ r])
  have hN : ∀ z∈ball (0:ℂ) r',β*G z≠1 := fun z hz=>
    hε₀n (ball_subset_ball (by dsimp [r'];linarith [min_le_left ε₀ r]) hz)
  let T (z : ℂ) := cayleyInv (β*G z)
  let I (z : ℂ) := P (F (β⁻¹*cayley z))
  have hTd : DifferentiableOn ℂ T (ball 0 r') := fun z hz=>
    (DifferentiableAt.comp (g:=cayleyInv) (f:=fun y=>β*G y) z (differentiableAt_cayleyInv (hN z hz))
      ((hG.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).const_mul β)).differentiableWithinAt
  have hT0 : T 0=0 := by simp [T,hβ0,cayleyInv]
  have hTr : ∀ z∈ball (0:ℂ) r',z.im=0→(T z).im=0 := by
    intro z hz hzi
    have hnorm : ‖β*G z‖=1 := by rw [norm_mul,hβ,hGr z (hsub hz) hzi,mul_one]
    change (cayleyInv (β*G z)).im=0
    rw [im_cayleyInv,hnorm];norm_num
  have hTm : MapsTo T (ball 0 r'∩H) H := by
    intro z hz
    change cayleyInv (β*G z)∈H
    apply cayleyInv_mem_H
    rw [mem_ball_zero_iff,norm_mul,hβ,one_mul,hGe ⟨hsub hz.1,hz.2⟩]
    exact mem_ball_zero_iff.1 (hψ.2.mapsTo (hJmap ⟨hsub hz.1,hz.2⟩))
  have hTi : InjOn T (ball 0 r'∩H) := by
    intro z hz w hw he
    have h := congrArg cayley he
    change cayley (cayleyInv (β*G z))=cayley (cayleyInv (β*G w)) at h
    rw [cayley_cayleyInv (hN z hz.1),cayley_cayleyInv (hN w hw.1),
      hGe ⟨hsub hz.1,hz.2⟩,hGe ⟨hsub hw.1,hw.2⟩] at h
    exact hJi (hsub hz.1) (hsub hw.1)
      (hψ.2.injOn (hJmap ⟨hsub hz.1,hz.2⟩) (hJmap ⟨hsub hw.1,hw.2⟩) (mul_left_cancel₀ hβne h))
  have hIT : ∀ z∈ball (0:ℂ) r'∩H,I (T z)=z := by
    intro z hz
    change P (F (β⁻¹*cayley (cayleyInv (β*G z))))=z
    rw [cayley_cayleyInv (hN z hz.1),←mul_assoc,inv_mul_cancel₀ hβne,one_mul,hGe ⟨hsub hz.1,hz.2⟩]
    change P (F (ψ (J z)))=z
    rw [hFleft (J z) (hJmap ⟨hsub hz.1,hz.2⟩)]
    exact hPleft z ⟨hsub hz.1,hz.2⟩

  obtain ⟨ε,hε,V,hVd,hV0,hVI,hVr,hVm⟩ := N4_6ReflectedInverse.reflected_inverse (x:=0)
    hr' (by simpa using hTd) (by simpa using hTr) (by simpa using hTm)
    (by simpa using hTi) (by simpa using hIT)
  simp only [Complex.ofReal_zero,hT0] at hVd hV0 hVI hVr hVm
  have hVc := hVd.continuousOn.continuousAt (ball_mem_nhds (0:ℂ) hε)
  obtain ⟨δ,hδ,hδV⟩ := Metric.eventually_nhds_iff.1
    (hVc.eventually (by rw [hV0];exact ball_mem_nhds _ hr))
  let ε' := min δ ε/2
  have hε' : 0<ε' := half_pos (lt_min hδ hε)
  have hsub' : ball (0:ℂ) ε'⊆ball 0 ε := ball_subset_ball (by dsimp [ε'];linarith [min_le_right δ ε])
  have hsubδ : ball (0:ℂ) ε'⊆ball 0 δ := ball_subset_ball (by dsimp [ε'];linarith [min_le_left δ ε])
  refine ⟨ε',hε',V,hVd.mono hsub',hV0,fun z hz=>hδV (hsubδ hz),
    fun z hz=>⟨hsub (hVm ⟨hsub' hz.1,hz.2⟩).1,(hVm ⟨hsub' hz.1,hz.2⟩).2⟩,
    fun z hz=>hVr z (hsub' hz),?_⟩
  intro z hz
  rw [hVI ⟨hsub' hz.1,hz.2⟩]
  apply hJP
  apply hFmap
  rw [mem_ball_zero_iff,norm_mul,norm_inv,hβ,inv_one,one_mul]
  exact mem_ball_zero_iff.1 (cayley_mem_ball hz.2)

end IGBlueprint.Lib.N25_6
