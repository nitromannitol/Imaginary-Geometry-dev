import IGBlueprint.Lib.N25_6DistinctCollars
import IGBlueprint.Lib.N4_6AdjustedAccess
import SupercriticalConformalCovariance.Frozen.IsConformalBijection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA
open N4_6ReceiveCoord

/-- One common finite upper half-plane coordinate admits a holomorphic
inverse in each protected endpoint collar, with the local inverse
agreeing literally with the global inverse on the upper portion. -/
theorem finite_disk_collar {U : Set ℂ} {ψ F J P G : ℂ→ℂ} {r : ℝ}
    (hr : 0<r) (hψ : SupercriticalConformalCovariance.IsConformalBijection ψ U (ball (0:ℂ) 1))
    (hFleft : ∀ z∈U,F (ψ z)=z) (hFmap : MapsTo F (ball (0:ℂ) 1) U)
    (hJ : DifferentiableOn ℂ J (ball 0 r)) (hJi : InjOn J (ball 0 r))
    (hJmap : MapsTo J (ball 0 r∩H) U)
    (hJbd : ∀ z∈ball 0 r,z.im=0→J z∉U)
    (hPleft : ∀ z∈ball 0 r∩H,P (J z)=z) (hJP : ∀ z∈U,J (P z)=z)
    (hG : DifferentiableOn ℂ G (ball 0 r))
    (hGe : EqOn G (ψ∘J) (ball 0 r∩H))
    (hGr : ∀ z∈ball 0 r,z.im=0→‖G z‖=1)
    {ω : ℂ} (hω : ‖ω‖=1) (hpole : ω*G 0≠1) :
    let a := cayleyInv (ω*G 0)
    let f := fun w=>F (ω⁻¹*cayley w)
    ∃ ε>0,∃ K : ℂ→ℂ,DifferentiableOn ℂ K (ball a ε)∧K a=J 0∧
      MapsTo K (ball a ε) (J '' ball 0 r)∧InjOn K (ball a ε)∧
      EqOn K f (ball a ε∩H)∧
      (∀ z∈ball a ε,z.im=0→K z∉U) := by
  intro a f
  have hωn : ω≠0 := norm_ne_zero_iff.1 (by rw [hω];norm_num)
  have hGmap : MapsTo G (ball 0 r∩H) (ball 0 1) := by
    intro z hz
    rw [hGe hz]
    exact hψ.2.mapsTo (hJmap hz)
  have hGi : InjOn G (ball 0 r∩H) := by
    intro z hz w hw he
    rw [hGe hz,hGe hw] at he
    exact hJi hz.1 hw.1 (hψ.2.injOn (hJmap hz) (hJmap hw) he)
  obtain ⟨δ,hδ,hδr,hTd,hTr,hTm,hTi⟩ :=
    N4_6AdjustedAccess.adjusted_access hr hG hGr hGmap hGi
      (β:=1) (γ:=ω) (by simp) hω (by simpa using hpole)
  let T := fun z=>cayleyInv (ω*G z)
  have hC : (cayleyInv (-ω)).im=0 := by rw [im_cayleyInv,norm_neg,hω];norm_num
  have hEq : T=fun z=>receiveCoord 1 ω G z+cayleyInv (-ω) := by
    funext z; simp [T,receiveCoord]
  have hTd' : DifferentiableOn ℂ T (ball 0 δ) := by rw [hEq];exact hTd.add_const _
  have hTr' : ∀ z∈ball (0:ℂ) δ,z.im=0→(T z).im=0 := by
    intro z hz hzr;rw [hEq,add_im,hTr z hz hzr,hC,add_zero]
  have hTm' : MapsTo T (ball 0 δ∩H) H := by
    intro z hz;have h:=hTm hz;change 0<(T z).im;rw [hEq,add_im,hC,add_zero];exact h
  have hTi' : InjOn T (ball 0 δ∩H) := by
    intro z hz w hw he;rw [hEq] at he;exact hTi hz hw (add_right_cancel he)
  have hSub : ball (0:ℂ) δ⊆ball 0 r := ball_subset_ball hδr
  have hI : ∀ z∈ball (0:ℂ) δ∩H,(P∘f) (T z)=z := by
    intro z hz
    have hGnorm := mem_ball_zero_iff.1 (hGmap ⟨hSub hz.1,hz.2⟩)
    have hn : ω*G z≠1 := by
      intro he
      have h:=congrArg norm he
      rw [norm_mul,hω,one_mul,norm_one] at h
      linarith
    change P (F (ω⁻¹*cayley (cayleyInv (ω*G z)) ))=z
    rw [cayley_cayleyInv hn,←mul_assoc,inv_mul_cancel₀ hωn,one_mul,
      hGe ⟨hSub hz.1,hz.2⟩]
    change P (F (ψ (J z)))=z
    rw [hFleft (J z) (hJmap ⟨hSub hz.1,hz.2⟩)]
    exact hPleft z ⟨hSub hz.1,hz.2⟩
  obtain ⟨ε,hε,V,hVd,hV0,hVe,hVr,hVm⟩ :=
    N4_6ReflectedInverse.reflected_inverse (x:=0) hδ (by simpa using hTd')
      (by simpa using hTr') (by simpa using hTm') (by simpa using hTi')
      (by simpa only [Complex.ofReal_zero] using hI)
  change V a=0 at hV0
  change DifferentiableOn ℂ V (ball a ε) at hVd
  change EqOn V (P∘f) (ball a ε∩H) at hVe
  change (∀ z∈ball a ε,z.im=0→(V z).im=0) at hVr
  have haReal : a.im=0 := by
    dsimp [a]
    rw [im_cayleyInv,norm_mul,hω,hGr 0 (mem_ball_self hr) (by simp),one_mul]
    norm_num
  have haEq : (a.re:ℂ)=a := Complex.ext rfl (by simpa using haReal.symm)
  have hVm' : MapsTo V (ball a ε∩H) H := by
    intro z hz
    exact (hVm hz).2
  have hfMap : MapsTo f H U := by
    intro z hz
    apply hFmap
    rw [mem_ball_zero_iff,norm_mul,norm_inv,hω,inv_one,one_mul]
    exact mem_ball_zero_iff.1 (cayley_mem_ball hz)
  have hFright : ∀ y∈ball (0:ℂ) 1,ψ (F y)=y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=hψ.2.surjOn hy
    rw [hFleft x hx]
  have hfInj : InjOn f H := by
    intro z hz w hw he
    have hz' : ω⁻¹*cayley z∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,norm_inv,hω,inv_one,one_mul]
      exact mem_ball_zero_iff.1 (cayley_mem_ball hz)
    have hw' : ω⁻¹*cayley w∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,norm_inv,hω,inv_one,one_mul]
      exact mem_ball_zero_iff.1 (cayley_mem_ball hw)
    have h:=congrArg ψ he
    change ψ (F (ω⁻¹*cayley z))=ψ (F (ω⁻¹*cayley w)) at h
    rw [hFright _ hz',hFright _ hw'] at h
    have hec:=mul_left_cancel₀ (inv_ne_zero hωn) h
    rw [←cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (le_of_lt hz)),
      hec,cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (le_of_lt hw))]
  have hVi : InjOn V (ball a ε∩H) := by
    intro z hz w hw he
    apply hfInj hz.2 hw.2
    rw [hVe hz,hVe hw] at he
    exact (hJP _ (hfMap hz.2)).symm.trans ((congrArg J he).trans (hJP _ (hfMap hw.2)))
  obtain ⟨d₁,hd₁,hdV₁⟩:=N4_6PositiveReal.reflected_deriv_positive (x:=a.re)
    hε (by simpa only [haEq] using hVd) (by simpa only [haEq] using hVr)
    (by rw [haEq]; exact hVm') (by rw [haEq]; exact hVi)
  rw [haEq] at hdV₁
  have hnV : deriv V a≠0 := by rw [hdV₁];exact_mod_cast hd₁.ne'
  have hVa:=hVd.analyticAt (ball_mem_nhds a hε)
  obtain ⟨ι,hι,hιV⟩:=Metric.eventually_nhds_iff.1
    (hVa.hasStrictDerivAt.eventually_left_inverse hnV)
  have hVc:=hVd.continuousOn.continuousAt (ball_mem_nhds a hε)
  obtain ⟨d,hd,hdV⟩:=Metric.eventually_nhds_iff.1
    (hVc.eventually (by rw [hV0];exact ball_mem_nhds _ hr))
  let e:=min ι (min d ε)/2
  have he : 0<e:=half_pos (lt_min hι (lt_min hd hε))
  have hse : ball a e⊆ball a ε:=ball_subset_ball (by dsimp [e];linarith [min_le_right ι (min d ε),min_le_right d ε])
  have hsv : MapsTo V (ball a e) (ball 0 r):=fun z hz=>
    hdV (ball_subset_ball (by dsimp [e];linarith [min_le_right ι (min d ε),min_le_left d ε]) hz)
  refine ⟨e,he,J∘V,hJ.comp (hVd.mono hse) hsv,by simp [hV0],
    fun z hz=>⟨V z,hsv hz,rfl⟩,?_,?_,?_⟩
  · intro z hz w hw h
    have hsubι : ball a e⊆ball a ι := ball_subset_ball (by
      dsimp [e];linarith [min_le_left ι (min d ε)])
    have hv:=hJi (hsv hz) (hsv hw) h
    rw [←hιV (hsubι hz),←hιV (hsubι hw),hv]
  · intro z hz
    change J (V z)=f z
    rw [hVe ⟨hse hz.1,hz.2⟩]
    apply hJP
    apply hFmap
    rw [mem_ball_zero_iff,norm_mul,norm_inv,hω,inv_one,one_mul]
    exact mem_ball_zero_iff.1 (cayley_mem_ball hz.2)
  · intro z hz hzr
    exact hJbd (V z) (hsv hz) (hVr z (hse hz) hzr)

end IGBlueprint.Lib.N25_6
