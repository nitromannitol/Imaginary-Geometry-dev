import IGBlueprint.Lib.N3_2CombinedRetargetField

set_option autoImplicit false
noncomputable section
open Set Topology Metric
namespace IGBlueprint.Lib.N3_2

/-- Uniform absolute bounds for the five actual retargeted field
jets. Compactness only concerns their explicit finite-dimensional
real parameter vector. -/
theorem combined_field_uniform_bound {m M : ℝ} (hm : 0<m) (hM : 0≤M) :
    ∃ K≥0,∀ {F : FrozenLogField} {α β O α' β' O' : ℝ→ℝ} {t x : ℝ},
      m≤O t-F.val t x→
      |F.val t x|≤M→|F.dx t x|≤M→|F.dxx t x|≤M→|F.dxxx t x|≤M→|F.dt t x|≤M→
      |α t|≤M→|β t|≤M→|O t|≤M→|α' t|≤M→|β' t|≤M→|O' t|≤M→
      let H := combinedRetargetField F α β O α' β' O'
      |H.val t x|≤K ∧ |H.dx t x|≤K ∧ |H.dxx t x|≤K ∧ |H.dxxx t x|≤K ∧ |H.dt t x|≤K := by
  let V : Set (Fin 11→ℝ) := {z| (∀ i,|z i|≤M) ∧ m≤z 7-z 0}
  have hV : IsCompact V := by
    have hbox : IsCompact (Set.pi (univ : Set (Fin 11)) (fun _=>Icc (-M) M)) :=
      isCompact_pi_infinite fun _=>isCompact_Icc
    have hEq : V=(Set.pi univ (fun _ : Fin 11=>Icc (-M) M))∩{z|m≤z 7-z 0} := by
      ext z;simp [V,abs_le]
    rw [hEq]
    exact hbox.inter_right (isClosed_le continuous_const ((continuous_apply 7).sub (continuous_apply 0)))
  let d (z : Fin 11→ℝ) := z 7-z 0
  let f (z : Fin 11→ℝ) : Fin 5→ℝ :=
    ![z 6+z 5/d z,z 5*z 1/d z^2,z 5*z 2/d z^2+2*z 5*(z 1)^2/d z^3,
      z 5*z 3/d z^2+6*z 5*z 1*z 2/d z^3+6*z 5*(z 1)^3/d z^4,
      z 9+z 8/d z-z 5*(z 10-z 4)/d z^2]
  have hd : ContinuousOn d V := ((continuous_apply 7).sub (continuous_apply 0)).continuousOn
  have hn (z : Fin 11→ℝ) (hz : z∈V) : d z≠0 := (hm.trans_le hz.2).ne'
  have hp (j : ℕ) (z : Fin 11→ℝ) (hz : z∈V) : d z^j≠0 := pow_ne_zero _ (hn z hz)
  have hcoord (i : Fin 11) : ContinuousOn (fun z : Fin 11→ℝ=>z i) V := (continuous_apply i).continuousOn
  have hf : ContinuousOn f V := by
    apply continuousOn_pi.2
    intro j;fin_cases j <;> simp only [f,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
    · exact (hcoord 6).add ((hcoord 5).div hd hn)
    · exact ((hcoord 5).mul (hcoord 1)).div (hd.pow 2) (hp 2)
    · exact (((hcoord 5).mul (hcoord 2)).div (hd.pow 2) (hp 2)).add
        (((continuousOn_const.mul (hcoord 5)).mul ((hcoord 1).pow 2)).div (hd.pow 3) (hp 3))
    · exact ((((hcoord 5).mul (hcoord 3)).div (hd.pow 2) (hp 2)).add
        ((((continuousOn_const.mul (hcoord 5)).mul (hcoord 1)).mul (hcoord 2)).div (hd.pow 3) (hp 3))).add
        (((continuousOn_const.mul (hcoord 5)).mul ((hcoord 1).pow 3)).div (hd.pow 4) (hp 4))
    · exact ((hcoord 9).add ((hcoord 8).div hd hn)).sub
        (((hcoord 5).mul ((hcoord 10).sub (hcoord 4))).div (hd.pow 2) (hp 2))
  obtain ⟨K,hK⟩ := (hV.image_of_continuousOn hf).isBounded.subset_closedBall (0:Fin 5→ℝ)
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro F α β O α' β' O' t x hgap h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 H
  let z : Fin 11→ℝ := ![F.val t x,F.dx t x,F.dxx t x,F.dxxx t x,F.dt t x,α t,β t,O t,α' t,β' t,O' t]
  have hz : z∈V := by
    refine ⟨fun i=>?_,hgap⟩
    fin_cases i <;> assumption
  have hh := hK (mem_image_of_mem f hz)
  rw [mem_closedBall,dist_zero_right] at hh
  have hnorm := pi_norm_le_iff_of_nonneg (le_max_right K 0) |>.1 (hh.trans (le_max_left _ _))
  simpa [H,combinedRetargetField,z,f,d,Real.norm_eq_abs] using
    (show |f z 0|≤max K 0 ∧ |f z 1|≤max K 0 ∧ |f z 2|≤max K 0 ∧ |f z 3|≤max K 0 ∧ |f z 4|≤max K 0 from
      ⟨by simpa [Real.norm_eq_abs] using hnorm 0,by simpa [Real.norm_eq_abs] using hnorm 1,
       by simpa [Real.norm_eq_abs] using hnorm 2,by simpa [Real.norm_eq_abs] using hnorm 3,
       by simpa [Real.norm_eq_abs] using hnorm 4⟩)

end IGBlueprint.Lib.N3_2
