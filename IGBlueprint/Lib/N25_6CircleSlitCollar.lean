import IGBlueprint.Lib.N25_6LowerHemisphere
import QuantumZipper.Proofs.Complex.UniformizerLimits

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA

/-- The original absolute reciprocal-circle mark has a Möbius collar
which avoids the compact interior obstacle and has a globally defined
inverse on the whole open disk. -/
theorem circle_slit_collar {A : Set ℂ} (hA : IsCompact A)
    (hAD : A⊆ball (0:ℂ) 1) {p : ℂ} (hp : ‖p‖=1) :
    let J := fun z=> -p*cayley z
    let P := fun w=>cayleyInv ((-p)⁻¹*w)
    ∃ r>0,DifferentiableOn ℂ J (ball 0 r)∧InjOn J (ball 0 r)∧
      J 0=p∧MapsTo J (ball 0 r∩H) (ball 0 1\A)∧
      (∀ z∈ball 0 r,z.im=0→J z∉ball 0 1)∧
      (∀ z∈ball 0 r∩H,P (J z)=z)∧
      (∀ w∈ball (0:ℂ) 1,J (P w)=w)∧
      MapsTo P (ball 0 1) H∧ContinuousAt P p∧P p=0 := by
  intro J P
  have hpn : p≠0:=norm_ne_zero_iff.1 (by rw [hp];norm_num)
  have hmn : -p≠0:=neg_ne_zero.2 hpn
  have hJ0 : J 0=p := by simp [J,cayley,Complex.I_ne_zero]
  have hpa : p∉A := fun h=>(mem_ball_zero_iff.1 (hAD h)).ne hp
  have hJc : ContinuousAt J 0 :=
    (differentiableAt_cayley (by simpa using Complex.I_ne_zero : (0:ℂ)+I≠0)).continuousAt.const_mul _
  obtain ⟨δ,hδ,hδA⟩:=Metric.eventually_nhds_iff.1
    (hJc.eventually (by rw [hJ0];exact hA.isClosed.isOpen_compl.mem_nhds hpa))
  let r:=min δ (1/2)
  have hr : 0<r:=lt_min hδ (by norm_num)
  have hn : ∀ z∈ball (0:ℂ) r,z+I≠0 := by
    intro z hz he
    have hz' : z= -I := eq_neg_of_add_eq_zero_left he
    have hnorm:=mem_ball_zero_iff.1 hz
    rw [hz',norm_neg,norm_I] at hnorm
    exact (not_lt_of_ge (by dsimp [r];linarith [min_le_right δ (1/2)])) hnorm
  have hPmap : MapsTo P (ball 0 1) H := by
    intro w hw
    apply cayleyInv_mem_H
    rw [mem_ball_zero_iff,norm_mul,norm_inv,norm_neg,hp,inv_one,one_mul]
    exact mem_ball_zero_iff.1 hw
  have hPP : (-p)⁻¹*p= -1 := by field_simp [hpn]
  have hPc : ContinuousAt P p := by
    apply (differentiableAt_cayleyInv (show (-p)⁻¹*p≠1 by rw [hPP];norm_num)).continuousAt.comp
    exact continuousAt_const.mul continuousAt_id
  refine ⟨r,hr,?_,?_,hJ0,?_,?_,?_,?_,hPmap,hPc,?_⟩
  · exact fun z hz=>((differentiableAt_cayley (hn z hz)).const_mul (-p)).differentiableWithinAt
  · intro z hz w hw he
    have he':=mul_left_cancel₀ hmn he
    rw [←cayleyInv_cayley (hn z hz),he',cayleyInv_cayley (hn w hw)]
  · intro z hz
    refine ⟨?_,hδA (ball_subset_ball (min_le_left _ _) hz.1)⟩
    change -p*cayley z∈ball 0 1
    rw [mem_ball_zero_iff,norm_mul,norm_neg,hp,one_mul]
    exact mem_ball_zero_iff.1 (cayley_mem_ball hz.2)
  · intro z hz hzr h
    have he : (z.re:ℂ)=z:=Complex.ext rfl (by simpa using hzr.symm)
    have hnorm:=mem_ball_zero_iff.1 h
    change ‖-p*cayley z‖<1 at hnorm
    rw [norm_mul,norm_neg,hp,one_mul,←he,QuantumZipper.CA.Uniformizer.norm_cayley_ofReal] at hnorm
    exact (lt_irrefl 1 hnorm)
  · intro z hz
    change cayleyInv ((-p)⁻¹*(-p*cayley z))=z
    rw [←mul_assoc,inv_mul_cancel₀ hmn,one_mul,cayleyInv_cayley (hn z hz.1)]
  · intro w hw
    have hnorm : ‖(-p)⁻¹*w‖<1 := by
      rw [norm_mul,norm_inv,norm_neg,hp,inv_one,one_mul];exact mem_ball_zero_iff.1 hw
    have hne : (-p)⁻¹*w≠1 := fun he=>hnorm.ne (by rw [he,norm_one])
    change -p*cayley (cayleyInv ((-p)⁻¹*w))=w
    rw [cayley_cayleyInv hne,←mul_assoc,mul_inv_cancel₀ hmn,one_mul]
  · change cayleyInv ((-p)⁻¹*p)=0
    rw [hPP];simp [cayleyInv]

end IGBlueprint.Lib.N25_6
