import IGBlueprint.Lib.N29_1OpeningBase
import QuantumZipper.Proofs.Complex.UniformizerLimits

set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper QuantumZipper.CA

/-- The literal reciprocal opening inverse is the real affine Cayley
inverse. Hence it is analytic off its circle pole and maps the
whole disk to H, and the unhit circle to the real line. -/
theorem opening_inverse_chart (o : Opening) (hz : 0<o.z.im) :
    ‖o.poleImage‖=1∧
    (∀ v≠o.poleImage,o.inv v=(o.z.im:ℂ)*cayleyInv (v/o.poleImage)+o.z.re)∧
    DifferentiableOn ℂ o.inv {v | v≠o.poleImage}∧
    InjOn o.inv {v | v≠o.poleImage}∧
    MapsTo o.inv D H∧
    (∀ v,‖v‖=1→v≠o.poleImage→(o.inv v).im=0)∧
    o.inv (cis o.a.w)=0 := by
  have hz0 : o.z≠0:=fun h=>by rw [h] at hz;simp at hz
  have hn : (o.z.im:ℂ)≠0:=Complex.ofReal_ne_zero.2 hz.ne'
  have hp : ‖o.poleImage‖=1 := by
    unfold Opening.poleImage
    rw [norm_div,norm_mul,IGBlueprint.Lib.norm_cis,norm_star,one_mul,div_self (norm_ne_zero_iff.2 hz0)]
  have hpn : o.poleImage≠0:=norm_ne_zero_iff.1 (by rw [hp];norm_num)
  have hne (v:ℂ) (hv:v≠o.poleImage) : v/o.poleImage≠1 := fun h=>hv ((div_eq_iff hpn).1 h |>.trans (one_mul _))
  have hEq (v:ℂ) (hv:v≠o.poleImage) : o.inv v=(o.z.im:ℂ)*cayleyInv (v/o.poleImage)+o.z.re := by
    have hdz : v-o.poleImage≠0:=sub_ne_zero.2 hv
    have hd : 1-v/o.poleImage≠0:=sub_ne_zero.2 (hne v hv).symm
    unfold Opening.inv cayleyInv
    field_simp [hpn,hdz,hd]
    have hZ : (o.z.re:ℂ)+(o.z.im:ℂ)*I=o.z:=by apply Complex.ext <;> simp <;> ring
    have hZs : (o.z.re:ℂ)-(o.z.im:ℂ)*I=star o.z:=by apply Complex.ext <;> simp <;> ring
    have hs' : star o.z=o.z-2*(o.z.im:ℂ)*I := by rw [←hZs];linear_combination hZ
    rw [hs',show (o.z.re:ℂ)=o.z-(o.z.im:ℂ)*I by linear_combination hZ]
    ring
  have hd : DifferentiableOn ℂ o.inv {v | v≠o.poleImage} := by
    intro v hv
    unfold Opening.inv
    exact ((by fun_prop : DifferentiableAt ℂ (fun v : ℂ=>v*star o.z-o.poleImage*o.z) v).div
      (by fun_prop : DifferentiableAt ℂ (fun v : ℂ=>v-o.poleImage) v) (sub_ne_zero.2 hv)).differentiableWithinAt
  have hi : InjOn o.inv {v | v≠o.poleImage} := by
    intro u hu v hv he
    rw [hEq u hu,hEq v hv] at he
    have hh := mul_left_cancel₀ hn (add_right_cancel he)
    have hc := congrArg cayley hh
    rw [cayley_cayleyInv (hne u hu),cayley_cayleyInv (hne v hv)] at hc
    exact (div_left_inj' hpn).1 hc
  have hDm : MapsTo o.inv D H := by
    intro v hv
    have hvn : ‖v‖<1:=mem_ball_zero_iff.1 hv
    have hvp : v≠o.poleImage:=fun h=>hvn.ne (by rw [h,hp])
    rw [hEq v hvp]
    have hred : v/o.poleImage∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_div,hp,div_one];exact hvn
    change 0<((o.z.im:ℂ)*cayleyInv (v/o.poleImage)+o.z.re).im
    simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact mul_pos hz (cayleyInv_mem_H hred)
  have hreal (v:ℂ) (hv:‖v‖=1) (hvP:v≠o.poleImage) : (o.inv v).im=0 := by
    rw [hEq v hvP]
    have hnorm : ‖v/o.poleImage‖=1:=by rw [norm_div,hv,hp,div_one]
    simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,im_cayleyInv,hnorm]
    norm_num
  have hF0 : o.f 0=cis o.a.w := by
    unfold Opening.f Opening.poleImage
    have hs : star o.z≠0 := star_ne_zero.2 hz0
    field_simp [hz0,hs]
    ring
  have h0 := N29_1.opening_inv_f_real o hz 0
  rw [Complex.ofReal_zero,hF0] at h0
  exact ⟨hp,hEq,hd,hi,hDm,hreal,h0.2⟩

end IGBlueprint.Lib.N25_6
