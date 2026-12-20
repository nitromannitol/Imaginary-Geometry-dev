import IGBlueprint.RadialCover
import IGBlueprint.Lib.N59_2CoverValue
import IGBlueprint.Lib.N59_2DeckArgument
import IGBlueprint.Lib.N17_2Raw
import QuantumZipper.Proofs.Complex.BasicsCayley

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N59_2

theorem cover_out_value {u z : ℂ} (hu : u∈H) (hz : z∈H) :
    localCoord (coverOut u) z =
      (cis (2*u.arg)*exp (-I/z)-1)/(u*(1-exp (-I/z))) := by
  have hz0 : z≠0 := fun e => by simpa [e,H,QuantumZipper.H] using hz
  have hp : pt z≠pt 0 := fun h => hz0 (OnePoint.coe_injective h)
  change value (exchange (diskToHalf u (coverDisk u (pt z))))=_
  rw [show coverDisk u (pt z)=pt (cis (2*u.arg)*exp (-I/z)) from by
    simp [coverDisk,coverTurn,pt,hz0,value]]
  rw [show diskToHalf u (pt (cis (2*u.arg)*exp (-I/z)))=
      pt ((u-(cis (2*u.arg)*exp (-I/z))*star u)/(1-cis (2*u.arg)*exp (-I/z))) from by
    simp [diskToHalf,pt,cover_disk_value_ne_one u hz]]
  exact outward_disk_cover_value hu hz

theorem cover_out_lift {u : ℂ} (hu : u∈H) :
    Lift H (localCoord (coverOut u)) coverArgument := by
  have h := outward_exp_lift hu
  refine ⟨h.1,fun z hz => ?_⟩
  have he : localCoord (coverOut u) =ᶠ[𝓝 z]
      fun v : ℂ => (cis (2*u.arg)*exp (-I/v)-1)/(u*(1-exp (-I/v))) :=
    (isOpen_lt continuous_const Complex.continuous_im).eventually_mem hz |>.mono
      (fun _ hv => cover_out_value hu hv)
  rw [he.deriv_eq]
  exact h.2 z hz

/-- The outward cover coordinate is in the upper half-plane on every
interior point of the reciprocal chart. -/
theorem cover_out_mem_half {u z : ℂ} (hu : u∈H) (hz : z∈H) :
    coverOut u (pt z)∈half := by
  let w := cis (2*u.arg)*exp (-I/z)
  have hW : w∈Metric.ball (0:ℂ) 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [w]
    rw [norm_mul,cis,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact cover_exp_small hz
  have hw : w≠1 := cover_disk_value_ne_one u hz
  have hden : 1-w≠0 := sub_ne_zero.2 hw.symm
  have he : (u-w*star u)/(1-w) =
      (u.re:ℂ)+(u.im:ℂ)*QuantumZipper.CA.cayleyInv w := by
    have hu' := Complex.re_add_im u
    have hstar : star u=(u.re:ℂ)-(u.im:ℂ)*I := by apply Complex.ext <;> simp
    unfold QuantumZipper.CA.cayleyInv
    rw [hstar]
    nth_rw 1 [←hu']
    field_simp [hden] <;> ring
  have hval : (u-w*star u)/(1-w)∈H := by
    rw [he]
    change 0<((u.re:ℂ)+(u.im:ℂ)*QuantumZipper.CA.cayleyInv w).im
    simp only [add_im,ofReal_im,mul_im,ofReal_re,zero_mul,add_zero,zero_add]
    exact mul_pos (show 0<u.im from hu) (QuantumZipper.CA.cayleyInv_mem_H hW)
  have hz0 : z≠0 := fun e => by simpa [e,H,QuantumZipper.H] using hz
  have hp : pt z≠pt 0 := fun h => hz0 (OnePoint.coe_injective h)
  change exchange (diskToHalf u (coverDisk u (pt z)))∈half
  have hEq : coverDisk u (pt z)=pt w := by simp [coverDisk,hz0,coverTurn,w,value,pt]
  rw [hEq]
  rw [show diskToHalf u (pt w)=pt ((u-w*star u)/(1-w)) from by simp [diskToHalf,pt,hw]]
  exact N17_2Raw.mapsTo_exchange_half ⟨_,hval,rfl⟩

/-- The actual deck map preserves the physical outward cover coordinate
at every point in the upper half-plane. -/
theorem cover_deck_value {u z : ℂ} (hu : u∈H) (hz : z∈H) (n : ℤ) :
    localCoord (coverOut u ∘ coverShift n) z=localCoord (coverOut u) z := by
  let t := fullTurn*(n:ℝ)
  let w := z/(1-(t:ℂ)*z)
  have hw : w∈H := real_fractional_mem_H t hz
  have hs : coverShift n (pt z)=pt w := by
    simpa only [coverShift,t,w,Complex.ofReal_mul,Complex.ofReal_intCast] using reciprocal_shift_value t hz
  change value (coverOut u (coverShift n (pt z)))=localCoord (coverOut u) z
  rw [hs]
  change localCoord (coverOut u) w=localCoord (coverOut u) z
  rw [cover_out_value hu hw,cover_out_value hu hz]
  have hz0 : z≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hz
  have hd := real_fractional_den_ne t hz
  have hturn : -I/w=-I/z+(t:ℂ)*I := by
    dsimp [w]
    field_simp [hz0,hd]
    ring
  have hE : exp (-I/w)=exp (-I/z) := by
    rw [hturn,exp_add]
    have hperiod : exp ((t:ℂ)*I)=1 := by
      dsimp [t,fullTurn]
      push_cast
      rw [show (2*(Real.pi:ℂ)*(n:ℂ))*I=(n:ℂ)*(2*(Real.pi:ℂ)*I) by ring]
      exact exp_int_mul_two_pi_mul_I n
    rw [hperiod,mul_one]
  rw [hE]

theorem cover_deck_sphere {u z : ℂ} (hu : u∈H) (hz : z∈H) (n : ℤ) :
    coverOut u (coverShift n (pt z))=coverOut u (pt z) := by
  have hs : coverShift n (pt z)=pt (z/(1-((fullTurn*(n:ℝ):ℝ):ℂ)*z)) :=
    by simpa only [coverShift,Complex.ofReal_mul,Complex.ofReal_intCast] using reciprocal_shift_value (fullTurn*(n:ℝ)) hz
  have h₁ := cover_out_mem_half hu hz
  have h₂ : coverOut u (coverShift n (pt z))∈half := by
    rw [hs]
    exact cover_out_mem_half hu (real_fractional_mem_H _ hz)
  obtain ⟨a,ha,he₁⟩ := h₁
  obtain ⟨b,hb,he₂⟩ := h₂
  have he := cover_deck_value hu hz n
  change value (coverOut u (coverShift n (pt z)))=value (coverOut u (pt z)) at he
  rw [←he₂,←he₁] at he ⊢
  exact congrArg pt he

theorem cover_deck_lift_change {z : ℂ} (hz : z∈H) (n : ℤ) :
    coverArgument (localCoord (coverShift n) z) -
      2*(1-((fullTurn*(n:ℝ):ℝ):ℂ)*z).arg = coverArgument z+fullTurn*(n:ℝ) := by
  have hs : localCoord (coverShift n) z=z/(1-((fullTurn*(n:ℝ):ℝ):ℂ)*z) := by
    change value (coverShift n (pt z))=_
    rw [show coverShift n (pt z)=pt (z/(1-((fullTurn*(n:ℝ):ℝ):ℂ)*z)) from by simpa only [coverShift,Complex.ofReal_mul,Complex.ofReal_intCast] using reciprocal_shift_value (fullTurn*(n:ℝ)) hz]
    rfl
  rw [hs]
  exact deck_argument_change n hz

end IGBlueprint.Lib.N59_2
