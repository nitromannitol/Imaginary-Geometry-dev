import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N59_2CoverInfinity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2

/-- The outward cover sends its opening at infinity to infinity. -/
theorem coverOut_pole {u : ℂ} (hu : u∈H) : coverOut u pole=pole := by
  have hu0 : u≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hu
  have hc := cover_cis_ratio hu0
  have hne : cis (2*u.arg)≠1 := by
    intro h
    rw [hc] at h
    change u/conj u=1 at h
    have hu' : conj u≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hu0
    rw [div_eq_iff hu',one_mul] at h
    have hh := congrArg Complex.im h
    have hpos : 0<u.im := hu
    simp only [conj_im] at hh
    linarith
  have hD : coverDisk u pole=pt (cis (2*u.arg)) := by
    simp [coverDisk,coverTurn,pole,pt,value]
  change exchange (diskToHalf u (coverDisk u pole))=pole
  rw [hD,show diskToHalf u (pt (cis (2*u.arg)))=pt ((u-cis (2*u.arg)*star u)/(1-cis (2*u.arg))) from by simp [diskToHalf,pt,hne]]
  have hN : u-cis (2*u.arg)*star u=0 := by
    rw [hc]
    change u-u/conj u*conj u=0
    rw [div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr hu0),sub_self]
  rw [hN,zero_div,N17_2Ends.exchange_pt_zero]

/-- On a nonzero real coordinate the outward cover stays on the
compactified real boundary. -/
theorem coverOut_real_boundary {u : ℂ} (hu : u∈H) {x : ℝ} (hx : x≠0) :
    coverOut u (realPt x)∈frontier half := by
  let w := cis (2*u.arg)*exp (-I/(x:ℂ))
  have hn : ‖w‖=1 := by
    rw [show w=cis (2*u.arg)*exp (-I/(x:ℂ)) from rfl,norm_mul,cis,Complex.norm_exp_ofReal_mul_I,one_mul,norm_exp]
    have hre : (-I/(x:ℂ)).re=0 := by rw [div_eq_mul_inv,←Complex.ofReal_inv]; simp [mul_re]
    rw [hre,Real.exp_zero]
  have hwC : w*conj w=1 := by rw [mul_conj,←Complex.sq_norm,hn]; norm_num
  have hD : coverDisk u (realPt x)=pt w := by simp [coverDisk,coverTurn,realPt,pt,value,hx,w]
  change exchange (diskToHalf u (coverDisk u (realPt x)))∈frontier half
  rw [hD]
  by_cases h : w=1
  · rw [h,show diskToHalf u (pt 1)=pole from by simp [diskToHalf,pt],N17_2Ends.exchange_pole]
    exact N1_1.isOpen_half.frontier_eq.symm ▸ N4_5B.realPt_mem_frontier 0
  · let z := (u-w*star u)/(1-w)
    have hzreal : conj z=z := by
      have hden : 1-w≠0 := sub_ne_zero.2 (Ne.symm h)
      have hden' : 1-conj w≠0 := by
        intro he
        have hh := congrArg conj he
        simp only [map_sub,map_one,conj_conj,map_zero] at hh
        exact hden hh
      dsimp [z]
      simp only [map_div₀,map_sub,map_mul,conj_conj,map_one]
      apply (div_eq_div_iff hden' hden).2
      change (conj u-conj w*u)*(1-w)=(u-w*conj u)*(1-conj w)
      linear_combination (u-conj u)*hwC
    have hz0 : z.im=0 := by have hh := congrArg Complex.im hzreal; simp only [conj_im] at hh; linarith
    rw [show diskToHalf u (pt w)=pt z from by simp [diskToHalf,pt,h,z]]
    by_cases he : z=0
    · rw [he,N17_2Ends.exchange_pt_zero]
      exact N1_1.isOpen_half.frontier_eq.symm ▸ ⟨N4_5.pole_mem_closure_half,by rintro ⟨v,hv,he⟩; exact OnePoint.coe_ne_infty v he⟩
    · rw [N6_3.exchange_pt he]
      have heq : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hz0]
      rw [heq,←Complex.ofReal_inv,←Complex.ofReal_neg]
      exact N1_1.isOpen_half.frontier_eq.symm ▸ N4_5B.realPt_mem_frontier _

/-- In the finite upper half-plane the outgoing cover has positive
linear asymptotic slope at its compactified opening. -/
theorem cover_out_ratio_infinity {u : ℂ} (hu : u∈H) :
    Tendsto (fun z : ℂ => localCoord (coverOut u) z/z) (cocompact ℂ⊓𝓟 H)
      (𝓝 ((2*u.im/‖u‖^2:ℝ):ℂ)) := by
  let l := cocompact ℂ⊓𝓟 H
  let T (z : ℂ) := -I/z
  have hu0 : u≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hu
  have hH : ∀ᶠ z in l,z∈H := mem_inf_of_right (mem_principal_self _)
  have hT0 : Tendsto T l (𝓝 0) := by
    have hi : Tendsto (fun z : ℂ => z⁻¹) l (𝓝 0) := by
      change Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ⊓𝓟 H) (𝓝 0)
      rw [←Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded.mono_left inf_le_left
    simpa [T,div_eq_mul_inv] using (tendsto_const_nhds (x:=(-I:ℂ))).mul hi
  have hT : Tendsto T l (𝓝[≠] (0:ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hT0,hH.mono fun z hz => div_ne_zero (neg_ne_zero.mpr I_ne_zero) (fun h => by simpa [h,H,QuantumZipper.H] using hz)⟩
  have hexp : Tendsto (fun w : ℂ => (exp w-1)/w) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have hd := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_exp 0)
    have h : slope Complex.exp 0 = (fun w : ℂ => (exp w-1)/w) := by funext w; rw [slope_def_field,sub_zero,exp_zero]
    rw [h] at hd
    simpa only [exp_zero] using hd
  have hP : Tendsto (fun z => z*(1-exp (T z))) l (𝓝 I) := by
    have hh := (tendsto_const_nhds (x:=I)).mul (hexp.comp hT : Tendsto (fun z => (exp (T z)-1)/T z) l (𝓝 1))
    have he : (fun z => I*((exp (T z)-1)/T z))=ᶠ[l] fun z => z*(1-exp (T z)) := hH.mono fun z hz => by
      have hz0 : z≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hz
      dsimp [T]
      field_simp [hz0,I_ne_zero]
      ring
    simpa using hh.congr' he
  have hn := ((tendsto_const_nhds (x:=cis (2*u.arg))).mul (Complex.continuous_exp.tendsto 0 |>.comp hT0)).sub (tendsto_const_nhds (x:=(1:ℂ)))
  have hden := (tendsto_const_nhds (x:=u)).mul hP
  have hlim := hn.div hden (mul_ne_zero hu0 I_ne_zero)
  have he : (fun z => (cis (2*u.arg)*exp (T z)-1)/(u*(z*(1-exp (T z)))))=ᶠ[l] fun z => localCoord (coverOut u) z/z :=
    hH.mono fun z hz => by
      change (cis (2*u.arg)*exp (T z)-1)/(u*(z*(1-exp (T z))))=localCoord (coverOut u) z/z
      rw [cover_out_value hu hz]
      dsimp [T]
      rw [div_div,show u*(z*(1-exp (-I/z)))=u*(1-exp (-I/z))*z by ring]
  have hc : (cis (2*u.arg)-1)/(u*I)=((2*u.im/‖u‖^2:ℝ):ℂ) := by
    rw [cover_cis_ratio hu0]
    have hc0 : conj u≠0 := star_ne_zero.mpr hu0
    have h1 : u-conj u=2*(u.im:ℂ)*I := by apply Complex.ext <;> simp [mul_re,mul_im] <;> ring
    have h2 : conj u*u=(‖u‖^2:ℝ) := by rw [mul_comm,mul_conj,←Complex.sq_norm]
    calc
      _ = (u-conj u)/((conj u*u)*I) := by field_simp [hu0,hc0,I_ne_zero]
      _ = _ := by rw [h1,h2]; push_cast; field_simp [I_ne_zero,norm_ne_zero_iff.2 hu0]
  simpa only [exp_zero,mul_one,hc] using hlim.congr' he

end IGBlueprint.Lib.N59_2
