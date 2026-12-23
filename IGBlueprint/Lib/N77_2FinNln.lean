import IGBlueprint.Lib.N77_2FinNeg
import IGBlueprint.Lib.N77_2FinScl
import IGBlueprint.Lib.DefectA03Arc
import IGBlueprint.Lib.N6_3Iso

/-!
# Node 77.2: a lens after the half turn

`nl l`: the half turn of the lens `l`, in the chart with the two ends exchanged. If `l` lies between `a` and `c`, then
`nl l` lies between the reversed lines `ng c` and `ng a` (`incident_nl`). The traversal of the reversed line is the reversed traversal
in the exchanged chart (`trav_nl`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

local notation "I" => unitInterval

/-- The half turn of a lens. -/
def nl (l : Lens) : Lens :=
  ⟨⟨(Homeomorph.neg ℂ) '' points l.dom,(Homeomorph.neg ℂ).isOpenMap _ l.dom.isOpen⟩,fun x => nS (l.chart (exchange x)),
    fun z w => l.turn (-z⁻¹) (-w⁻¹) + (Real.pi - z.arg - w.arg)⟩

variable {l : Lens}

theorem dom_nl (l : Lens) : points (nl l).dom = (Homeomorph.neg ℂ) '' points l.dom := rfl

theorem room_nl (l : Lens) : (nl l).room = nS '' l.room := by
  show packed '' ((Homeomorph.neg ℂ) '' points l.dom) = nS '' (packed '' points l.dom)
  rw [image_image,image_image]
  exact image_congr fun w _ => (congrArg pt (pk_neg w))

theorem entry_nl (l : Lens) : (nl l).entry = nS l.exit := by
  show nS (l.chart (exchange (pt 0))) = _
  rw [N6_3.exchange_zero]; rfl

theorem exit_nl (l : Lens) : (nl l).exit = nS l.entry := by
  show nS (l.chart (exchange pole)) = _
  rw [N6_3.exchange_pole]; rfl

theorem inv_mem {z : ℂ} (hz : z ∈ closure H \ {0}) : -z⁻¹ ∈ closure H \ {0} := by
  have h0 : z ≠ 0 := hz.2
  refine ⟨mem_clH.2 ?_,neg_ne_zero.2 (inv_ne_zero h0)⟩
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_nonneg (mem_clH.1 hz.1) (Complex.normSq_nonneg _)

theorem inv_memH {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  have h1 : 0 < z.im := hz
  have h0 : z ≠ 0 := by rintro rfl; simp at h1
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 h0)

theorem liftMap_nl (h : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) : (nl l).liftMap z = -l.liftMap (-z⁻¹) := by
  show unpack (nS (l.chart (exchange (pt z)))) = _
  rw [N6_3.exchange_pt hz.2,h.chart _ (inv_mem hz),nS_pt,←pk_neg,unpack_pk]

theorem bij_exchange {S : Set Sph} (h : MapsTo exchange S S) : BijOn exchange S S :=
  ⟨h,(show Involutive exchange from N3_2.exchange_exchange).injective.injOn,fun x hx => ⟨exchange x,h hx,N3_2.exchange_exchange x⟩⟩

theorem turn_nl {z w : ℂ} {t : ℝ} {f : ℂ → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w)
    (h : ArgOf t ((f (-w⁻¹) - f (-z⁻¹))/(-w⁻¹ - -z⁻¹))) :
    ArgOf (t + (Real.pi - z.arg - w.arg)) ((-f (-w⁻¹) - -f (-z⁻¹))/(w-z)) := by
  have hzw' : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
  set q := (f (-w⁻¹) - f (-z⁻¹))/(-w⁻¹ - -z⁻¹) with hq
  have e : (-f (-w⁻¹) - -f (-z⁻¹))/(w-z) = -(q*(z⁻¹*w⁻¹)) := by
    have h1 : -w⁻¹ - -z⁻¹ = (w-z)*(z⁻¹*w⁻¹) := by field_simp; ring
    have h2 : (w-z)*(z⁻¹*w⁻¹) ≠ 0 := mul_ne_zero hzw' (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hw))
    have h3 : f (-w⁻¹) - f (-z⁻¹) = q*((w-z)*(z⁻¹*w⁻¹)) := by rw [hq,h1,div_mul_cancel₀ _ h2]
    rw [show -f (-w⁻¹) - -f (-z⁻¹) = -(f (-w⁻¹) - f (-z⁻¹)) by ring,h3]
    field_simp
  obtain ⟨h1,h2⟩ := h
  have cinv (u : ℂ) (hu : u ≠ 0) : u⁻¹ = ((‖u‖⁻¹ : ℝ) : ℂ) * Complex.exp (((-u.arg : ℝ) : ℂ)*Complex.I) := by
    conv_lhs => rw [←Complex.norm_mul_exp_arg_mul_I u]
    rw [mul_inv,←Complex.exp_neg]; push_cast; ring_nf
  rw [e]
  refine ⟨neg_ne_zero.2 (mul_ne_zero h1 (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hw))),?_⟩
  rw [norm_neg,norm_mul,norm_mul,norm_inv,norm_inv]
  conv_lhs => rw [h2,cinv z hz,cinv w hw]
  have hpi : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ)*Complex.I) := Complex.exp_pi_mul_I.symm
  have hc : cis (t + (Real.pi - z.arg - w.arg)) = cis t * (Complex.exp ((Real.pi : ℂ)*Complex.I) *
      (Complex.exp (((-z.arg : ℝ) : ℂ)*Complex.I) * Complex.exp (((-w.arg : ℝ) : ℂ)*Complex.I))) := by
    unfold cis
    rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    congr 1; push_cast; ring
  rw [hc,←hpi]
  push_cast; ring

theorem arg_cont : ContinuousOn Complex.arg (closure H \ {0}) := by
  intro z hz
  rcases (mem_clH.1 hz.1).eq_or_lt with h | h
  · by_cases hr : 0 < z.re
    · exact (Complex.continuousAt_arg (Or.inl hr)).continuousWithinAt
    · have hr' : z.re < 0 := lt_of_le_of_ne (not_lt.1 hr) fun h0 => hz.2 (Complex.ext h0 h.symm)
      exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hr' h.symm).mono fun w hw => mem_clH.1 hw.1
  · exact (Complex.continuousAt_arg (Or.inr h.ne')).continuousWithinAt

/-- **The half turn of a lens is a lens.** -/
theorem valid_nl (hv : l.valid) (h : LiftOK l) : (nl l).valid := by
  obtain ⟨⟨hH,hU,hbij,hcont,hdiff⟩,h2,h3,h4,h5⟩ := hv
  have mh := N17_2Raw.mapsTo_exchange_half
  have he : EqOn (pt ∘ unpack ∘ (nl l).chart) (nS ∘ (pt ∘ unpack ∘ l.chart) ∘ exchange) half := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' := N36_2Fin.H_sub hz
    show pt ((nl l).liftMap z) = nS (pt (unpack (l.chart (exchange (pt z)))))
    rw [liftMap_nl h hz',N6_3.exchange_pt hz'.2]; rfl
  have hon : onSphere (nl l).dom = nS '' onSphere l.dom := by
    show pt '' ((Homeomorph.neg ℂ) '' points l.dom) = nS '' (pt '' points l.dom)
    rw [image_image,image_image]; rfl
  refine ⟨⟨hH,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [hon]
    exact ⟨nS.isOpenMap _ hU.1,hU.2.image _ nS.continuous.continuousOn⟩
  · rw [hon]
    exact ((nS.injective.injOn.bijOn_image).comp (hbij.comp (bij_exchange mh))).congr he.symm
  · exact (nS.continuous.comp_continuousOn (hcont.comp N17_2Rev.continuous_exchange.continuousOn mh)).congr he
  · rintro z hz -
    obtain ⟨z',hz',e⟩ := hz
    obtain rfl : z' = z := OnePoint.coe_injective e
    have h0 := (N36_2Fin.H_sub hz').2
    have h6 : DifferentiableAt ℂ l.liftMap (-z'⁻¹) := hdiff _ ⟨_,inv_memH hz',rfl⟩ (OnePoint.coe_ne_infty _)
    have h7 : (nl l).liftMap =ᶠ[𝓝 z'] fun w => -l.liftMap (-w⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with w hw
      exact liftMap_nl h (N36_2Fin.H_sub hw)
    have h8 : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z' := (differentiableAt_inv h0).neg
    have h9 : DifferentiableAt ℂ (fun w => -l.liftMap (-w⁻¹)) z' := (h6.comp z' h8).neg
    exact h9.congr_of_eventuallyEq h7
  · intro x hx
    obtain ⟨w,hw,e⟩ := h2 (mh hx)
    refine ⟨-w,mem_image_of_mem _ hw,?_⟩
    show pt (pk (-w)) = nS (l.chart (exchange x))
    rw [pk_neg,←e]; rfl
  · exact nS.continuous.comp_continuousOn (h3.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
  · rw [room_nl,←nS.image_closure]
    exact (nS.injective.injOn.bijOn_image).comp (h4.comp (bij_exchange N3_2.mapsTo_exchange))
  · have hi : ContinuousOn (fun z : ℂ => -z⁻¹) (closure H \ {0}) := fun z hz => (continuousAt_inv₀ hz.2).neg.continuousWithinAt
    have h6 : ContinuousOn (fun q : ℂ × ℂ => ((-q.1⁻¹,-q.2⁻¹) : ℂ × ℂ)) {z | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2} :=
      (hi.comp continuousOn_fst fun q hq => hq.1).prodMk (hi.comp continuousOn_snd fun q hq => hq.2.1)
    refine (h5.1.comp h6 fun q hq => ⟨inv_mem hq.1,inv_mem hq.2.1,fun e => hq.2.2 (inv_injective (neg_injective e))⟩).add
      ((continuousOn_const.sub (arg_cont.comp continuousOn_fst fun q hq => hq.1)).sub (arg_cont.comp continuousOn_snd fun q hq => hq.2.1))
  · intro z hz w hw hzw
    obtain ⟨h6,h7⟩ := h5.2 _ (inv_mem hz) _ (inv_mem hw) fun e => hzw (inv_injective (neg_injective e))
    refine ⟨?_,?_⟩
    · rw [liftMap_nl h hz,liftMap_nl h hw]
      exact turn_nl hz.2 hw.2 hzw h6
    · show l.turn _ _ + _ = l.turn _ _ + _
      rw [h7]; ring

end IGBlueprint.Lib.N77_2Fin
