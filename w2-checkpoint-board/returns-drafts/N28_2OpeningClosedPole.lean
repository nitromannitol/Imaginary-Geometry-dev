import IGBlueprint.Lib.N28_2ActualOpeningChargedHit
import IGBlueprint.Lib.N29_1OpeningClearance

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N28_2

/-- On the actual first opening-radius cut the closed inverse
coordinate stays bounded, including at the terminal capacity.
The source path cannot hit the Möbius pole: the continuous
cross-multiplied norm inequality would have to take an intermediate
positive value before reaching its strictly positive pole value. -/
theorem opening_closed_pole_clear {o : Opening} {r : Radial}
    (hR : 0<o.R) (hz : 0<o.z.im)
    (hTip : r.tip 0=o.f 0)
    (hCont : ContinuousOn r.tip (Icc 0 (o.time r)))
    (hEnd : ‖o.inv (r.tip (o.time r))‖=o.R) :
    0<o.time r ∧
      (∀ t∈Icc 0 (o.time r),r.tip t≠o.poleImage) ∧
      ContinuousOn (fun t=>o.inv (r.tip t)) (Icc 0 (o.time r)) ∧
      o.inv (r.tip 0)=0 := by
  let τ := o.time r
  have hInit := N29_1.opening_inv_f_real o hz 0
  have h0 : o.inv (r.tip 0)=0 := by rw [hTip];exact hInit.2
  have hStart : r.tip 0≠o.poleImage := by rw [hTip];exact hInit.1
  have hτ : 0<τ := by
    apply lt_of_le_of_ne (zero_le _)
    intro he
    have he' : τ=0 := he.symm
    change ‖o.inv (r.tip τ)‖=o.R at hEnd
    rw [he',h0,norm_zero] at hEnd
    linarith
  have hBound (t : ℝ≥0) (ht : t≤τ) : ‖o.inv (r.tip t)‖≤o.R := by
    rcases ht.lt_or_eq with hlt|he
    · by_contra h
      have hmem : t∈{v|o.R≤‖o.inv (r.tip v)‖} := (lt_of_not_ge h).le
      have hInf : τ≤t := csInf_le (OrderBot.bddBelow _) hmem
      exact hlt.not_ge hInf
    · subst t
      exact hEnd.le
  let f := fun t=>‖r.tip t*star o.z-o.poleImage*o.z‖-o.R*‖r.tip t-o.poleImage‖
  have hfc : ContinuousOn f (Icc 0 τ) :=
    (((hCont.mul continuousOn_const).sub continuousOn_const).norm).sub
      (((hCont.sub continuousOn_const).norm).const_mul o.R)
  have hNonpos (t : ℝ≥0) (ht : t∈Icc 0 τ) (hne : r.tip t≠o.poleImage) : f t≤0 := by
    have h := hBound t ht.2
    rw [Opening.inv,norm_div,div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))] at h
    dsimp [f]
    linarith
  have hM : 0<‖o.poleImage*star o.z-o.poleImage*o.z‖ := by
    apply norm_pos_iff.2
    rw [←mul_sub]
    unfold Opening.poleImage
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) ?_) ?_
    · exact star_ne_zero.2 (fun he=>by simp [he] at hz)
    · exact fun he=>by simp [he] at hz
    · intro he
      have him := congrArg Complex.im (sub_eq_zero.1 he)
      simp at him
      linarith
  have hClear (t : ℝ≥0) (ht : t∈Icc 0 τ) : r.tip t≠o.poleImage := by
    intro he
    have hft : f t=‖o.poleImage*star o.z-o.poleImage*o.z‖ := by simp [f,he]
    let m := ‖o.poleImage*star o.z-o.poleImage*o.z‖/2
    have hm : 0<m := half_pos hM
    have hf0 := hNonpos 0 ⟨le_rfl,hτ.le⟩ hStart
    have hm' : m∈Icc (f 0) (f t) := ⟨hf0.trans hm.le,by rw [hft];exact half_le_self hM.le⟩
    obtain ⟨v,hv,hfv⟩ := intermediate_value_Icc (zero_le t)
      (hfc.mono (Icc_subset_Icc le_rfl ht.2)) hm'
    have hv' : v∈Icc 0 τ := Icc_subset_Icc le_rfl ht.2 hv
    have hvClear : r.tip v≠o.poleImage := by
      intro he'
      have h := hfv
      simp [f,he',m] at h
      linarith
    have h := hNonpos v hv' hvClear
    linarith
  refine ⟨hτ,hClear,?_,h0⟩
  exact ((hCont.mul continuousOn_const).sub continuousOn_const).div
    (hCont.sub continuousOn_const) (fun t ht=>sub_ne_zero.2 (hClear t ht))

end IGBlueprint.Lib.N28_2
