import IGBlueprint.Lib.N59_2StraightSegment

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N59_2

/-- A far upper-half-plane point can be joined to a farther positive
real access by a simple path outside the same ball: rise vertically,
move horizontally, and descend along the real access ray. -/
theorem exists_far_connector {U : Set ℂ} {R q : ℝ} {w : ℂ}
    (hR : 0<R) (hfar : ∀ z∈H,R<‖z‖ → z∈U)
    (hw : w∈H) (hwR : R<‖w‖) (hqR : R<q) (hqw : w.re<q) :
    ∃ C : Curve,C.Simple ∧ C.start=pt w ∧ C.finish=realPt q ∧
      C.trace⊆pt '' U∪{realPt q} ∧ C.trace⊆pt '' {z : ℂ | R<‖z‖} := by
  let M := max R ‖w‖+1
  have hMR : R<M := by dsimp [M]; linarith [le_max_left R ‖w‖]
  have hMw : w.im<M := by dsimp [M]; linarith [(abs_im_le_norm w).trans (le_max_right R ‖w‖),le_abs_self w.im]
  have hM0 : 0<M := hR.trans hMR
  have hq0 : 0<q := hR.trans hqR
  let a : ℂ := (w.re:ℂ)+(M:ℝ)*I
  let b : ℂ := (q:ℂ)+(M:ℝ)*I
  have ha_re : a.re=w.re := by simp [a]
  have ha_im : a.im=M := by simp [a]
  have hb_re : b.re=q := by simp [b]
  have hb_im : b.im=M := by simp [b]
  have hwa : w≠a := by intro he; have hh := congrArg Complex.im he; rw [ha_im] at hh; exact hMw.ne hh
  have hab : a≠b := by intro he; have hh := congrArg Complex.re he; rw [ha_re,hb_re] at hh; exact hqw.ne hh
  have hbq : b≠(q:ℂ) := by intro he; have hh := congrArg Complex.im he; rw [hb_im,Complex.ofReal_im] at hh; exact hM0.ne' hh
  obtain ⟨C₁,h₁,h₁s,h₁f,h₁t⟩ := exists_straight_segment_curve hwa
  obtain ⟨C₂,h₂,h₂s,h₂f,h₂t⟩ := exists_straight_segment_curve hab
  obtain ⟨C₃,h₃,h₃s,h₃f,h₃t⟩ := exists_straight_segment_curve hbq
  have h12 : C₁.finish=C₂.start := h₁f.trans h₂s.symm
  have h23 : C₂.finish=C₃.start := h₂f.trans h₃s.symm
  have hC₁ {z : Sph} (hz : z∈C₁.trace) : ∃ p : ℂ,pt p=z ∧ p.re=w.re ∧ w.im≤p.im ∧ p.im≤M := by
    rw [h₁t] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    refine ⟨w+(t:ℂ)*(a-w),rfl,?_,?_,?_⟩
    · simp [add_re,mul_re,sub_re,ha_re]
    · simp only [add_im,mul_im,ofReal_re,sub_im,ha_im,ofReal_im,zero_mul,add_zero]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hMw.le)]
    · simp only [add_im,mul_im,ofReal_re,sub_im,ha_im,ofReal_im,zero_mul,add_zero]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hMw.le)]
  have hC₂ {z : Sph} (hz : z∈C₂.trace) : ∃ p : ℂ,pt p=z ∧ p.im=M := by
    rw [h₂t] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨_,rfl,by simp [add_im,mul_im,sub_im,ha_im,hb_im]⟩
  have hC₃ {z : Sph} (hz : z∈C₃.trace) : ∃ p : ℂ,pt p=z ∧ p.re=q ∧ 0≤p.im ∧ p.im≤M := by
    rw [h₃t] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    refine ⟨b+(t:ℂ)*((q:ℂ)-b),rfl,?_,?_,?_⟩
    · simp [add_re,mul_re,sub_re,hb_re]
    · simp only [add_im,mul_im,ofReal_re,sub_im,ofReal_im,hb_im,zero_sub,zero_mul,add_zero]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hM0.le]
    · simp only [add_im,mul_im,ofReal_re,sub_im,ofReal_im,hb_im,zero_sub,zero_mul,add_zero]
      nlinarith [mul_nonneg ht.1 hM0.le]
  have hdis12 : C₁.trace∩C₂.trace={C₁.finish} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      obtain ⟨p,hp,hpRe,hpIm,hpM⟩ := hC₁ hz.1
      obtain ⟨v,hv,hvIm⟩ := hC₂ hz.2
      have hpv : p=v := OnePoint.coe_injective (hp.trans hv.symm)
      have he : p=a := by
        apply Complex.ext
        · exact hpRe.trans ha_re.symm
        · rw [hpv,hvIm,ha_im]
      rw [←hp,he,h₁f]
      exact mem_singleton _
    · rintro _ rfl
      refine ⟨⟨1,unitInterval.one_mem,rfl⟩,?_⟩
      rw [h12]
      exact ⟨0,unitInterval.zero_mem,rfl⟩
  have hdis23 : C₂.trace∩C₃.trace={C₂.finish} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      obtain ⟨p,hp,hpIm⟩ := hC₂ hz.1
      obtain ⟨v,hv,hvRe,hv0,hvM⟩ := hC₃ hz.2
      have hpv : p=v := OnePoint.coe_injective (hp.trans hv.symm)
      have he : p=b := by
        apply Complex.ext
        · rw [hpv,hvRe,hb_re]
        · rw [hpIm,hb_im]
      rw [←hp,he,h₂f]
      exact mem_singleton _
    · rintro _ rfl
      refine ⟨⟨1,unitInterval.one_mem,rfl⟩,?_⟩
      rw [h23]
      exact ⟨0,unitInterval.zero_mem,rfl⟩
  have hdis13 : Disjoint C₁.trace C₃.trace := by
    apply disjoint_left.2
    intro z hz₁ hz₃
    obtain ⟨p,hp,hpRe,_,_⟩ := hC₁ hz₁
    obtain ⟨v,hv,hvRe,_,_⟩ := hC₃ hz₃
    have hpv : p=v := OnePoint.coe_injective (hp.trans hv.symm)
    rw [hpv,hvRe] at hpRe
    exact hqw.ne' hpRe
  have hJ := simple_join_trace h₁ h₂ h12 hdis12
  have hJ3 : (Curve.join C₁ C₂).trace∩C₃.trace={(Curve.join C₁ C₂).finish} := by
    rw [hJ.2.2.2,hJ.2.2.1,union_inter_distrib_right,hdis23,disjoint_iff_inter_eq_empty.1 hdis13,empty_union]
  let C := Curve.join (Curve.join C₁ C₂) C₃
  have hC := simple_join_trace hJ.1 h₃ (hJ.2.2.1.trans h23) hJ3
  have hCt : C.trace=C₁.trace∪C₂.trace∪C₃.trace := by change (Curve.join (Curve.join C₁ C₂) C₃).trace=_; rw [hC.2.2.2,hJ.2.2.2]
  have h₁far (z : Sph) (hz : z∈C₁.trace) : ∃ p : ℂ,pt p=z ∧ p∈H ∧ R<‖p‖ := by
    obtain ⟨p,hp,hpRe,hpIm,hpM⟩ := hC₁ hz
    have hw0 : 0<w.im := hw
    have hp0 : 0<p.im := hw0.trans_le hpIm
    have hnorm : ‖w‖≤‖p‖ := by
      have hsq : ‖w‖^2≤‖p‖^2 := by
        rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hpRe]
        nlinarith [mul_nonneg (sub_nonneg.2 hpIm) (add_nonneg hw0.le hp0.le)]
      nlinarith [norm_nonneg w,norm_nonneg p]
    exact ⟨p,hp,hp0,hwR.trans_le hnorm⟩
  have h₂far (z : Sph) (hz : z∈C₂.trace) : ∃ p : ℂ,pt p=z ∧ p∈H ∧ R<‖p‖ := by
    obtain ⟨p,hp,hpIm⟩ := hC₂ hz
    have hp0 : 0<p.im := by rwa [hpIm]
    exact ⟨p,hp,hp0,hMR.trans_le (by rw [←hpIm]; exact (le_abs_self p.im).trans (abs_im_le_norm p))⟩
  have h₃far (z : Sph) (hz : z∈C₃.trace) : ∃ p : ℂ,pt p=z ∧ 0≤p.im ∧ p.re=q ∧ R<‖p‖ := by
    obtain ⟨p,hp,hpRe,hp0,hpM⟩ := hC₃ hz
    exact ⟨p,hp,hp0,hpRe,hqR.trans_le (by rw [←hpRe]; exact (le_abs_self p.re).trans (abs_re_le_norm p))⟩
  refine ⟨C,hC.1,hC.2.1.trans (hJ.2.1.trans h₁s),hC.2.2.1.trans h₃f,?_,?_⟩
  · intro z hz
    rw [hCt] at hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨p,hp,hpH,hpR⟩ := h₁far z hz
      exact Or.inl ⟨p,hfar p hpH hpR,hp⟩
    · obtain ⟨p,hp,hpH,hpR⟩ := h₂far z hz
      exact Or.inl ⟨p,hfar p hpH hpR,hp⟩
    · obtain ⟨p,hp,hp0,hpRe,hpR⟩ := h₃far z hz
      rcases eq_or_lt_of_le hp0 with he|he
      · have h : p=(q:ℂ) := by apply Complex.ext <;> simp [hpRe,←he]
        exact Or.inr (hp.symm.trans (congrArg pt h))
      · exact Or.inl ⟨p,hfar p he hpR,hp⟩
  · intro z hz
    rw [hCt] at hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨p,hp,_,hpR⟩ := h₁far z hz; exact ⟨p,hpR,hp⟩
    · obtain ⟨p,hp,_,hpR⟩ := h₂far z hz; exact ⟨p,hpR,hp⟩
    · obtain ⟨p,hp,_,_,hpR⟩ := h₃far z hz; exact ⟨p,hpR,hp⟩

end IGBlueprint.Lib.N59_2
