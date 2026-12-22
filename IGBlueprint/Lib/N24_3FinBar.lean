import IGBlueprint.Lib.N24_3FinCont

/-! # Node 24.3: the collar map on the closed disk and the image transition

`Bar f a h K` is the boundary-continuous coordinate change between the closed exterior charts of
`K` and of `f '' K`, read in the disk. It carries a transition `ψ` between two nested hulls to the
transition `stepI` between their images (`stepI_spec`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

theorem cis_eq_E (x : ℝ) : cis x = E x := (E_ofReal x).symm

theorem circle_E {y : ℂ} (hy : ‖y‖ = 1) : y = E (y.arg : ℝ) := by
  have h := Complex.norm_mul_exp_arg_mul_I y
  rw [hy,Complex.ofReal_one,one_mul] at h
  exact h.symm

/-- Local inverse of the covering at a circle point. -/
def lg (x₀ : ℝ) (y : ℂ) : ℂ := x₀ - Complex.I*Complex.log (y/E x₀)

theorem E_lg (x₀ : ℝ) {y : ℂ} (hy : y ≠ 0) : E (lg x₀ y) = y := by
  have h : lg x₀ y * Complex.I = x₀*Complex.I + Complex.log (y/E x₀) := by
    simp only [lg,sub_mul]
    rw [mul_right_comm,Complex.I_mul_I]; ring
  rw [E,h,Complex.exp_add,Complex.exp_log (div_ne_zero hy (E_ne _))]
  exact mul_div_cancel₀ _ (E_ne _)

theorem lg_self (x₀ : ℝ) : lg x₀ (E x₀) = x₀ := by simp [lg,div_self (E_ne _)]

theorem lg_cont (x₀ : ℝ) : ContinuousAt (lg x₀) (E x₀) := by
  unfold lg
  refine continuousAt_const.sub (continuousAt_const.mul (ContinuousAt.clog ?_ ?_))
  · exact continuousAt_id.div_const _
  · show E x₀/E x₀ ∈ _
    rw [div_self (E_ne _)]; exact Complex.one_mem_slitPlane

theorem lg_im (x₀ : ℝ) {y : ℂ} (hy : y ≠ 0) : Real.exp (-(lg x₀ y).im) = ‖y‖ := by
  rw [← norm_E,E_lg x₀ hy]

def Bar (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (K : Set ℂ) (y : ℂ) : ℂ :=
  if ‖y‖ < 1 then LL f K y else E (ell f a h K y.arg)

/-- The closed disk points whose exterior image is in the domain of the chart. -/
def Dom (U K : Set ℂ) : Set ℂ := {y | ‖y‖ ≤ 1 ∧ y ≠ 0 ∧ F K y ∈ U}

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ} (cl : Collar U C O h)
include c cl

section One
variable {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C)
include hK hKC

omit c in
theorem dom_circle {y : ℂ} (hy : ‖y‖ = 1) : y ∈ Dom U K :=
  ⟨hy.le,by rintro rfl; simp at hy,cl.KU hKC (hK.F_circle hy)⟩

theorem Bar_circle (x : ℝ) : Bar f a h K (E x) = E (ell f a h K x) := by
  have h1 : ‖E (x : ℂ)‖ = 1 := by simp [norm_E]
  rw [Bar,ite_eq_right (by rw [h1]; exact lt_irrefl _)]
  obtain ⟨n,hn⟩ := E_eq (circle_E h1).symm
  have h2 : (E (x : ℂ)).arg = x + n*(2*π) := by exact_mod_cast hn
  rw [h2]
  have hn1 : ell f a h K (x+n*(2*π)) = ell f a h K x + n*(2*π) := by
    have h3 : Function.Periodic (fun x => ell f a h K x - x) (2*π) := fun x => by
      show ell f a h K (x+2*π) - (x+2*π) = ell f a h K x - x
      rw [ell_add c cl hK hKC]; ring
    have h4 : ell f a h K (x+n*(2*π)) - (x+n*(2*π)) = ell f a h K x - x := h3.int_mul n x
    linarith
  rw [hn1]; push_cast
  rw [E_add,E_int,mul_one]

/-- Near the circle, `Bar` is read in the strip. -/
theorem Bar_E {ζ : ℂ} (h0 : 0 ≤ ζ.im) (hζ : ζ.im < h) : Bar f a h K (E ζ) = E (Lam f a h K ζ) := by
  rcases h0.eq_or_lt with h1 | h1
  · have hre : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext (by simp) (by simp [← h1])
    rw [← hre,Bar_circle c cl hK hKC,Lam_ofReal c cl hK hKC]
  · rw [Bar,ite_eq_left (by rw [norm_E]; exact Real.exp_lt_one_iff.2 (by linarith)),(Lam_spec c cl hK hKC).exp ζ ⟨h1,hζ⟩]

theorem Bar_lt {y : ℂ} (hy : y ∈ Dom U K) (h1 : ‖y‖ < 1) : f (F K y) ∈ ext (f '' K) ∧ Bar f a h K y = LL f K y ∧
    Bar f a h K y ∈ (puncDisc : Set ℂ) := by
  have h2 := (c.ext_iff hK (cl.KU hKC) hy.2.2).2 (hK.F_mem (mem_punc.2 ⟨h1,hy.2.1⟩))
  have h3 : Bar f a h K y = LL f K y := ite_eq_left h1
  exact ⟨h2,h3,h3 ▸ (c.hull hK (cl.KU hKC)).J_mem h2⟩

theorem F_Bar {y : ℂ} (hy : y ∈ Dom U K) : F (f '' K) (Bar f a h K y) = f (F K y) := by
  rcases hy.1.lt_or_eq with h1 | h1
  · obtain ⟨h2,h3,-⟩ := Bar_lt c cl hK hKC hy h1
    rw [h3]; exact (c.hull hK (cl.KU hKC)).F_J h2
  · have h2 := F_Lam c cl hK hKC (a := a) (ζ := (y.arg : ℝ)) (by simp) (by simpa using cl.pos)
    rw [← circle_E h1,Lam_ofReal c cl hK hKC,← Bar_circle c cl hK hKC,← circle_E h1] at h2
    exact h2

theorem Bar_mem {y : ℂ} (hy : y ∈ Dom U K) : Bar f a h K y ∈ Dom V (f '' K) ∧ (‖Bar f a h K y‖ < 1 ↔ ‖y‖ < 1) := by
  have h0 := F_Bar c cl hK hKC (a := a) hy
  rcases hy.1.lt_or_eq with h1 | h1
  · obtain ⟨-,-,h3⟩ := Bar_lt c cl hK hKC (a := a) hy h1
    have h4 := mem_punc.1 h3
    exact ⟨⟨h4.1.le,h4.2,by rw [h0]; exact c.fmem hy.2.2⟩,iff_of_true h4.1 h1⟩
  · have h2 : ‖Bar f a h K y‖ = 1 := by rw [circle_E h1,Bar_circle c cl hK hKC]; simp [norm_E]
    exact ⟨⟨h2.le,by rintro h; simp [h] at h2,by rw [h0]; exact c.fmem hy.2.2⟩,by rw [h1,h2]⟩

theorem Bar_cont : ContinuousOn (Bar f a h K) (Dom U K) := by
  intro y hy
  rcases hy.1.lt_or_eq with h1 | h1
  · have hp : y ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨h1,hy.2.1⟩
    have h2 := (Bar_lt c cl hK hKC (a := a) hy h1).1
    have hF := (hK.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hp)).continuousAt
    have hf : ContinuousAt f (F K y) := (c.fd.continuousOn _ hy.2.2).continuousAt (c.oU.mem_nhds hy.2.2)
    have hJ : ContinuousAt (J (f '' K)) (f (F K y)) :=
      ((c.hull hK (cl.KU hKC)).J_diff.differentiableAt ((c.hull hK (cl.KU hKC)).isOpen_ext.mem_nhds h2)).continuousAt
    have h3 : ContinuousAt (LL f K) y := hJ.comp (f := fun v => f (F K v)) (hf.comp hF)
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with v hv
    exact (ite_eq_left hv).symm
  · set x₀ := y.arg
    have hyE : y = E x₀ := circle_E h1
    have hlg : ContinuousAt (lg x₀) y := hyE ▸ lg_cont x₀
    have hself : lg x₀ y = x₀ := by rw [hyE]; exact lg_self x₀
    have hL : ContinuousAt (Lam f a h K) (lg x₀ y) := by
      rw [hself]
      exact ((Lam_spec c cl hK hKC).diff.differentiableAt ((isOpen_T h).mem_nhds (ofReal_mem_T cl.pos _))).continuousAt
    have h2 : ContinuousAt (fun v => E (Lam f a h K (lg x₀ v))) y := E_cont.continuousAt.comp (hL.comp hlg)
    have h3 : ∀ᶠ v in 𝓝[Dom U K] y, Bar f a h K v = E (Lam f a h K (lg x₀ v)) := by
      have h4 : ∀ᶠ v in 𝓝 y, (lg x₀ v).im < h := (Complex.continuous_im.continuousAt.comp hlg).eventually
        (Iio_mem_nhds (by show (lg x₀ y).im < h; rw [hself]; simpa using cl.pos))
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4,self_mem_nhdsWithin] with v hv hvD
      have h5 := lg_im x₀ hvD.2.1
      have h6 : 0 ≤ (lg x₀ v).im := by
        have : Real.exp (-(lg x₀ v).im) ≤ 1 := by rw [h5]; exact hvD.1
        linarith [Real.exp_le_one_iff.1 this]
      conv_lhs => rw [← E_lg x₀ hvD.2.1]
      exact Bar_E c cl hK hKC h6 hv
    exact h2.continuousWithinAt.congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin hy)

theorem Bar_symm {C' O' : Set ℂ} {h' : ℝ} (cl' : Collar V C' O' h') (hKC' : f '' K ⊆ C') {y : ℂ} (hy : y ∈ Dom U K) :
    Bar g (fun z => -a (f z)) h' (f '' K) (Bar f a h K y) = y := by
  have hK' := c.hull hK (cl.KU hKC)
  have hb := Bar_mem c cl hK hKC (a := a) hy
  rcases hy.1.lt_or_eq with h1 | h1
  · have h2 := F_Bar c cl hK hKC (a := a) hy
    rw [Bar,ite_eq_left (hb.2.2 h1),LL,h2,c.image_image (cl.KU hKC),c.gf hy.2.2,hK.J_F (mem_punc.2 ⟨h1,hy.2.1⟩)]
  · rw [circle_E h1,Bar_circle c cl hK hKC,Bar_circle c.symm cl' hK' hKC',ell_symm c cl hK hKC cl' hKC']

end One

omit c cl

/-- A transition between nested hulls, continuous on the closed disk. -/
structure Trans (K K₂ : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  cont : ContinuousOn ψ (closedBall 0 1)
  maps : ∀ y : ℂ, ‖y‖ < 1 → ‖ψ y‖ < 1
  zero : ψ 0 = 0
  ne : ∀ y : ℂ, ‖y‖ ≤ 1 → y ≠ 0 → ψ y ≠ 0
  rel : ∀ y : ℂ, ‖y‖ ≤ 1 → y ≠ 0 → F K (ψ y) = F K₂ y

theorem Trans.le {K K₂ : Set ℂ} {ψ : ℂ → ℂ} (t : Trans K K₂ ψ) {y : ℂ} (hy : ‖y‖ ≤ 1) : ‖ψ y‖ ≤ 1 := by
  have h1 : MapsTo ψ (closure (ball 0 1)) (closure (ball 0 1)) :=
    MapsTo.closure_of_continuousOn (fun y hy => by simpa using t.maps y (by simpa using hy))
      (by rw [closure_ball _ one_ne_zero]; exact t.cont)
  rw [closure_ball _ one_ne_zero] at h1
  simpa using h1 (show y ∈ closedBall 0 1 by simpa using hy)

theorem Trans.eq_J {K K₂ : Set ℂ} {ψ : ℂ → ℂ} (hK : Hull K) (t : Trans K K₂ ψ) {y : ℂ}
    (hy : y ∈ (puncDisc : Set ℂ)) : ψ y = J K (F K₂ y) := by
  have h1 := mem_punc.1 hy
  rw [← t.rel y h1.1.le h1.2,hK.J_F (mem_punc.2 ⟨t.maps y h1.1,t.ne y h1.1.le h1.2⟩)]

theorem Trans.diff {K K₂ : Set ℂ} {ψ : ℂ → ℂ} (hK : Hull K) (hK₂ : Hull K₂) (t : Trans K K₂ ψ) :
    DifferentiableOn ℂ ψ (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc : ContinuousAt ψ 0 := (t.cont 0 (by simp)).continuousAt (closedBall_mem_nhds 0 one_pos)
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds h0)).1 ⟨?_,hc⟩
  intro y hy
  have hp : y ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨by simpa using hy.1,hy.2⟩
  have hF := hK₂.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hp)
  have h1 := mem_punc.1 hp
  have hJ : DifferentiableAt ℂ (J K) (F K₂ y) := by
    refine hK.J_diff.differentiableAt (hK.isOpen_ext.mem_nhds ?_)
    rw [← t.rel y h1.1.le h1.2]
    exact hK.F_mem (mem_punc.2 ⟨t.maps y h1.1,t.ne y h1.1.le h1.2⟩)
  refine ((hJ.comp y hF).congr_of_eventuallyEq ?_).differentiableWithinAt
  exact eventuallyEq_of_mem (N21_3.isOpen_puncDisc.mem_nhds hp) fun v hv => t.eq_J hK hv

/-- The image transition. -/
def stepI (f g : ℂ → ℂ) (a : ℂ → ℝ) (h h' : ℝ) (K K₂ : Set ℂ) (ψ : ℂ → ℂ) (x : ℂ) : ℂ :=
  if x = 0 then 0 else if ‖x‖ < 1 then J (f '' K) (F (f '' K₂) x) else
    Bar f a h K (ψ (Bar g (fun z => -a (f z)) h' (f '' K₂) x))

section Two
variable {C' O' : Set ℂ} {h' : ℝ} (cl' : Collar V C' O' h') {K K₂ : Set ℂ} (hK : Hull K) (hK₂ : Hull K₂) (hs : K ⊆ K₂)
  (hKC : K₂ ⊆ C) (hKC' : f '' K₂ ⊆ C') {ψ : ℂ → ℂ} (t : Trans K K₂ ψ)
include c cl cl' hK hK₂ hs hKC hKC' t

theorem stepI_dom {x : ℂ} (hx : x ∈ Dom V (f '' K₂)) :
    let y := Bar g (fun z => -a (f z)) h' (f '' K₂) x
    y ∈ Dom U K₂ ∧ ψ y ∈ Dom U K ∧ stepI f g a h h' K K₂ ψ x = Bar f a h K (ψ y) ∧
      F (f '' K) (stepI f g a h h' K K₂ ψ x) = F (f '' K₂) x := by
  intro y
  have hK' := c.hull hK (hs.trans (cl.KU hKC))
  have hK₂' := c.hull hK₂ (cl.KU hKC)
  have h1 := Bar_mem c.symm cl' hK₂' hKC' (a := fun z => -a (f z)) hx
  rw [c.image_image (cl.KU hKC)] at h1
  have hy : y ∈ Dom U K₂ := h1.1
  have hψ : ψ y ∈ Dom U K := ⟨t.le hy.1,t.ne y hy.1 hy.2.1,by rw [t.rel y hy.1 hy.2.1]; exact hy.2.2⟩
  have hF : f (F K₂ y) = F (f '' K₂) x := by
    have h2 := F_Bar c.symm cl' hK₂' hKC' (a := fun z => -a (f z)) hx
    rw [c.image_image (cl.KU hKC)] at h2
    rw [h2,c.fg hx.2.2]
  have h3 := F_Bar c cl hK (hs.trans hKC) (a := a) hψ
  rw [t.rel y hy.1 hy.2.1,hF] at h3
  have h4 : stepI f g a h h' K K₂ ψ x = Bar f a h K (ψ y) := by
    rw [stepI,ite_eq_right hx.2.1]
    split_ifs with hx1
    · have h5 := Bar_lt c cl hK (hs.trans hKC) (a := a) hψ (t.maps y (h1.2.2 hx1))
      rw [← h3,hK'.J_F h5.2.2]
    · rfl
  exact ⟨hy,hψ,h4,by rw [h4]; exact h3⟩

omit cl' hK hKC' t in
theorem F₂_mem {x : ℂ} (hx : x ∈ (puncDisc : Set ℂ)) : F (f '' K₂) x ∈ ext (f '' K) :=
  ext_anti (image_mono hs) ((c.hull hK₂ (cl.KU hKC)).F_mem hx)

/-- **The image transition.** -/
theorem stepI_spec : Trans (f '' K) (f '' K₂) (stepI f g a h h' K K₂ ψ) := by
  have hK' := c.hull hK (hs.trans (cl.KU hKC))
  have hK₂' := c.hull hK₂ (cl.KU hKC)
  have hin : ∀ x ∈ (puncDisc : Set ℂ), stepI f g a h h' K K₂ ψ x = J (f '' K) (F (f '' K₂) x) := fun x hx => by
    have h1 := mem_punc.1 hx
    rw [stepI,ite_eq_right h1.2,ite_eq_left h1.1]
  have hinp : ∀ x ∈ (puncDisc : Set ℂ), stepI f g a h h' K K₂ ψ x ∈ (puncDisc : Set ℂ) := fun x hx => by
    rw [hin x hx]; exact hK'.J_mem (F₂_mem c cl hK₂ hs hKC hx)
  have hz : stepI f g a h h' K K₂ ψ 0 = 0 := ite_eq_left rfl
  have hcirc : ∀ x : ℂ, ‖x‖ = 1 → x ∈ Dom V (f '' K₂) := fun x hx => dom_circle cl' hK₂' hKC' hx
  refine ⟨?_,?_,hz,?_,?_⟩
  · intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    rcases hx1.lt_or_eq with h1 | h1
    · rcases eq_or_ne x 0 with rfl | h0
      · refine ContinuousAt.continuousWithinAt (continuousAt_iff_punctured_nhds.2 ?_)
        rw [hz]
        have h2 : Tendsto (F (f '' K₂)) (𝓝[≠] 0) (cocompact ℂ) := by
          have h3 : ∀ᶠ x : ℂ in 𝓝[≠] 0, x ∈ (puncDisc : Set ℂ) := by
            filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with x h4 h5
            exact mem_punc.2 ⟨by simpa using h5,h4⟩
          rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
          have h4 : Tendsto (fun x : ℂ => Real.exp (capOf (f '' K₂))*‖x‖⁻¹ - 5*Real.exp (capOf (f '' K₂))) (𝓝[≠] 0) atTop :=
            tendsto_atTop_add_const_right _ _ ((tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atTop
              (Real.exp_pos _))
          refine tendsto_atTop_mono' _ ?_ h4
          filter_upwards [h3] with x hx
          have h5 := mem_punc.1 hx
          have h6 := hK₂'.F_est h5.1.le h5.2
          have h7 := norm_sub_norm_le ((Real.exp (capOf (f '' K₂)) : ℂ)/x) (F (f '' K₂) x)
          rw [norm_sub_rev,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,div_eq_mul_inv] at h7
          show _ ≤ ‖F (f '' K₂) x‖
          linarith
        refine ((hK'.J_tendsto_inf).comp h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with x h4 h5
        exact (hin x (mem_punc.2 ⟨by simpa using h5,h4⟩)).symm
      · have hp : x ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨h1,h0⟩
        have hF := (hK₂'.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hp)).continuousAt
        have hJ := (hK'.J_diff.differentiableAt (hK'.isOpen_ext.mem_nhds
          (F₂_mem c cl hK₂ hs hKC hp))).continuousAt
        refine ((hJ.comp hF).congr ?_).continuousWithinAt
        filter_upwards [N21_3.isOpen_puncDisc.mem_nhds hp] with v hv using (hin v hv).symm
    · have hxD := hcirc x h1
      have hB' : ContinuousOn (Bar g (fun z => -a (f z)) h' (f '' K₂)) (Dom V (f '' K₂)) :=
        Bar_cont c.symm cl' hK₂' hKC'
      have hcomp : ContinuousOn (fun x => Bar f a h K (ψ (Bar g (fun z => -a (f z)) h' (f '' K₂) x))) (Dom V (f '' K₂)) := by
        refine (Bar_cont c cl hK (hs.trans hKC)).comp (t.cont.comp hB' fun x hx => ?_) fun x hx => ?_
        · simpa using (stepI_dom c cl cl' hK hK₂ hs hKC hKC' t (a := a) hx).1.1
        · exact (stepI_dom c cl cl' hK hK₂ hs hKC hKC' t (a := a) hx).2.1
      have h2 : ContinuousWithinAt (stepI f g a h h' K K₂ ψ) (Dom V (f '' K₂)) x :=
        (hcomp x hxD).congr (fun v hv => (stepI_dom c cl cl' hK hK₂ hs hKC hKC' t hv).2.2.1)
          (stepI_dom c cl cl' hK hK₂ hs hKC hKC' t hxD).2.2.1
      refine h2.mono_of_mem_nhdsWithin ?_
      have h0 : x ≠ 0 := by rintro rfl; simp at h1
      have h3 := (hK₂'.F_cont x ⟨hx,h0⟩).preimage_mem_nhdsWithin (c.oV.mem_nhds hxD.2.2)
      have h4 : closedBall (0 : ℂ) 1 \ {0} ∈ 𝓝[closedBall 0 1] x :=
        inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h0)
      filter_upwards [nhdsWithin_le_iff.2 h4 h3,h4] with v hv hv'
      exact ⟨by simpa using hv'.1,hv'.2,hv⟩
  · intro x hx
    rcases eq_or_ne x 0 with rfl | h0
    · rw [hz]; simp
    · exact (mem_punc.1 (hinp x (mem_punc.2 ⟨hx,h0⟩))).1
  · intro x hx h0
    rcases hx.lt_or_eq with h1 | h1
    · exact (mem_punc.1 (hinp x (mem_punc.2 ⟨h1,h0⟩))).2
    · obtain ⟨-,h2,h3,-⟩ := stepI_dom c cl cl' hK hK₂ hs hKC hKC' t (a := a) (hcirc x h1)
      rw [h3]; exact (Bar_mem c cl hK (hs.trans hKC) h2).1.2.1
  · intro x hx h0
    rcases hx.lt_or_eq with h1 | h1
    · have hp := mem_punc.2 ⟨h1,h0⟩
      rw [hin x hp,hK'.F_J (F₂_mem c cl hK₂ hs hKC hp)]
    · exact (stepI_dom c cl cl' hK hK₂ hs hKC hKC' t (hcirc x h1)).2.2.2

/-- Circle points opened by the image transition come from those opened by the transition. -/
theorem stepI_open {x : ℝ} (hx : ‖stepI f g a h h' K K₂ ψ (E (ell f a h K₂ x))‖ < 1) : ‖ψ (E x)‖ < 1 := by
  have hK₂' := c.hull hK₂ (cl.KU hKC)
  have h1 : ‖E (ell f a h K₂ x : ℂ)‖ = 1 := by simp [norm_E]
  obtain ⟨-,h2,h3,-⟩ := stepI_dom c cl cl' hK hK₂ hs hKC hKC' t (a := a) (dom_circle cl' hK₂' hKC' h1)
  rw [h3,(Bar_mem c cl hK (hs.trans hKC) h2).2,Bar_circle c.symm cl' hK₂' hKC',ell_symm c cl hK₂ hKC cl' hKC'] at hx
  exact hx

/-- Values of the image transition on the circle. -/
theorem stepI_circle (x : ℝ) : stepI f g a h h' K K₂ ψ (E (ell f a h K₂ x)) = Bar f a h K (ψ (E x)) := by
  have hK₂' := c.hull hK₂ (cl.KU hKC)
  have h1 : ‖E (ell f a h K₂ x : ℂ)‖ = 1 := by simp [norm_E]
  obtain ⟨-,-,h3,-⟩ := stepI_dom c cl cl' hK hK₂ hs hKC hKC' t (a := a) (dom_circle cl' hK₂' hKC' h1)
  rw [h3,Bar_circle c.symm cl' hK₂' hKC',ell_symm c cl hK₂ hKC cl' hKC']

end Two

end IGBlueprint.Lib.N24_3Fin
