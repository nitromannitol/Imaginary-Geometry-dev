import IGBlueprint.Lib.N72_5FinTrn
import IGBlueprint.Lib.N13_1FinIns

/-!
# Node 72.5, the walks: the chart of a walk

`fc ℓ x` is the chart of the cover in the coordinate of a walk which starts at `x`; `zt x y` is the point of the half disc of `y`. The argument of
the derivative is `A (zt y, zt y)`, with `A` from `exists_turn`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical ComplexConjugate Real

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest

attribute [-instance] curveTopology

/-- The chart of a walk. -/
def fc (ℓ : ℂ → ℂ) (x : ℝ) : SphereMap := Lc ℓ ∘ exchange ∘ translate (x : ℂ)

/-- The point of the half disc. -/
def zt (x : ℝ) (y : ℂ) : ℂ := mE (exchange (pt (y + x)))

/-- Arguments pass to limits. -/
theorem argOf_lim {ι : Type*} {l : Filter ι} [l.NeBot] {a : ι → ℝ} {u : ι → ℂ} {α : ℝ} {v : ℂ} (h : ∀ᶠ i in l, ArgOf (a i) (u i))
    (ha : Tendsto a l (𝓝 α)) (hu : Tendsto u l (𝓝 v)) (hv : v ≠ 0) : ArgOf α v := by
  refine ⟨hv, tendsto_nhds_unique (hu.congr' (h.mono fun i hi => hi.2)) ?_⟩
  have hc : Continuous cis := by unfold cis; fun_prop
  exact ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hu).mul (hc.continuousAt.tendsto.comp ha)

section Pt

variable {x : ℝ} {y : ℂ}

theorem zt_half (hy : 0 ≤ y.im) : exchange (pt (y + x)) ∈ closure half :=
  N3_2.mapsTo_exchange (N4_5.pt_mem_closure_half (by simpa using hy))

theorem zt_mem (hy : 0 ≤ y.im) : zt x y ∈ cdisk 1 := mE_mem (zt_half hy)

theorem zt_ne (hy : 0 ≤ y.im) : zt x y ≠ 0 := fun e => by
  have h1 := kE_mE (zt_half (x := x) hy)
  rw [show mE (exchange (pt (y + x))) = 0 from e] at h1
  have h2 : kE 0 = pt 0 := by unfold kE; rw [ite_eq_right Complex.I_ne_zero.symm, sE_eq, zero_div]
  rw [h2, ← N59_2Fin.exchange_pole] at h1
  exact OnePoint.coe_ne_infty _ (N7_1C.exchange_injective h1).symm

/-- The coordinate read off the half disc. -/
theorem zt_inv (hy : 0 ≤ y.im) (h1 : ‖zt x y‖ < 1) : y = -(sE (zt x y))⁻¹ - x := by
  have h2 := kE_mE (zt_half (x := x) hy)
  have hI : zt x y ≠ Complex.I := fun e => by rw [e, Complex.norm_I] at h1; exact lt_irrefl _ h1
  have h3 : pt (sE (zt x y)) = exchange (pt (y + x)) := by
    rw [← h2]; unfold kE; exact (ite_eq_right hI).symm
  have h4 := congrArg exchange h3
  rw [N3_2.exchange_exchange, N59_2Fin.exchange_of_ne (Slt.sE_ne (mem_ball_zero_iff.2 h1) (zt_ne hy))] at h4
  have h5 := OnePoint.coe_injective h4
  rw [h5]; ring

theorem zt_up (hy : 0 < y.im) : 0 < (zt x y).im ∧ ‖zt x y‖ < 1 := by
  have h0 : y + x ≠ 0 := fun e => by have := congrArg Complex.im e; simp at this; linarith
  have h1 : 0 < (-(y + x)⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    refine div_pos ?_ (Complex.normSq_pos.2 h0)
    simpa using hy
  obtain ⟨a, b, -⟩ := mE_open h1
  unfold zt
  rw [N59_2Fin.exchange_of_ne h0]
  exact ⟨a, b⟩

theorem zt_cont : ContinuousOn (zt x) {y | 0 ≤ y.im} :=
  mE_cont.comp ((N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (continuous_id.add continuous_const))).continuousOn) fun _ hy => zt_half hy

theorem zt_real {t : ℝ} (h1 : ‖zt x t‖ < 1) : (zt x t).im = 0 := by
  have hy : 0 ≤ (t : ℂ).im := by simp
  have h2 := zt_inv hy h1
  have h0 := zt_ne (x := x) hy
  have hb := mem_ball_zero_iff.2 h1
  have h3 : (sE (zt x t)) = -((t + x : ℝ) : ℂ)⁻¹ := by
    have h4 : -(sE (zt x t))⁻¹ = ((t + x : ℝ) : ℂ) := by push_cast; linear_combination -h2
    rw [← h4, inv_neg, neg_neg, inv_inv]
  have h4 : (sE (zt x t)).im = 0 := by rw [h3, ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_im]
  by_contra hne
  have := sym_sE.up _ hb (lt_of_le_of_ne (zt_mem hy).1 (Ne.symm hne))
  rw [h4] at this; exact lt_irrefl _ this

end Pt

namespace Slt

variable {R : ℝ} {ℓ : ℂ → ℂ} (h : Slt R ℓ) (x : ℝ)
include h

theorem fc_pt {y : ℂ} (hy : 0 ≤ y.im) (h1 : ‖zt x y‖ < 1) : fc ℓ x (pt y) = pt (-Complex.I / ℓ (zt x y)) :=
  cv_ne (h.ne_zero (mem_ball_zero_iff.2 h1) (zt_ne hy))

theorem fc_loc {y : ℂ} (hy : 0 < y.im) : localCoord (fc ℓ x) y = -Complex.I / ℓ (zt x y) := by
  show value (fc ℓ x (pt y)) = _
  rw [h.fc_pt x hy.le (zt_up hy).2]; rfl

omit h in
theorem move_half : (exchange ∘ translate (x : ℂ)) '' half = half := by
  rw [image_comp, show translate (x : ℂ) '' half = half from ?_, N13_1Fin.exch_half]
  refine Subset.antisymm (image_subset_iff.2 (N5_2L.translate_half (Complex.ofReal_im x))) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨pt (z - x), ⟨_, by show 0 < (z - x).im; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz, rfl⟩, by rw [N59_2Fin.translate_pt, sub_add_cancel]⟩

omit h in
theorem move_cl : MapsTo (exchange ∘ translate (x : ℂ)) (closure half) (closure half) :=
  (N3_2.mapsTo_exchange).comp ((N5_2L.translate_half (by simp)).closure (N5_2.continuous_translate _))

omit h in
theorem move_cont : Continuous (exchange ∘ translate (x : ℂ)) := N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _)

omit h in
theorem move_inj : Function.Injective (exchange ∘ translate (x : ℂ)) := by
  refine N7_1C.exchange_injective.comp fun a b e => ?_
  have hb : ∀ c : Sph, translate (-x : ℂ) (translate (x : ℂ) c) = c := fun c => by
    induction c using OnePoint.rec with
    | infty => rfl
    | coe z => show pt _ = pt _; congr 1; ring
  rw [← hb a, e, hb]

theorem fc_cont : ContinuousOn (fc ℓ x) (closure half) := h.cont.comp (move_cont x).continuousOn (move_cl x)

theorem fc_inj : InjOn (fc ℓ x) (closure half) := h.injO.comp (move_inj x).injOn (move_cl x)

omit h in
theorem fc_img : fc ℓ x '' half = Lc ℓ '' half := by
  unfold fc; rw [image_comp, move_half]

theorem open_img : IsOpen (Lc ℓ '' half) :=
  N47_2Fin.open_image N1_1.isOpen_half N17_2Comp.pole_not_mem_half (h.injO.mono subset_closure) fun _ hz => h.holo (N59_2Fin.mem_half.1 hz)

theorem fc_diff {y : ℂ} (hy : 0 < y.im) : DifferentiableAt ℂ (localCoord (fc ℓ x)) y := by
  have h1 : DifferentiableAt ℂ (fun v : ℂ => -Complex.I / ℓ (zt x v)) y := by
    have hz := zt_up (x := x) hy
    have hb : zt x y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz.2
    refine (differentiableAt_const _).div ?_ (h.ne_zero hb (zt_ne hy.le))
    refine (h.diff'.differentiableAt (isOpen_ball.mem_nhds hb)).comp (f := zt x) y ?_
    have h0 : y + x ≠ 0 := fun e => by have := congrArg Complex.im e; simp at this; linarith
    have h2 : 0 < (-(y + x)⁻¹).im := by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      refine div_pos ?_ (Complex.normSq_pos.2 h0)
      simpa using hy
    have h4 : DifferentiableAt ℂ (fun v : ℂ => -(v + x)⁻¹) y := by fun_prop (disch := exact h0)
    have h3 : DifferentiableAt ℂ (fun v : ℂ => mE (pt (-(v + x)⁻¹))) y :=
      DifferentiableAt.comp (g := fun v : ℂ => mE (pt v)) (f := fun v : ℂ => -(v + x)⁻¹) y (mE_diff h2) h4
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (show y ≠ -(x : ℂ) from fun e => h0 (by rw [e]; ring))] with v hv
    unfold zt
    rw [N59_2Fin.exchange_of_ne fun e => hv (eq_neg_of_add_eq_zero_left e)]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hy] with v hv using h.fc_loc x hv

theorem fc_chart : ChordChart (fc ℓ x) (Lc ℓ '' half) (fc ℓ x (pt 0)) (fc ℓ x pole) := by
  refine ⟨⟨⟨N1_2.isRegion_half, ⟨h.open_img, N1_2.isRegion_half.2.image _ (h.cont.mono subset_closure)⟩, ?_, (h.fc_cont x).mono subset_closure, ?_⟩, h.fc_cont x⟩, rfl, rfl⟩
  · rw [← fc_img (ℓ := ℓ) x]; exact ((h.fc_inj x).mono subset_closure).bijOn_image
  · intro z hz _; exact h.fc_diff x (N59_2Fin.mem_half.1 hz)

/-- **The argument of the derivative of the chart.** -/
theorem fc_lift {A : ℂ × ℂ → ℝ} (hA : ContinuousOn A (ball 0 1 ×ˢ ball 0 1))
    (hA1 : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ ζ' ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ζ' ≠ 0 → ζ ≠ ζ' →
      ArgOf (A (ζ, ζ')) ((-Complex.I / ℓ ζ' - -Complex.I / ℓ ζ) / (-(sE ζ')⁻¹ - -(sE ζ)⁻¹))) :
    Lift H (localCoord (fc ℓ x)) fun y => A (zt x y, zt x y) := by
  have hzc : ∀ {y : ℂ}, 0 < y.im → ContinuousAt (zt x) y := fun {y} hy =>
    zt_cont.continuousAt (mem_of_superset (N1_1.isOpen_H.mem_nhds hy) fun v (hv : 0 < v.im) => hv.le)
  have hb : ∀ {y : ℂ}, 0 < y.im → zt x y ∈ ball (0 : ℂ) 1 := fun {y} hy => mem_ball_zero_iff.2 (zt_up hy).2
  have hAt : ∀ {y : ℂ}, 0 < y.im → ContinuousAt A (zt x y, zt x y) := fun {y} hy =>
    hA.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hb hy, hb hy⟩)
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · exact (ContinuousAt.comp (f := fun y : ℂ => (zt x y, zt x y)) (hAt hy) ((hzc hy).prodMk (hzc hy))).continuousWithinAt
  · have hd := (h.fc_diff x hy).hasDerivAt
    have hinj : InjOn (localCoord (fc ℓ x)) H := fun a ha b hb' e => by
      rw [h.fc_loc x ha, h.fc_loc x hb'] at e
      refine OnePoint.coe_injective (h.fc_inj x (N4_5.pt_mem_closure_half (le_of_lt ha)) (N4_5.pt_mem_closure_half (le_of_lt hb')) ?_)
      show fc ℓ x (pt a) = fc ℓ x (pt b)
      rw [h.fc_pt x (le_of_lt ha) (zt_up ha).2, h.fc_pt x (le_of_lt hb') (zt_up hb').2, e]
    have hne : deriv (localCoord (fc ℓ x)) y ≠ 0 :=
      N68_4Fin.deriv_ne N1_1.isOpen_H (fun z hz => (h.fc_diff x hz).differentiableWithinAt) hinj hy
    have h2 : Tendsto (fun w => A (zt x y, zt x w)) (𝓝[≠] y) (𝓝 (A (zt x y, zt x y))) :=
      (ContinuousAt.comp (f := fun w : ℂ => (zt x y, zt x w)) (hAt hy) (continuousAt_const.prodMk (hzc hy))).tendsto.mono_left nhdsWithin_le_nhds
    refine argOf_lim ?_ h2 hd.tendsto_slope hne
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (N1_1.isOpen_H.mem_nhds hy)] with w hw hwH
    rw [slope_def_field, h.fc_loc x hwH, h.fc_loc x hy]
    have h3 := zt_inv (x := x) hy.le (zt_up hy).2
    have h4 := zt_inv (x := x) (le_of_lt hwH) (zt_up hwH).2
    have h5 : zt x y ≠ zt x w := fun e => hw (by rw [h4, ← e]; exact h3.symm)
    have h6 := hA1 _ (hb hy) _ (hb hwH) (zt_ne hy.le) (zt_ne (le_of_lt hwH)) h5
    have h7 : w - y = -(sE (zt x w))⁻¹ - -(sE (zt x y))⁻¹ := by linear_combination h4 - h3
    rw [h7]; exact h6

omit h in
/-- The argument at a real point which is not on the arc is zero. -/
theorem fc_edge {A : ℂ × ℂ → ℝ} (hA : ContinuousOn A (ball 0 1 ×ˢ ball 0 1)) (hA3 : ∀ t : ℝ, |t| < 1 → A (t, t) = 0) {t : ℝ}
    (ht : ‖zt x t‖ < 1) : A (zt x t, zt x t) = 0 ∧ Tendsto (fun y => A (zt x y, zt x y)) (𝓝[H] (t : ℂ)) (𝓝 (A (zt x t, zt x t))) := by
  have hb : zt x t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ht
  constructor
  · have e : zt x t = (((zt x t).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [zt_real ht])
    rw [e]; exact hA3 _ ((Complex.abs_re_le_norm _).trans_lt ht)
  · have h1 : ContinuousWithinAt (zt x) H (t : ℂ) := (zt_cont (t : ℂ) (by simp)).mono fun v (hv : 0 < v.im) => hv.le
    exact (hA.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hb, hb⟩)).tendsto.comp (h1.tendsto.prodMk_nhds h1.tendsto)

end Slt

end IGBlueprint.Lib.N72_5Fin
