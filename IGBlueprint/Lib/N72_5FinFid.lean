import IGBlueprint.Lib.N72_5FinSid
import IGBlueprint.Lib.N72_5FinEdg
import IGBlueprint.Lib.N72_5FinFld

/-!
# Node 72.5, the walks: the field of the walk is the passage field

`Pic.field_eq`: on the window `Vw` of the points of the half-plane whose coordinate is in the middle half disc, the field of the candidate is the
passage field of the pair in the chart of the walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N24_1Fin (poleLog)
open IGBlueprint.Lib.N47_2Fin (slitField)

/-! ### The coordinate of the half disc -/

section Zt

variable {x : ℝ}

theorem zt_diff {y : ℂ} (hy : 0 < y.im) : DifferentiableAt ℂ (zt x) y := by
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

theorem zt_inj : InjOn (zt x) {y | 0 < y.im} := fun y hy y' hy' e => by
  rw [zt_inv (x := x) (le_of_lt hy) (zt_up hy).2, e, ← zt_inv (le_of_lt hy') (zt_up hy').2]

/-- The coordinate of the chord. -/
theorem zt_sE {y : ℂ} (hy : 0 < y.im) : sE (zt x y) = -(y + x)⁻¹ ∧ -(sE (zt x y))⁻¹ = y + x := by
  have h1 := zt_inv (x := x) hy.le (zt_up hy).2
  have h2 : -(sE (zt x y))⁻¹ = y + x := by linear_combination -h1
  refine ⟨?_, h2⟩
  rw [← h2, inv_neg, inv_inv, neg_neg]

/-- The window of the walk. -/
def Vw (n : ℕ) (x : ℝ) : Window := win {y | 0 < y.im ∧ ‖zt x y‖ < (2 * rn n + 1) / 3}

theorem r2_lt (n : ℕ) : rn n < (2 * rn n + 1) / 3 ∧ (2 * rn n + 1) / 3 < 1 := by
  have h1 := rn_mem n
  constructor <;> linarith [h1.1, h1.2]

theorem points_Vw (n : ℕ) (x : ℝ) : points (Vw n x) = {y | 0 < y.im ∧ ‖zt x y‖ < (2 * rn n + 1) / 3} := by
  have h1 : ContinuousOn (zt x) {y | 0 < y.im} := fun y hy => (zt_diff hy).continuousAt.continuousWithinAt
  have h2 : IsOpen ({y : ℂ | 0 < y.im} ∩ zt x ⁻¹' ball 0 ((2 * rn n + 1) / 3)) := h1.isOpen_inter_preimage N1_1.isOpen_H isOpen_ball
  have h3 : {y : ℂ | 0 < y.im ∧ ‖zt x y‖ < (2 * rn n + 1) / 3} = {y : ℂ | 0 < y.im} ∩ zt x ⁻¹' ball 0 ((2 * rn n + 1) / 3) := by ext y; simp
  show interior _ = _
  rw [h3]; exact h2.interior_eq

theorem points_mid (n : ℕ) : points (nn n).middle.inside = {ζ | 0 < ζ.im ∧ ‖ζ‖ < (2 * rn n + 1) / 3} := by
  show points (hCap _) = _
  rw [N5_2Fin.points_hCap]
  ext ζ
  exact and_congr Iff.rfl mem_ball_zero_iff

end Zt

variable {p : ConeProfile} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ}

/-- The point of the disc. -/
def zz (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) (x : ℝ) (y : ℂ) : ℂ := (op p e l M c).f (Qm (ze e) l n (zt x y))

theorem Frm.mem_ov (h : Frm p e l M c n) {ζ : ℂ} (h1 : ζ ∈ cdisk 1) (h2 : 0 < ζ.im) :
    (op p e l M c).f (Qm (ze e) l n ζ) ∈ points (ovw (op p e l M c)) ∧
      (op p e l M c).inv ((op p e l M c).f (Qm (ze e) l n ζ)) = Qm (ze e) l n ζ := by
  have hz : 0 < (op p e l M c).z.im := h.pw.z_pos
  have hb : ζ ∈ ball (0 : ℂ) (1 / rn n) := mem_ball_zero_iff.2 (h1.2.trans_lt (one_lt_rn n))
  have hQ := h.sym.up ζ hb h2
  have hi := N24_1Fin.inv_f (o := (op p e l M c).toOpening) hz hQ.le
  refine ⟨?_, hi⟩
  rw [points_ovw h.tie.geo]
  refine ⟨N24_1Fin.f_mem_D (o := (op p e l M c).toOpening) hz hQ, N24_1Fin.f_ne_pole (o := (op p e l M c).toOpening) hz hQ.le, ?_⟩
  rw [hi]
  have h3 := h.win ζ h1
  exact ⟨by linarith [h3.1, h.pw.M_pos], by linarith [h3.2, h.pw.c_pos]⟩

theorem thw_eq (h : Frm p e l M c n) {ζ : ℂ} (h1 : ζ ∈ cdisk 1) (h2 : 0 < ζ.im) :
    thw (op p e l M c) ((op p e l M c).f (Qm (ze e) l n ζ)) = 3 * π / 2 + 2 * (pl e l n ζ).im := by
  unfold thw dw
  rw [(h.mem_ov h1 h2).2]
  show 2 * π - (0 + π / 2 - 2 * (pl e l n ζ).im) = _
  ring

/-- **The angle of the point of the disc is the one of the logarithm.** -/
theorem ang_eq (h : Frm p e l M c n) {ω : ℂ → ℝ} (h1 : ContinuousOn ω (points (ovw (op p e l M c))))
    (h2 : ∀ v ∈ points (ovw (op p e l M c)), ArgOf (ω v) v) (h3 : Tendsto ω (𝓝[points (ovw (op p e l M c))] 1) (𝓝 0))
    {ζ : ℂ} (hi : 0 < ζ.im) (hn : ‖ζ‖ < 1) : ω ((op p e l M c).f (Qm (ze e) l n ζ)) = (el e l n ζ).im := by
  have hz : 0 < (op p e l M c).z.im := h.pw.z_pos
  set s : Set ℂ := insert 0 {ζ | ‖ζ‖ < 1 ∧ 0 < ζ.im} with hs
  set D : ℂ → ℝ := fun ζ => if ζ = 0 then 0 else ω ((op p e l M c).f (Qm (ze e) l n ζ)) - (el e l n ζ).im with hD
  have hne : ∀ ζ : ℂ, 0 < ζ.im → ζ ≠ 0 := fun ζ hζ e => by rw [e] at hζ; simp at hζ
  have hcd : ∀ ζ : ℂ, ‖ζ‖ < 1 ∧ 0 < ζ.im → ζ ∈ cdisk 1 := fun ζ hζ => ⟨hζ.2.le, hζ.1.le⟩
  have hbR : ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ∈ ball (0 : ℂ) (1 / rn n) := fun ζ hζ => mem_ball_zero_iff.2 (hζ.trans (one_lt_rn n))
  have hfc : ∀ ζ ∈ cdisk 1, ContinuousWithinAt (fun ζ => (op p e l M c).f (Qm (ze e) l n ζ)) (cdisk 1) ζ := fun ζ hζ =>
    ((N24_1Fin.continuousOn_f hz).comp (h.sym.diff.continuousOn.mono fun v hv => mem_ball_zero_iff.2 (hv.2.trans_lt (one_lt_rn n)))
      fun v hv => h.im_nonneg hv) ζ hζ
  have hU : Convex ℝ {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im} := by
    have e1 : {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im} = ball 0 1 ∩ {ζ | 0 < ζ.im} := by ext ζ; simp
    rw [e1]; exact (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hUo : IsOpen {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im} := (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have h0c : (0 : ℂ) ∈ closure {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨((min (ε/2) (1/2) : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [min_le_right (ε/2) (1/2 : ℝ)]
    · simp; exact hε
    · rw [dist_eq_norm, zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [min_le_left (ε/2) (1/2 : ℝ)]
  have hpre : IsPreconnected s := hU.isPreconnected.subset_closure (subset_insert _ _) (insert_subset h0c subset_closure)
  have hf0 : (op p e l M c).f (Qm (ze e) l n 0) = 1 := by
    rw [h.sym.zero, N72_2Fin.Fo.f_zero hz]; rfl
  have hc : ContinuousOn D s := by
    rintro ζ (rfl | hζ)
    · have k1 : Tendsto (fun ζ => (op p e l M c).f (Qm (ze e) l n ζ)) (𝓝[{ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im}] 0) (𝓝[points (ovw (op p e l M c))] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := hfc 0 ⟨by simp, by simp⟩
          have h4 := this.tendsto
          rw [hf0] at h4
          exact h4.mono_left (nhdsWithin_mono _ hcd)
        · filter_upwards [self_mem_nhdsWithin] with ζ hζ using (h.mem_ov (hcd ζ hζ) hζ.2).1
      have k2 : Tendsto (fun ζ => (el e l n ζ).im) (𝓝[{ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im}] 0) (𝓝 0) := by
        have h4 := (Complex.continuous_im.continuousAt.comp (h.slt.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hbR 0 (by simp))))).tendsto
        simp only [Function.comp_apply, h.slt.zero, Complex.zero_im] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      have k3 := (h3.comp k1).sub k2
      rw [sub_zero] at k3
      show Tendsto D (𝓝[insert 0 _] 0) (𝓝 (D 0))
      have hD0 : D 0 = 0 := ite_eq_left rfl
      rw [hD0, nhdsWithin_insert, tendsto_sup]
      refine ⟨by rw [tendsto_pure_left]; intro u hu; rw [hD0]; exact mem_of_mem_nhds hu, k3.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact (ite_eq_right (hne ζ hζ.2)).symm
    · have k1 : ContinuousAt (fun ζ => ω ((op p e l M c).f (Qm (ze e) l n ζ)) - (el e l n ζ).im) ζ := by
        have h4 : ContinuousAt (fun ζ => (op p e l M c).f (Qm (ze e) l n ζ)) ζ :=
          (hfc ζ (hcd ζ hζ)).continuousAt (mem_of_superset (hUo.mem_nhds hζ) hcd)
        have h5 : ContinuousAt ω ((op p e l M c).f (Qm (ze e) l n ζ)) :=
          h1.continuousAt ((ovw (op p e l M c)).isOpen.mem_nhds (h.mem_ov (hcd ζ hζ) hζ.2).1)
        exact (ContinuousAt.comp (f := fun ζ => (op p e l M c).f (Qm (ze e) l n ζ)) h5 h4).sub
          (Complex.continuous_im.continuousAt.comp (h.slt.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hbR ζ hζ.1))))
      refine (k1.congr ?_).continuousWithinAt
      filter_upwards [hUo.mem_nhds hζ] with v hv
      exact (ite_eq_right (hne v hv.2)).symm
  have hint : ∀ ζ ∈ s, ∃ m : ℤ, D ζ = m * (2 * π) := by
    rintro ζ (rfl | hζ)
    · exact ⟨0, by rw [show D 0 = 0 from ite_eq_left rfl]; simp⟩
    · obtain ⟨m, hm⟩ := N63_7Fin.argOf_im (h2 _ (h.mem_ov (hcd ζ hζ) hζ.2).1) (exp_el_f h (hbR ζ hζ.1))
      exact ⟨m, by rw [show D ζ = _ from ite_eq_right (hne ζ hζ.2)]; exact hm⟩
  have := zero_of_int hpre hc hint (mem_insert _ _) (ite_eq_left rfl) (show ζ ∈ s from Or.inr ⟨hn, hi⟩)
  rw [show D ζ = _ from ite_eq_right (hne ζ hi)] at this
  linarith

end IGBlueprint.Lib.N72_5Fin
