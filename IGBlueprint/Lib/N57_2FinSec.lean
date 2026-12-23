import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N47_2FinLawUni
import IGBlueprint.Lib.N49_1FinTot

/-!
# Node 57.2: the secants of the lifted inverse chart

`dp W T`: the argument of the derivative of `ph W T`, which vanishes at the end of the cover. `ext_lift`: a lift of the argument on a convex set
extends to the points of the closure where the function is not zero. `exists_sig`: the lift of the secants of `ph` with the values `dp` on the
diagonal, on the closed half-plane; it is at most `π/2` for distant points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog radialCoverLog_spec)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N47_2FinLaw (Sec exists_sec near argMul argInv argDiv isOpen_H convex_H)

/-! ### Extension of a lift -/

theorem ext_lift {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U E : Set A} (hU : Convex ℝ U) (hUE : U ⊆ E) (hcl : E ⊆ closure U) {q : A → ℂ} (hq : ContinuousOn q E)
    {s : A → ℝ} (hs : ContinuousOn s U) (ha : ∀ x ∈ U, ArgOf (s x) (q x)) (h0 : ∀ x ∈ E, q x ≠ 0) :
    ∃ s', ContinuousOn s' E ∧ EqOn s' s U ∧ ∀ x ∈ E, ArgOf (s' x) (q x) := by
  have key : ∀ x ∈ E, ∃ y, Tendsto s (𝓝[U] x) (𝓝 y) := fun x hx => by
    have hqx := h0 x hx
    -- near `x` the quotient is in the right half-plane
    have h1 : ContinuousWithinAt (fun y => q y / q x) E x := (hq x hx).div_const _
    have h2 : {z : ℂ | 0 < z.re} ∈ 𝓝 (q x / q x) := by
      rw [div_self hqx]; exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (h1 h2)
    set V := ball x ε ∩ U
    have hVc : IsPreconnected V := ((convex_ball x ε).inter hU).isPreconnected
    have hre : ∀ y ∈ V, 0 < (q y / q x).re := fun y hy => hb ⟨hy.1, hUE hy.2⟩
    obtain ⟨p, hp⟩ : V.Nonempty := by
      have := _root_.mem_closure_iff.1 (hcl hx) _ isOpen_ball (mem_ball_self hε)
      exact this
    set D : A → ℝ := fun y => s y - (q y / q x).arg with hD
    have hDc : ContinuousOn D V := (hs.mono inter_subset_right).sub fun y hy =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun y => q y / q x) (Complex.continuousAt_arg (Or.inl (hre y hy)))
        (((hq y (hUE hy.2)).mono (inter_subset_right.trans hUE)).div_const _)
    have hDp : ∀ y ∈ V, D y = D p := fun y hy => by
      have e : ∀ y ∈ V, ArgOf (D y) (q x) := fun y hy => by
        have h3 := argDiv (ha y hy.2) (N27_1Fin.argOf_arg (div_ne_zero (h0 y (hUE hy.2)) hqx))
        have h4 : q y / (q y / q x) = q x := by have := h0 y (hUE hy.2); field_simp
        rwa [h4] at h3
      have h5 := N29_1.connected_turn_constant hVc (d := fun y => D y - D p) (hDc.sub continuousOn_const)
        (fun y hy => N27_1Fin.argOf_diff (e y hy) (e p hp)) hy hp
      simpa [sub_eq_zero] using h5
    refine ⟨D p + (q x / q x).arg, ?_⟩
    have h6 : Tendsto (fun y => D p + (q y / q x).arg) (𝓝[U] x) (𝓝 (D p + (q x / q x).arg)) := by
      refine tendsto_const_nhds.add ?_
      exact (Complex.continuousAt_arg (Or.inl (by rw [div_self hqx]; simp))).tendsto.comp (h1.mono hUE)
    refine h6.congr' ?_
    filter_upwards [inter_mem_nhdsWithin U (ball_mem_nhds x hε)] with y hy
    have h7 := hDp y ⟨hy.2, hy.1⟩
    show D p + _ = s y
    rw [← h7]; simp [hD]
  refine ⟨extendFrom U s, continuousOn_extendFrom hcl key, extendFrom_extends hs, fun x hx => ⟨h0 x hx, ?_⟩⟩
  have hne : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx)
  have h1 := tendsto_extendFrom (key x hx)
  have h2 : Tendsto q (𝓝[U] x) (𝓝 (q x)) := (hq x hx).mono_left (nhdsWithin_mono _ hUE)
  have hcis : Continuous cis := by unfold cis; fun_prop
  refine tendsto_nhds_unique (h2.congr' ?_) (((Complex.continuous_ofReal.tendsto _).comp h2.norm).mul ((hcis.tendsto _).comp h1))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (ha y hy).2

/-! ### The argument of the derivative -/

/-- The argument of the derivative of `ph`. -/
def dp (W : Angle) (T : ℝ≥0) (w : ℂ) : ℝ :=
  (logDeriv D (radialInv W T) (-(T:ℝ)) (Complex.exp (Complex.I * (w + W T)))).im + (w - ph W T w).re + W T - W 0

variable {W : Angle} {T : ℝ≥0} (hA : AllGen W)
include hA

theorem exp_D {w : ℂ} (h : 0 < w.im) : Complex.exp (Complex.I * (w + W T)) ∈ D := by
  show _ ∈ ball (0:ℂ) 1
  rw [mem_ball_zero_iff, N23_1Fin.norm_exp_I_mul, Real.exp_lt_one_iff]; simpa using h

theorem ph_injOn : InjOn (ph W T) H := fun a ha b hb e => by
  have h3 := (radialCoverInv_spec hA.cont (hA.gen0 T)).2.2.2.2.1 (show 0 < (a + W T).im by rwa [shift_im hA]) (show 0 < (b + W T).im by rwa [shift_im hA])
    (sub_left_injective e)
  exact add_right_cancel h3

theorem dp_lift : Lift H (ph W T) (dp W T) := by
  obtain ⟨d1, d2, d3⟩ := N21_1Pair.radialInv_logDeriv_spec (RadSew.contW hA.cont T)
  have hspec := radialCoverInv_spec hA.cont (hA.gen0 T)
  constructor
  · refine (((Complex.continuous_im.comp_continuousOn (d1.continuousOn.comp (by fun_prop) fun w hw => exp_D hA hw)).add
      (Complex.continuous_re.comp_continuousOn (continuousOn_id.sub (ph_diff hA).continuousOn))).add continuousOn_const).sub continuousOn_const
  · intro w hw
    have hw' : 0 < w.im := hw
    have hx : (w + W T) ∈ H := by show 0 < (w + W T : ℂ).im; rwa [shift_im hA]
    set x : ℂ := w + W T with hxd
    set E := Complex.exp (Complex.I * x) with hE
    set L := radialCoverInv W T with hL
    have hED : E ∈ D := exp_D hA hw'
    have hLd : HasDerivAt L (deriv L x) x := (hspec.2.1.differentiableAt (isOpen_H.mem_nhds hx)).hasDerivAt
    have hId : HasDerivAt (radialInv W T) (deriv (radialInv W T) E) E := ((hA.gen0 T).2.1.differentiableAt (isOpen_ball.mem_nhds hED)).hasDerivAt
    have hEd : HasDerivAt (fun y : ℂ => Complex.exp (Complex.I * y)) (E * Complex.I) x := by
      have := ((hasDerivAt_id x).const_mul Complex.I).cexp
      simpa using this
    have h1 : HasDerivAt (fun y => Complex.exp (Complex.I * L y)) (Complex.exp (Complex.I * L x) * (Complex.I * deriv L x)) x := (hLd.const_mul Complex.I).cexp
    have h2 : HasDerivAt (fun y => radialInv W T (Complex.exp (Complex.I * y))) (deriv (radialInv W T) E * (E * Complex.I)) x :=
      HasDerivAt.comp x (h₂ := radialInv W T) hId hEd
    have h3 : (fun y => Complex.exp (Complex.I * L y)) =ᶠ[𝓝 x] fun y => radialInv W T (Complex.exp (Complex.I * y)) := by
      filter_upwards [isOpen_H.mem_nhds hx] with y hy
      exact hspec.2.2.2.2.2.1 y (le_of_lt hy)
    have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
    have h5 : deriv L x = deriv (radialInv W T) E * E / Complex.exp (Complex.I * L x) := by
      rw [eq_div_iff (Complex.exp_ne_zero _)]
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      linear_combination h4
    have h6 : deriv (ph W T) w = deriv L x := by
      have : HasDerivAt (ph W T) (deriv L x) w := by
        have := (HasDerivAt.comp_add_const w (W T : ℂ) hLd).sub_const (W 0 : ℂ)
        exact this
      exact this.deriv
    rw [h6, h5]
    have a1 : ArgOf (logDeriv D (radialInv W T) (-(T:ℝ)) E).im (deriv (radialInv W T) E) := N27_1Fin.argOf_im (d3 E hED)
    have a2 : ArgOf (Complex.I * x).im E := N27_1Fin.argOf_im rfl
    have a3 : ArgOf (Complex.I * L x).im (Complex.exp (Complex.I * L x)) := N27_1Fin.argOf_im rfl
    have a4 := argDiv (argMul a1 a2) a3
    convert a4 using 1
    have e1 : ph W T w = L x - W 0 := rfl
    unfold dp
    rw [e1, ← hxd, ← hE]
    simp [hxd]; ring

/-- **The argument of the derivative vanishes at the end of the cover.** -/
theorem dp_zero : Tendsto (fun y : ℝ => dp W T (y * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨d1, d2, d3⟩ := N21_1Pair.radialInv_logDeriv_spec (RadSew.contW hA.cont T)
  obtain ⟨l1, l2, -⟩ := radialCoverLog_spec hA.cont (hA.gen0 T)
  have h0D : (0:ℂ) ∈ D := mem_ball_self one_pos
  have hE : Tendsto (fun y : ℝ => Complex.exp (Complex.I * (y * Complex.I + W T))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [N23_1Fin.norm_exp_I_mul]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero).congr fun y => ?_
    simp
  have h1 := (d1.continuousOn.continuousAt (isOpen_ball.mem_nhds h0D)).tendsto.comp hE
  have h2 := ((l1.mono subset_closure).continuousAt (isOpen_ball.mem_nhds h0D)).tendsto.comp hE
  have h3 := ((Complex.continuous_im.tendsto _).comp h1).sub ((Complex.continuous_im.tendsto _).comp h2)
  rw [d2, l2] at h3
  have e : (((-(T:ℝ) : ℝ) : ℂ)).im - ((-(T:ℝ) : ℂ)).im = 0 := by simp
  rw [e] at h3
  refine h3.congr fun y => ?_
  show (logDeriv D (radialInv W T) (-(T:ℝ)) _).im - (radialCoverLog W T _).im = _
  unfold dp ph radialCoverInv
  simp; ring

/-! ### The secants -/

omit hA in
/-- The pairs with a secant. -/
def Ep (W : Angle) (T : ℝ≥0) : Set (ℂ × ℂ) := {x | 0 ≤ x.1.im ∧ 0 ≤ x.2.im ∧ ((x.1 ∈ H ∧ x.2 ∈ H) ∨ (x.1 ≠ x.2 ∧ ph W T x.1 ≠ ph W T x.2))}

theorem q_cont : ContinuousOn (fun x : ℂ × ℂ => dslope (ph W T) x.1 x.2) (Ep W T) := by
  rintro ⟨z, w⟩ ⟨h1, h2, h3⟩
  by_cases hzw : z = w
  · have h4 : z ∈ H ∧ w ∈ H := h3.resolve_right fun h => h.1 hzw
    exact ((N29_5Fin.continuousOn_dslope isOpen_H (ph_diff hA)).continuousAt ((isOpen_H.prod isOpen_H).mem_nhds h4)).continuousWithinAt
  · have hc : ContinuousWithinAt (fun x : ℂ × ℂ => (ph W T x.2 - ph W T x.1) / (x.2 - x.1)) (Ep W T) (z, w) := by
      have c1 : ContinuousWithinAt (fun x : ℂ × ℂ => ph W T x.1) (Ep W T) (z, w) :=
        ContinuousWithinAt.comp (g := ph W T) (f := fun x : ℂ × ℂ => x.1) (t := {w | 0 ≤ w.im}) (ph_cont hA z h1) continuous_fst.continuousWithinAt fun x hx => hx.1
      have c2 : ContinuousWithinAt (fun x : ℂ × ℂ => ph W T x.2) (Ep W T) (z, w) :=
        ContinuousWithinAt.comp (g := ph W T) (f := fun x : ℂ × ℂ => x.2) (t := {w | 0 ≤ w.im}) (ph_cont hA w h2) continuous_snd.continuousWithinAt fun x hx => hx.2.1
      exact (c2.sub c1).div (continuous_snd.sub continuous_fst).continuousWithinAt (sub_ne_zero.2 (Ne.symm hzw))
    refine hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show (z, w).1 ≠ (z, w).2 from hzw))] with x hx
      rw [dslope_of_ne _ (Ne.symm hx), slope_def_field]
    · show dslope (ph W T) z w = _
      rw [dslope_of_ne _ (Ne.symm hzw), slope_def_field]

theorem q_ne {x : ℂ × ℂ} (hx : x ∈ Ep W T) : dslope (ph W T) x.1 x.2 ≠ 0 := by
  rcases hx.2.2 with h | h
  · exact N29_5Fin.dslope_ne_zero isOpen_H (ph_diff hA) (ph_injOn hA) h.1 h.2
  · rw [dslope_of_ne _ (Ne.symm h.1), slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm h.2)) (sub_ne_zero.2 (Ne.symm h.1))

/-- The chart is near the identity. -/
theorem ph_near : ∃ C, 0 ≤ C ∧ ∀ w, 0 ≤ w.im → ‖ph W T w - w‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_displacement hA.cont (hA.gen0 T)
  refine ⟨C + ‖(W T : ℂ)‖ + ‖(W 0 : ℂ)‖, ?_, fun w hw => ?_⟩
  · have := (norm_nonneg _).trans (hC 0 le_rfl); positivity
  · have h3 := hC (w + W T) (by rwa [shift_im hA])
    have e : ph W T w - w = (radialCoverInv W T (w + W T) - (w + W T)) + W T - W 0 := by unfold ph; ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left h3 _)) _)

omit hA in
theorem re_near {q : ℂ} (h : ‖q - 1‖ < 1) : 0 < q.re := by
  have h1 := (abs_le.1 (Complex.abs_re_le_norm (q - 1))).1
  have h2 : (q - 1).re = q.re - 1 := by simp
  rw [h2] at h1; linarith

/-- **The lift of the secants of the lifted chart.** -/
theorem exists_sig : ∃ S : ℂ × ℂ → ℝ, ContinuousOn S (Ep W T) ∧ (∀ x ∈ Ep W T, ArgOf (S x) (dslope (ph W T) x.1 x.2)) ∧
    (∀ w ∈ H, S (w, w) = dp W T w) ∧ ∃ R, ∀ x ∈ Ep W T, R < ‖x.1 - x.2‖ → |S x| ≤ π / 2 := by
  obtain ⟨S₀, hS₀⟩ := exists_sec (ph_diff hA (T := T)) (ph_injOn hA) (dp_lift hA)
  have hsub : (H ×ˢ H : Set (ℂ × ℂ)) ⊆ Ep W T := fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2, Or.inl hx⟩
  have hcl : Ep W T ⊆ closure (H ×ˢ H) := fun x hx => by
    rw [closure_prod_eq]
    exact ⟨N47_2FinLaw.cl_iff.2 hx.1, N47_2FinLaw.cl_iff.2 hx.2.1⟩
  obtain ⟨S, s1, s2, s3⟩ := ext_lift (convex_H.prod convex_H) hsub hcl (q_cont hA) hS₀.cont (fun x hx => hS₀.arg x.1 hx.1 x.2 hx.2) fun x hx => q_ne hA hx
  refine ⟨S, s1, s3, fun w hw => (s2 ⟨hw, hw⟩).trans (hS₀.diag w hw), ?_⟩
  obtain ⟨C, hC0, hC⟩ := ph_near hA (T := T)
  set R := 2 * C + 1 with hR
  -- distant pairs
  have far : ∀ x ∈ (H ×ˢ H : Set (ℂ × ℂ)), R < ‖x.1 - x.2‖ → 0 < (dslope (ph W T) x.1 x.2).re := fun x hx h => by
    have hne : x.2 ≠ x.1 := fun e => by rw [e, sub_self, norm_zero] at h; linarith
    refine re_near ?_
    have hd : x.2 - x.1 ≠ 0 := sub_ne_zero.2 hne
    rw [dslope_of_ne _ hne, slope_def_field, show (ph W T x.2 - ph W T x.1) / (x.2 - x.1) - 1 =
      ((ph W T x.2 - x.2) - (ph W T x.1 - x.1)) / (x.2 - x.1) by field_simp; ring, norm_div, div_lt_one (norm_pos_iff.2 hd), norm_sub_rev x.2]
    exact ((norm_sub_le _ _).trans (add_le_add (hC _ (le_of_lt hx.2)) (hC _ (le_of_lt hx.1)))).trans_lt (by linarith)
  -- high pairs
  set ρ := 2 * C + 1 with hρ
  let N : Set (ℂ × ℂ) := {x | 2 * ρ < x.1.im ∧ 2 * ρ < x.2.im}
  have hNH : N ⊆ H ×ˢ H := fun x hx => ⟨show 0 < x.1.im by linarith [hx.1], show 0 < x.2.im by linarith [hx.2]⟩
  have hder : ∀ w : ℂ, 2 * ρ < w.im → ‖deriv (fun w => ph W T w - w) w‖ ≤ 1 / 2 := fun w hw => by
    have h1 : ∀ z ∈ closedBall w ρ, 0 < z.im := fun z hz => by
      have := (abs_le.1 ((Complex.abs_im_le_norm (z - w)).trans (mem_closedBall_iff_norm.1 hz))).1
      simp only [Complex.sub_im] at this; linarith
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun w => ph W T w - w) (c := w) (R := ρ) (C := C) (by linarith) ?_
      fun z hz => hC z (h1 z (sphere_subset_closedBall hz)).le
    · refine h2.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (by linarith : ρ ≠ 0)]
      exact ((ph_diff hA).mono fun z hz => h1 z hz).sub differentiableOn_id
  have high : ∀ x ∈ N, 0 < (dslope (ph W T) x.1 x.2).re := fun x hx => by
    by_cases hne : x.2 = x.1
    · rw [hne, dslope_same]
      refine re_near ?_
      have h1 : deriv (fun w => ph W T w - w) x.1 = deriv (ph W T) x.1 - 1 := by
        have := (((ph_diff hA (T := T)).differentiableAt (isOpen_H.mem_nhds (hNH hx).1)).hasDerivAt.sub (hasDerivAt_id x.1)).deriv
        exact this
      rw [← h1]; exact (hder _ hx.1).trans_lt (by norm_num)
    · refine re_near ?_
      have hd : x.2 - x.1 ≠ 0 := sub_ne_zero.2 hne
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun w => ph W T w - w) (C := 1/2) (s := {w | 2 * ρ < w.im}) (x := x.1) (y := x.2)
        (fun w hw => ((ph_diff hA (T := T)).differentiableAt (isOpen_H.mem_nhds (show 0 < w.im by have : 2 * ρ < w.im := hw; linarith))).sub differentiableAt_id)
        (fun w hw => hder w hw) (convex_halfSpace_im_gt _) hx.1 hx.2
      rw [dslope_of_ne _ hne, slope_def_field, show (ph W T x.2 - ph W T x.1) / (x.2 - x.1) - 1 =
        ((ph W T x.2 - x.2) - (ph W T x.1 - x.1)) / (x.2 - x.1) by field_simp; ring, norm_div, div_lt_one (norm_pos_iff.2 hd)]
      have := norm_pos_iff.2 hd
      exact h1.trans_lt (by linarith)
  -- the union of the regions is connected
  let A₁ : Set (ℂ × ℂ) := (H ×ˢ H) ∩ {x | R < x.1.im - x.2.im}
  let A₂ : Set (ℂ × ℂ) := (H ×ˢ H) ∩ {x | R < x.2.im - x.1.im}
  let A₃ : Set (ℂ × ℂ) := (H ×ˢ H) ∩ {x | R < x.1.re - x.2.re}
  let A₄ : Set (ℂ × ℂ) := (H ×ˢ H) ∩ {x | R < x.2.re - x.1.re}
  have hHH := convex_H.prod convex_H
  have lin : ∀ l : ℂ × ℂ → ℝ, IsLinearMap ℝ l → IsPreconnected ((H ×ˢ H : Set (ℂ × ℂ)) ∩ {x | R < l x}) := fun l hl =>
    (hHH.inter (convex_halfSpace_gt hl R)).isPreconnected
  have c0 : IsPreconnected N := by
    have : N = ({w : ℂ | 2 * ρ < w.im} ×ˢ {w : ℂ | 2 * ρ < w.im}) := rfl
    rw [this]; exact ((convex_halfSpace_im_gt _).prod (convex_halfSpace_im_gt _)).isPreconnected
  have c1 : IsPreconnected A₁ := lin _ ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩
  have c2 : IsPreconnected A₂ := lin _ ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩
  have c3 : IsPreconnected A₃ := lin _ ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩
  have c4 : IsPreconnected A₄ := lin _ ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩
  have hR0 : 0 < R := by linarith
  have hρ0 : 0 < ρ := by linarith
  let p₀ : ℂ := ⟨0, 2 * ρ + 1⟩
  let p₁ : ℂ := ⟨0, 2 * ρ + 1 + (R + 1)⟩
  let p₂ : ℂ := ⟨R + 1, 2 * ρ + 1⟩
  have i0 : (0:ℝ) < 2 * ρ + 1 := by linarith
  have i1 : (0:ℝ) < 2 * ρ + 1 + (R + 1) := by linarith
  have n1 : (N ∩ A₁).Nonempty := ⟨(p₁, p₀), ⟨show 2 * ρ < 2 * ρ + 1 + (R + 1) by linarith, show 2 * ρ < 2 * ρ + 1 by linarith⟩, ⟨i1, i0⟩,
    show R < 2 * ρ + 1 + (R + 1) - (2 * ρ + 1) by linarith⟩
  have n2 : (N ∩ A₂).Nonempty := ⟨(p₀, p₁), ⟨show 2 * ρ < 2 * ρ + 1 by linarith, show 2 * ρ < 2 * ρ + 1 + (R + 1) by linarith⟩, ⟨i0, i1⟩,
    show R < 2 * ρ + 1 + (R + 1) - (2 * ρ + 1) by linarith⟩
  have n3 : (N ∩ A₃).Nonempty := ⟨(p₂, p₀), ⟨show 2 * ρ < 2 * ρ + 1 by linarith, show 2 * ρ < 2 * ρ + 1 by linarith⟩, ⟨i0, i0⟩,
    show R < R + 1 - 0 by linarith⟩
  have n4 : (N ∩ A₄).Nonempty := ⟨(p₀, p₂), ⟨show 2 * ρ < 2 * ρ + 1 by linarith, show 2 * ρ < 2 * ρ + 1 by linarith⟩, ⟨i0, i0⟩,
    show R < R + 1 - 0 by linarith⟩
  have hQ : IsPreconnected ((((N ∪ A₁) ∪ A₂) ∪ A₃) ∪ A₄) :=
    (((c0.union' n1 c1).union' (n2.mono (inter_subset_inter_left _ subset_union_left)) c2).union'
      (n3.mono (inter_subset_inter_left _ (subset_union_left.trans subset_union_left))) c3).union'
      (n4.mono (inter_subset_inter_left _ ((subset_union_left.trans subset_union_left).trans subset_union_left))) c4
  have hQH : ∀ x ∈ (((N ∪ A₁) ∪ A₂) ∪ A₃) ∪ A₄, x ∈ (H ×ˢ H : Set (ℂ × ℂ)) := by
    rintro x ((((h | h) | h) | h) | h)
    exacts [hNH h, h.1, h.1, h.1, h.1]
  have hQr : ∀ x ∈ (((N ∪ A₁) ∪ A₂) ∪ A₃) ∪ A₄, 0 < (dslope (ph W T) x.1 x.2).re := by
    have im1 : ∀ x : ℂ × ℂ, x.1.im - x.2.im ≤ ‖x.1 - x.2‖ ∧ x.2.im - x.1.im ≤ ‖x.1 - x.2‖ := fun x => by
      have := abs_le.1 (Complex.abs_im_le_norm (x.1 - x.2)); rw [Complex.sub_im] at this; constructor <;> linarith [this.1, this.2]
    have re1 : ∀ x : ℂ × ℂ, x.1.re - x.2.re ≤ ‖x.1 - x.2‖ ∧ x.2.re - x.1.re ≤ ‖x.1 - x.2‖ := fun x => by
      have := abs_le.1 (Complex.abs_re_le_norm (x.1 - x.2)); rw [Complex.sub_re] at this; constructor <;> linarith [this.1, this.2]
    rintro x ((((h | h) | h) | h) | h)
    · exact high x h
    · exact far x h.1 (lt_of_lt_of_le h.2 (im1 x).1)
    · exact far x h.1 (lt_of_lt_of_le h.2 (im1 x).2)
    · exact far x h.1 (lt_of_lt_of_le h.2 (re1 x).1)
    · exact far x h.1 (lt_of_lt_of_le h.2 (re1 x).2)
  obtain ⟨y, hy, hy'⟩ : ∃ y : ℝ, 2 * ρ < y ∧ |dp W T (y * Complex.I)| < 3 * π / 2 := by
    have h1 := (dp_zero hA (T := T)).abs
    rw [abs_zero] at h1
    obtain ⟨y, h2, h3⟩ := ((h1.eventually_lt_const (show (0:ℝ) < 3 * π / 2 by positivity)).and (eventually_gt_atTop (2 * ρ))).exists
    exact ⟨y, h3, h2⟩
  have hyN : ((y : ℂ) * Complex.I, (y : ℂ) * Complex.I) ∈ N := ⟨by simpa using hy, by simpa using hy⟩
  have hn := near hQ (hS₀.cont.mono hQH) (((q_cont hA (T := T)).mono hsub).mono hQH) (fun x hx => hS₀.arg x.1 (hQH x hx).1 x.2 (hQH x hx).2) hQr
    (Or.inl (Or.inl (Or.inl (Or.inl hyN)))) (by rw [hS₀.diag _ (hNH hyN).1]; exact hy')
  -- distant pairs of the open half-plane
  have hopen : ∀ x ∈ (H ×ˢ H : Set (ℂ × ℂ)), 2 * R < ‖x.1 - x.2‖ → |S₀ x| ≤ π / 2 := fun x hx h => by
    have hxQ : x ∈ (((N ∪ A₁) ∪ A₂) ∪ A₃) ∪ A₄ := by
      by_contra hc
      simp only [mem_union, not_or] at hc
      obtain ⟨⟨⟨⟨-, b1⟩, b2⟩, b3⟩, b4⟩ := hc
      have b1' : x.1.im - x.2.im ≤ R := not_lt.1 fun h => b1 ⟨hx, h⟩
      have b2' : x.2.im - x.1.im ≤ R := not_lt.1 fun h => b2 ⟨hx, h⟩
      have b3' : x.1.re - x.2.re ≤ R := not_lt.1 fun h => b3 ⟨hx, h⟩
      have b4' : x.2.re - x.1.re ≤ R := not_lt.1 fun h => b4 ⟨hx, h⟩
      have h1 := Complex.norm_le_abs_re_add_abs_im (x.1 - x.2)
      rw [Complex.sub_re, Complex.sub_im] at h1
      have h2 : |x.1.re - x.2.re| ≤ R := abs_le.2 ⟨by linarith, b3'⟩
      have h3 : |x.1.im - x.2.im| ≤ R := abs_le.2 ⟨by linarith, b1'⟩
      linarith
    rw [hn x hxQ]
    exact (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hQr x hxQ))).le
  refine ⟨2 * R, fun x hx h => ?_⟩
  have hne : (𝓝[H ×ˢ H] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx)
  have h1 : Tendsto S (𝓝[H ×ˢ H] x) (𝓝 (S x)) := (s1 x hx).mono_left (nhdsWithin_mono _ hsub)
  refine le_of_tendsto h1.abs ?_
  have h2 : ∀ᶠ y : ℂ × ℂ in 𝓝 x, 2 * R < ‖y.1 - y.2‖ := (isOpen_lt continuous_const (by fun_prop)).mem_nhds h
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with y hy hy2
  rw [s2 hy]; exact hopen y hy hy2

end IGBlueprint.Lib.N57_2Fin
