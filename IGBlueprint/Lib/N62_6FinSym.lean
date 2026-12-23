import IGBlueprint.Lib.N62_6FinFlw
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N5_2FinA
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 62.6: symmetric charts at a genuine point

`exists_sym`: a conformal map of a half-disk which is real on the diameter gives, by reflection, a symmetric chart in the sense of `N63_6Fin.Sym`,
and its argument is the given one if this one tends to `0` at the centre.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Sym)
open IGBlueprint.Lib.N62_8Fin (real_jets)

/-- The logarithm of the derivative of a symmetric map. -/
theorem sym_of_five {Q : ℂ → ℂ} (h : N5_2Fin.Sym 1 Q) : ∃ θ, Sym Q θ := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hq0 : deriv Q 0 ≠ 0 := h.deriv_ne h0
  have hd : DifferentiableOn ℂ (deriv Q) (ball 0 1) := h.diff.deriv isOpen_ball
  obtain ⟨L, hLd, hL0, hLe⟩ := N21_3.exists_log_ball (h := fun w => deriv Q w / deriv Q 0) (hd.div_const _)
    (fun w hw => div_ne_zero (h.deriv_ne hw) hq0) (by simp [div_self hq0])
  have hpos : 0 < (deriv Q 0).re := by simpa using h.deriv_re_pos (x := 0) (by simp)
  have him : (deriv Q 0).im = 0 := by simpa using h.deriv_im (x := 0) (by simp)
  have hreal : deriv Q 0 = ((deriv Q 0).re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hexp : ∀ z ∈ ball (0:ℂ) 1, Complex.exp (L z + (Real.log (deriv Q 0).re : ℝ)) = deriv Q z := fun z hz => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos, ← hreal, hLe z hz, div_mul_cancel₀ _ hq0]
  have hl : Lift (ball 0 1) Q (fun z => (L z).im) := by
    refine ⟨Complex.continuous_im.comp_continuousOn hLd.continuousOn, fun z hz => ⟨h.deriv_ne hz, ?_⟩⟩
    rw [← hexp z hz, Complex.norm_exp]
    set w := L z + (Real.log (deriv Q 0).re : ℝ) with hw
    have e : (L z).im = w.im := by rw [hw, Complex.add_im, Complex.ofReal_im, add_zero]
    show Complex.exp w = _ * cis (L z).im
    rw [e]; unfold cis
    conv_lhs => rw [← Complex.re_add_im w, Complex.exp_add]
    rw [Complex.ofReal_exp]
  obtain ⟨a, ha, ha0⟩ := h.exists_lift
  have key : ∀ x : ℝ, |x| < 1 → (L x).im = 0 := fun x hx => by
    have hx' : (x:ℂ) ∈ ball (0:ℂ) 1 := by rwa [mem_ball_zero_iff, Complex.norm_real]
    have h1 := N27_4Fin.lift_diff (convex_ball (0:ℂ) 1).isPreconnected hl.1 ha.1 hl.2 ha.2 hx' h0
    have h2 := ha0 0 (by simp)
    rw [Complex.ofReal_zero] at h2
    rw [ha0 x hx, h2, hL0] at h1
    simpa using h1
  refine ⟨fun z => L z + (Real.log (deriv Q 0).re : ℝ), h.diff, h.inj, h.zero, fun z hz => h.up z hz.2 hz.1, hLd.add_const _, hexp,
    real_jets (hLd.add_const _) fun x hx => ?_⟩
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact key x hx

variable {F : ℂ → ℂ} {y R : ℝ} {A : ℂ → ℝ}

/-- **The symmetric chart of a conformal map at a genuine point.** -/
theorem exists_sym (hR : 0 < R) (hd : DifferentiableOn ℂ F (H ∩ ball (y:ℂ) R)) (hc : ContinuousOn F ({z | 0 ≤ z.im} ∩ ball (y:ℂ) R))
    (hr : ∀ z ∈ ball (y:ℂ) R, z.im = 0 → (F z).im = 0) (hu : ∀ z ∈ ball (y:ℂ) R, 0 < z.im → 0 < (F z).im)
    (hi : InjOn F ({z | 0 ≤ z.im} ∩ ball (y:ℂ) R)) (hA : Lift (H ∩ ball (y:ℂ) R) F A) (hA0 : Tendsto A (𝓝[H ∩ ball (y:ℂ) R] (y:ℂ)) (𝓝 0)) :
    ∃ L θ, Sym L θ ∧ (∀ w : ℂ, 0 ≤ w.im → ‖w‖ < 1 → ((F y).re : ℂ) + L w = F (y + R*w)) ∧ ∀ w ∈ halfDisk 1, (θ w).im = A (y + R*w) := by
  obtain ⟨G, hG, hGe, hGc⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hr
  have hRC : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  set j : ℂ → ℂ := fun w => y + R*w with hj
  have hjb : ∀ w, ‖w‖ < 1 → j w ∈ ball (y:ℂ) R := fun w hw => by
    rw [mem_ball_iff_norm]; show ‖(y:ℂ) + R*w - y‖ < R
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith [norm_nonneg w]
  have hjm : MapsTo j (ball 0 1) (ball (y:ℂ) R) := fun w hw => hjb w (mem_ball_zero_iff.1 hw)
  have hji : ∀ w, (j w).im = R * w.im := fun w => by
    show ((y:ℂ) + R*w).im = _
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
  have hjc : ∀ w, j (conj w) = conj (j w) := fun w => by
    show (y:ℂ) + R*conj w = conj ((y:ℂ) + R*w)
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  have hGu : ∀ w, ‖w‖ < 1 → 0 ≤ w.im → G (j w) = F (j w) := fun w h1 h2 => hGe ⟨by
    show 0 ≤ (j w).im
    rw [hji]; exact mul_nonneg hR.le h2, hjb w h1⟩
  have hGcj : ∀ w, ‖w‖ < 1 → G (j (conj w)) = conj (G (j w)) := fun w h1 => by rw [hjc]; exact hGc _ (hjb w h1)
  have hj0 : j 0 = y := by show (y:ℂ) + R*0 = y; rw [mul_zero, add_zero]
  have hy0 : (F y).im = 0 := hr _ (mem_ball_self hR) (Complex.ofReal_im y)
  have hy : F y = ((F y).re : ℂ) := Complex.ext (by simp) (by simpa using hy0)
  have hG0 : G (j 0) = ((F y).re : ℂ) := by rw [hGu 0 (by simp) (by simp), hj0]; exact hy
  have ipos : ∀ w, ‖w‖ < 1 → 0 < w.im → 0 < (G (j w)).im := fun w h1 h2 => by
    rw [hGu w h1 h2.le]; exact hu _ (hjb w h1) (by rw [hji]; exact mul_pos hR h2)
  have izero : ∀ w, ‖w‖ < 1 → w.im = 0 → (G (j w)).im = 0 := fun w h1 h2 => by
    rw [hGu w h1 h2.ge]; exact hr _ (hjb w h1) (by rw [hji, h2, mul_zero])
  have hconj : ∀ w : ℂ, ‖conj w‖ = ‖w‖ := fun w => Complex.norm_conj w
  have ineg : ∀ w, ‖w‖ < 1 → w.im < 0 → (G (j w)).im < 0 := fun w h1 h2 => by
    have h3 := ipos (conj w) (by rwa [hconj]) (by rw [Complex.conj_im]; linarith)
    rw [hGcj w h1, Complex.conj_im] at h3; linarith
  have iup : ∀ a b, ‖a‖ < 1 → ‖b‖ < 1 → 0 ≤ a.im → 0 ≤ b.im → G (j a) = G (j b) → a = b := fun a b h1 h2 h3 h4 h => by
    rw [hGu a h1 h3, hGu b h2 h4] at h
    have h5 := hi ⟨by show 0 ≤ (j a).im; rw [hji]; exact mul_nonneg hR.le h3, hjb a h1⟩ ⟨by show 0 ≤ (j b).im; rw [hji]; exact mul_nonneg hR.le h4, hjb b h2⟩ h
    exact mul_left_cancel₀ hRC (add_left_cancel h5)
  have hinj : InjOn (fun w => G (j w)) (ball 0 1) := by
    intro a ha b hb h
    rw [mem_ball_zero_iff] at ha hb
    have h' : (G (j a)).im = (G (j b)).im := congrArg Complex.im h
    rcases le_or_gt 0 a.im with h3 | h3 <;> rcases le_or_gt 0 b.im with h4 | h4
    · exact iup a b ha hb h3 h4 h
    · have h5 := ineg b hb h4
      rcases h3.eq_or_lt with h6 | h6
      · have := izero a ha h6.symm; linarith
      · have := ipos a ha h6; linarith
    · have h5 := ineg a ha h3
      rcases h4.eq_or_lt with h6 | h6
      · have := izero b hb h6.symm; linarith
      · have := ipos b hb h6; linarith
    · have h5 := iup (conj a) (conj b) (by rwa [hconj]) (by rwa [hconj]) (by rw [Complex.conj_im]; linarith) (by rw [Complex.conj_im]; linarith)
        (by rw [hGcj a ha, hGcj b hb]; exact congrArg conj h)
      exact (starRingEnd ℂ).injective h5
  have hjd : Differentiable ℂ j := by fun_prop
  have S5 : N5_2Fin.Sym 1 (fun w => G (j w) - ((F y).re : ℂ)) := by
    refine ⟨one_pos, (hG.comp hjd.differentiableOn hjm).sub_const _, fun a ha b hb h => hinj ha hb (sub_left_injective h), fun x hx => ?_, fun z hz h => ?_, ?_⟩
    · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact izero _ (by rwa [Complex.norm_real]) (Complex.ofReal_im x)
    · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact ipos z (mem_ball_zero_iff.1 hz) h
    · show G (j 0) - _ = 0
      rw [hG0, sub_self]
  obtain ⟨θ, hθ⟩ := sym_of_five S5
  refine ⟨_, θ, hθ, fun w h1 h2 => ?_, ?_⟩
  · show ((F y).re : ℂ) + (G (j w) - _) = F (j w)
    rw [hGu w h2 h1]; ring
  have hhd : MapsTo j (halfDisk 1) (H ∩ ball (y:ℂ) R) := fun w hw => ⟨by
    show 0 < (j w).im
    rw [hji]; exact mul_pos hR hw.1, hjb w (mem_ball_zero_iff.1 hw.2)⟩
  have hopen : IsOpen (halfDisk 1) := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hDo : IsOpen (H ∩ ball (y:ℂ) R) := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hconv : IsPreconnected (halfDisk 1) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hsub : halfDisk 1 ⊆ ball (0:ℂ) 1 := inter_subset_right
  have l1 : Lift (halfDisk 1) (fun w => G (j w) - ((F y).re : ℂ)) (fun w => (θ w).im) := by
    refine ⟨Complex.continuous_im.comp_continuousOn (hθ.thol.continuousOn.mono hsub), fun z hz => ?_⟩
    have h1 := hθ.texp z (hsub hz)
    refine ⟨by rw [← h1]; exact Complex.exp_ne_zero _, ?_⟩
    rw [← h1, Complex.norm_exp]; unfold cis
    conv_lhs => rw [← Complex.re_add_im (θ z), Complex.exp_add]
    rw [Complex.ofReal_exp]
  have l2 : Lift (halfDisk 1) (fun w => G (j w) - ((F y).re : ℂ)) (fun w => A (j w)) := by
    refine ⟨hA.1.comp hjd.continuous.continuousOn hhd, fun z hz => ?_⟩
    obtain ⟨a1, a2⟩ := hA.2 _ (hhd hz)
    have h1 : HasDerivAt j (R:ℂ) z := by
      have := ((hasDerivAt_id z).const_mul (R:ℂ)).const_add (y:ℂ)
      rw [mul_one] at this; exact this
    have h2 := ((hd _ (hhd hz)).differentiableAt (hDo.mem_nhds (hhd hz))).hasDerivAt.comp z h1
    have h3 : (fun w => G (j w) - ((F y).re : ℂ)) =ᶠ[𝓝 z] fun w => (F ∘ j) w - ((F y).re : ℂ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      rw [hGu w (mem_ball_zero_iff.1 hw.2) (le_of_lt hw.1)]; rfl
    have h4 := (h2.sub_const ((F y).re : ℂ)).congr_of_eventuallyEq h3
    rw [h4.deriv]
    refine ⟨mul_ne_zero a1 hRC, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    conv_lhs => rw [a2]
    push_cast; ring
  have hne : NeBot (𝓝[halfDisk 1] (((0:ℝ):ℂ))) := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    rw [Complex.ofReal_zero, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((min ε 1/2 : ℝ):ℂ)*Complex.I, ⟨?_, ?_⟩, ?_⟩
    · show 0 < (((min ε 1/2 : ℝ):ℂ)*Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [min_le_right ε 1]
    · rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [min_le_left ε 1]
  have t0 : Tendsto (fun w => (θ w).im) (𝓝[halfDisk 1] ((0:ℝ):ℂ)) (𝓝 0) := by
    have h1 : ContinuousAt (fun w => (θ w).im) (0:ℂ) := Complex.continuous_im.continuousAt.comp (hθ.thol.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
    have h2 : (θ 0).im = 0 := by simpa using hθ.treal 0
    have h3 := h1.tendsto
    rw [h2] at h3
    rw [Complex.ofReal_zero]; exact h3.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun w => A (j w)) (𝓝[halfDisk 1] ((0:ℝ):ℂ)) (𝓝 0) := by
    refine hA0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => hhd hw⟩)
    have h1 : Tendsto j (𝓝 (0:ℂ)) (𝓝 (j 0)) := hjd.continuous.tendsto 0
    rw [hj0] at h1; rw [Complex.ofReal_zero]; exact h1.mono_left nhdsWithin_le_nhds
  exact N14_1.lift_eq_of_common_limit hconv l1 l2 t0 t1

end IGBlueprint.Lib.N62_6Fin
