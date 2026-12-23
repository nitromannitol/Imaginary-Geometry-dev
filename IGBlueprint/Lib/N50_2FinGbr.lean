import IGBlueprint.Lib.N50_2FinGbq

/-!
# Node 50.2, `LaterStep`: the lift of the map between the two charts

`Pdt`: near the leaving point the map between the two charts is real, positive and increasing on the right of zero, and its secants have a lift which is zero
there; the diagonal of this lift is the explicit argument `Apv d`. `pdt_of`: it exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half neg_inv_mem H_ne)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H)
open IGBlueprint.Lib.N47_4Fin (dg)

/-- The open half-plane with a piece of the right half-line. -/
def Hpl (δ : ℝ) : Set ℂ := H ∪ {z | ∃ x : ℝ, 0 < x ∧ x < δ ∧ z = x}

theorem Hpl_sub (δ : ℝ) : H ⊆ Hpl δ := subset_union_left
theorem Hpl_cl (δ : ℝ) : Hpl δ ⊆ closure H := by
  rintro z (hz | ⟨x, -, -, rfl⟩)
  · exact subset_closure hz
  · exact real_cl' x

/-- **The lift of the map between the two charts.** -/
structure Pdt (d : Host) (δ : ℝ) (P : ℂ → ℂ → ℝ) : Prop where
  pos : 0 < δ
  pair : PairLift (Hpl δ) (Pw d) P
  zero : ∀ x x' : ℝ, 0 < x → x < δ → 0 < x' → x' < δ → x ≠ x' → P x x' = 0
  diag : ∀ z ∈ H, dg P z = Apv d z
  fin : ∀ z ∈ Hpl δ, Qw d z ≠ pole
  real : ∀ x : ℝ, 0 < x → x < δ → Pw d x = ((Pw d x).re : ℂ) ∧ 0 < (Pw d x).re
  mono : StrictMonoOn (fun x : ℝ => (Pw d x).re) (Ioo 0 δ)
  cont : ContinuousOn (fun x : ℝ => (Pw d x).re) (Ioo 0 δ)
  lim : Tendsto (fun x : ℝ => (Pw d x).re) (𝓝[>] 0) (𝓝[>] 0)

variable {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ}

/-- The explicit argument vanishes at the leaving point. -/
theorem Apv_lim (S : Site d) (R : resolved d) {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hG : DifferentiableOn ℂ G (ball 0 r)) (hG0 : G 0 = 0)
    (hpos : 0 < (deriv G 0).re) (him : (deriv G 0).im = 0) (he : ∀ z ∈ ball 0 r ∩ H, G z = Pw d z) : Tendsto (Apv d) (𝓝[H] (0:ℂ)) (𝓝 0) := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have hd : HasDerivAt G (deriv G 0) 0 := (hG.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have h1 : Tendsto (fun z : ℂ => (z⁻¹ * G z).arg) (𝓝[H] (0:ℂ)) (𝓝 0) := by
    have h2 : Tendsto (fun z : ℂ => z⁻¹ * G z) (𝓝[≠] (0:ℂ)) (𝓝 (deriv G 0)) := by
      have := hd.tendsto_slope_zero
      simpa [hG0] using this
    have h3 : Complex.arg (deriv G 0) = 0 := by
      rw [show deriv G 0 = ((deriv G 0).re : ℂ) from Complex.ext rfl (by simp [him])]
      exact Complex.arg_ofReal_of_nonneg hpos.le
    have h4 := (Complex.continuousAt_arg (x := deriv G 0) (Or.inl hpos)).tendsto.comp h2
    rw [h3] at h4
    exact h4.mono_left (nhdsWithin_mono _ fun z hz => H_ne hz)
  have hinf : Tendsto (fun z : ℂ => -z⁻¹ + (driver d : ℂ)) (𝓝[H] (0:ℂ)) (cocompact ℂ ⊓ 𝓟 H) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · have h2 : Tendsto (fun z : ℂ => -z⁻¹) (𝓝[≠] (0:ℂ)) (cobounded ℂ) := (tendsto_neg_cobounded (E := ℂ)).comp tendsto_inv₀_nhdsNE_zero
      have h3 := h2.mono_left (nhdsWithin_mono (0:ℂ) fun z (hz : z ∈ H) => H_ne hz)
      rw [← tendsto_norm_atTop_iff_cobounded] at h3 ⊢
      refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right _ (-‖(driver d : ℂ)‖) h3)
      have := norm_sub_le (-z⁻¹ + (driver d : ℂ)) (driver d : ℂ)
      rw [add_sub_cancel_right] at this
      linarith
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (-z⁻¹ + (driver d : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact neg_inv_mem hz
  have h5 := (h1.const_mul 2).add (S.bdd.arg_inf.comp hinf)
  rw [mul_zero, add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0)] with z hz hz'
  have k0 := H_ne hz
  have k1 : Pv d z ∈ H := Pv_mem S hz
  have k2 : (z⁻¹ * G z).arg = (Pv d z).arg - z.arg := by
    rw [he z ⟨hz', hz⟩, Pw_eq S R hz]
    have ha : ∀ {w : ℂ}, w ∈ H → 0 < w.arg := fun {w} hw => lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (le_of_lt hw)) fun e =>
      (ne_of_gt (show 0 < w.im from hw)) (Complex.arg_eq_zero_iff.1 e.symm).2
    have a1 : 0 < z.arg ∧ z.arg < π := ⟨ha hz, Complex.arg_lt_pi_iff.2 (Or.inr (ne_of_gt hz))⟩
    have a2 : 0 < (Pv d z).arg ∧ (Pv d z).arg < π := ⟨ha k1, Complex.arg_lt_pi_iff.2 (Or.inr (ne_of_gt k1))⟩
    have a3 : (z⁻¹).arg = -z.arg := by rw [Complex.arg_inv, ite_eq_right a1.2.ne]
    rw [Complex.arg_mul (inv_ne_zero k0) (N43_5Fin.ne_zero_of_H k1) (by rw [a3]; constructor <;> linarith), a3]; ring
  show 2 * (z⁻¹ * G z).arg + N48_2Fin.Ac (cut d) (-z⁻¹ + (driver d : ℂ)) = Apv d z
  rw [k2]; unfold Apv; ring

/-- **The lift exists.** -/
theorem pdt_of (S : Site d) (R : resolved d) (hF : Fra d F C) (hL : Lat d F C Z Φ ζ j) : ∃ δ P, Pdt d δ P := by
  obtain ⟨δ₁, h1, hs⟩ := Pw_side S R
  obtain ⟨δ₂, h2, hc, hq⟩ := Pw_cont S R
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min h1 h2
  have hb : ∀ {x : ℝ}, 0 < x → x < δ → (x : ℂ) ∈ ball (0:ℂ) δ₂ := fun {x} hx hx' => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx'.trans_le (min_le_right _ _)
  have hfin : ∀ z ∈ Hpl δ, Qw d z ≠ pole := by
    rintro z (hz | ⟨x, hx, hx', rfl⟩)
    · exact Qw_fin S R hz
    · exact hq _ ⟨hb hx hx', real_cl' x⟩
  have hinj : InjOn (Pw d) (Hpl δ) := fun z hz w hw e => hL.pinj hF (Hpl_cl δ hz) (Hpl_cl δ hw) (hfin z hz) (hfin w hw) e
  have hcont : ContinuousOn (Pw d) (Hpl δ) := fun z hz => by
    have h3 : ContinuousWithinAt (Pw d) (closure H) z :=
      ContinuousAt.comp_continuousWithinAt (g := value) (f := Qw d) (N4_5.continuousAt_value (hfin z hz)) (Qw_cont S R z (Hpl_cl δ hz))
    exact h3.mono (Hpl_cl δ)
  have hd := Pw_diff S R
  obtain ⟨P₀, hP₀⟩ := N29_5Fin.exists_pairLift convex_H isOpen_H ⟨Complex.I, I_mem⟩ (Hpl_sub δ) (Hpl_cl δ) hd hcont hinj
  obtain ⟨G, r, n, hr, hrδ, hRH, hGu, -, hGre, hpq, hdg⟩ := real_lift_on (S := Hpl δ) (Hpl_sub δ) (Hpl_cl δ) (g := Pw d) (x₀ := 0) hδ0
    (by rw [Complex.ofReal_zero]; exact hc.mono (inter_subset_inter_left _ (ball_subset_ball (min_le_right _ _)))) hd (hinj.mono (Hpl_sub δ))
    (fun z hz => Pw_mem S R hz) (fun x hx => (hs x (by rw [sub_zero] at hx; exact hx.trans_le (min_le_left _ _))).1) hP₀
  rw [Complex.ofReal_zero] at hGu hGre hpq hdg
  have hRHd := hRH.diff
  rw [Complex.ofReal_zero] at hRHd
  have hP := N29_7Fin.pairLift_sub hP₀ n
  have hmem : ∀ x : ℝ, |x| < r → (x : ℂ) ∈ ball (0:ℂ) r := fun x hx => by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx
  have hGx : ∀ x : ℝ, |x| < r → G x = Pw d x := fun x hx => hGu _ (hmem x hx) (by simp)
  have hreal : ∀ x : ℝ, |x| < r → Pw d x = ((Pw d x).re : ℂ) := fun x hx =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (hs x (hx.trans_le (hrδ.trans (min_le_left _ _)))).1)
  -- the map increases on the real line
  have hder : ∀ x : ℝ, |x| < r → HasDerivAt (fun y : ℝ => (G y).re) (deriv G x).re x := fun x hx =>
    ((hRHd.differentiableAt (isOpen_ball.mem_nhds (hmem x hx))).hasDerivAt).real_of_complex
  have hmono : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-r) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hder x (abs_lt.2 hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hder x (abs_lt.2 hx)).deriv]; exact hGre _ (hmem x (abs_lt.2 hx))
  have hI : ∀ x : ℝ, 0 < x → x < r → |x| < r := fun x h h' => by rw [abs_of_pos h]; exact h'
  have hG0 : G 0 = 0 := by
    have := hGx 0 (by rwa [abs_zero])
    rw [Complex.ofReal_zero] at this
    rw [this]; exact (Pw_zero S R).1
  have hsub : Hpl r ⊆ Hpl δ := by
    rintro z (hz | ⟨x, hx, hx', rfl⟩)
    · exact .inl hz
    · exact .inr ⟨x, hx, hx'.trans_le hrδ, rfl⟩
  have hzero : ∀ x x' : ℝ, 0 < x → x < r → 0 < x' → x' < r → x ≠ x' → P₀ x x' - n * (2 * π) = 0 := fun x x' a1 a2 a3 a4 hne => by
    have hne' : (x : ℂ) ≠ x' := fun e => hne (Complex.ofReal_injective e)
    rw [hpq x ⟨hmem x (hI x a1 a2), .inr ⟨x, a1, a2.trans_le hrδ, rfl⟩⟩ x' ⟨hmem x' (hI x' a3 a4), .inr ⟨x', a3, a4.trans_le hrδ, rfl⟩⟩ hne', add_sub_cancel_left,
      dslope_of_ne _ hne'.symm, slope_def_field, hGx x (hI x a1 a2), hGx x' (hI x' a3 a4), hreal x (hI x a1 a2), hreal x' (hI x' a3 a4),
      ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    refine Complex.arg_ofReal_of_nonneg ?_
    have hm : ∀ {y y' : ℝ}, 0 < y → y < y' → y' < r → (Pw d y).re < (Pw d y').re := fun {y y'} b1 b2 b3 => by
      have := hmono ⟨by linarith, b2.trans b3⟩ ⟨by linarith, b3⟩ b2
      simp only [hGx y (hI y b1 (b2.trans b3)), hGx y' (hI y' (b1.trans b2) b3)] at this
      exact this
    rcases lt_or_gt_of_ne hne with h | h
    · exact (div_pos (sub_pos.2 (hm a1 h a4)) (sub_pos.2 h)).le
    · exact (div_pos_of_neg_of_neg (sub_neg.2 (hm a3 h a2)) (sub_neg.2 h)).le
  have him0 : (deriv G 0).im = 0 := by
    have := hRH.deriv.real 0 (mem_ball_self hr)
    rwa [Complex.ofReal_zero] at this
  have h00 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have hPH := N27_3Fin.pairLift_mono hP (Hpl_sub δ)
  have hiH := hinj.mono (Hpl_sub δ)
  -- the diagonal
  have hdiag : ∀ z ∈ ball (0:ℂ) r ∩ H, dg (fun z w => P₀ z w - n * (2 * π)) z = (deriv G z).arg := fun z hz => by
    have k1 := dg_rel (U := fun z w => P₀ z w - n * (2 * π)) (V := P₀) hz.2 (dg_tendsto hd hiH hPH hz.2) (dg_tendsto hd hiH (N27_3Fin.pairLift_mono hP₀ (Hpl_sub δ)) hz.2)
      (c := -(n * (2 * π))) fun w _ _ => sub_eq_add_neg _ _
    rw [k1, show dg P₀ z = _ from hdg z hz]; ring
  have hdl : Tendsto (dg fun z w => P₀ z w - n * (2 * π)) (𝓝[H] (0:ℂ)) (𝓝 0) := by
    have hdc : ContinuousAt (fun z => Complex.arg (deriv G z)) 0 :=
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl (hGre 0 h00)))
        ((hRHd.analyticOnNhd isOpen_ball).deriv.continuousOn.continuousAt (isOpen_ball.mem_nhds h00))
    have h3 := hdc.tendsto
    rw [show deriv G 0 = ((deriv G 0).re : ℂ) from Complex.ext rfl (by simp [him0]), Complex.arg_ofReal_of_nonneg (hGre 0 h00).le] at h3
    refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h00)] with z hz hz'
    exact (hdiag z ⟨hz', hz⟩).symm
  have hAl := Apv_lim S R hr hRHd hG0 (hGre 0 h00) him0 fun z hz => hGu z hz.1 (le_of_lt hz.2)
  refine ⟨r, fun z w => P₀ z w - n * (2 * π), hr, N27_3Fin.pairLift_mono hP hsub, hzero, fun z hz => ?_, fun z hz => hfin z (hsub hz), fun x a1 a2 => ?_,
    fun x hx y hy hxy => ?_, fun x hx => ?_, ?_⟩
  · have hnb : (𝓝[H] (0:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_cl
    have k1 := hdl.sub hAl
    rw [sub_zero] at k1
    have k2 := tendsto_nhds_unique k1 (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with w hw using N7_3Fin.lift_diff convex_H.isPreconnected (dg_lift hd hiH hPH) (Apv_lift S R) hz hw))
    exact sub_eq_zero.1 k2.symm
  · refine ⟨hreal x (hI x a1 a2), ?_⟩
    have := (hs x ((hI x a1 a2).trans_le (hrδ.trans (min_le_left _ _)))).2 .right (by show (0:ℝ) < 1 * x; linarith)
    have e : (1:ℝ) * (Pw d x).re = (Pw d x).re := one_mul _
    exact e ▸ this
  · have := hmono ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
    simp only [hGx x (hI x hx.1 hx.2), hGx y (hI y hy.1 hy.2)] at this
    exact this
  · have h3 := (hder x (hI x hx.1 hx.2)).continuousAt
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    show (G y).re = (Pw d y).re
    rw [hGx y (hI y hy.1 hy.2)]
  · have h3 := (hder 0 (by rwa [abs_zero])).continuousAt.tendsto
    rw [Complex.ofReal_zero, hG0, Complex.zero_re] at h3
    refine tendsto_nhdsWithin_iff.2 ⟨(h3.mono_left nhdsWithin_le_nhds).congr' ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hr] with y hy
      show (G y).re = (Pw d y).re
      rw [hGx y (hI y hy.1 hy.2)]
    · filter_upwards [Ioo_mem_nhdsGT hr] with y hy
      have := (hs y ((hI y hy.1 hy.2).trans_le (hrδ.trans (min_le_left _ _)))).2 .right (by show (0:ℝ) < 1 * y; linarith [hy.1])
      have e : (1:ℝ) * (Pw d y).re = (Pw d y).re := one_mul _
      exact e ▸ this

end IGBlueprint.Lib.N50_2Fin
