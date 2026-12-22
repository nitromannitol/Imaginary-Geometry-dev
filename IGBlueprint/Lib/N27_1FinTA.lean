import IGBlueprint.Lib.N27_1FinPL
import IGBlueprint.Lib.N27_1FinTip

/-!
# Node 27.1: the secant argument from the tip of a prefix

`ext_pair`: the argument of divided differences with one point at a boundary point.
`secant_tip`: the normalized secant argument of a log path from the tip of the hull `K` to a later
point is read in the log chart of the complement of `K`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

theorem ext_pair {S : Set ℂ} (hv : Convex ℝ S) {θ gθ : ℂ} (hθ : θ ∈ closure S)
    (hθS : θ ∉ S) {g : ℂ → ℂ} (hS : IsOpen S) (hg : DifferentiableOn ℂ g S)
    (hl : Tendsto g (𝓝[S] θ) (𝓝 gθ)) (hn : ∀ w ∈ S, g w ≠ gθ) {A : ℂ × ℂ → ℝ}
    (hA : ContinuousOn A (S ×ˢ S)) (hAl : ∀ p ∈ S ×ˢ S, ArgOf (A p) (N4_2.dd g p.1 p.2)) :
    ∃ a₀ : ℂ → ℝ, ContinuousOn a₀ S ∧ (∀ w ∈ S, ArgOf (a₀ w) ((g w - gθ) / (w - θ))) ∧
      ∀ w ∈ S, Tendsto (fun z => A (z, w)) (𝓝[S] θ) (𝓝 (a₀ w)) := by
  have hcl : ∀ w ∈ S, ((θ, w) : ℂ × ℂ) ∈ closure (S ×ˢ S) := fun w hw => by
    rw [closure_prod_eq]; exact ⟨hθ, subset_closure hw⟩
  have hlim : ∀ w ∈ S, ∃ a, ArgOf a ((g w - gθ) / (w - θ)) ∧
      Tendsto A (𝓝[S ×ˢ S] (θ, w)) (𝓝 a) := by
    intro w hw
    have hne : w ≠ θ := fun h => hθS (h ▸ hw)
    refine lift_lim (hv.prod hv) hA (N4_2.continuousOn_dd hS hg) hAl (hcl w hw)
      (div_ne_zero (sub_ne_zero.2 (hn w hw)) (sub_ne_zero.2 hne)) ?_
    have h1 : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝[S ×ˢ S] (θ, w)) (𝓝[S] θ) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (θ, w)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun p hp => hp.1⟩
    have h2 : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝[S ×ˢ S] (θ, w)) (𝓝 w) :=
      (continuous_snd.tendsto (θ, w)).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun p : ℂ × ℂ => g p.2) (𝓝[S ×ˢ S] (θ, w)) (𝓝 (g w)) :=
      ((hg.differentiableAt (hS.mem_nhds hw)).continuousAt.tendsto).comp h2
    have h4 := (h3.sub (hl.comp h1)).div (h2.sub (h1.mono_right nhdsWithin_le_nhds))
      (sub_ne_zero.2 hne)
    refine h4.congr' ?_
    have h5 : ∀ᶠ p : ℂ × ℂ in 𝓝[S ×ˢ S] (θ, w), p.1 - p.2 ≠ 0 := by
      have h6 := (h1.mono_right nhdsWithin_le_nhds).sub h2
      exact h6.eventually_ne (sub_ne_zero.2 hne.symm)
    filter_upwards [h5] with p hp
    unfold N4_2.dd
    rw [ite_eq_right (sub_ne_zero.1 hp)]
    show (g p.2 - g p.1) / (p.2 - p.1) = _
    rw [← neg_sub (g p.1), ← neg_sub p.1, neg_div_neg_eq]
  choose! a ha1 ha2 using hlim
  have he : ∀ w ∈ S, extendFrom (S ×ˢ S) A (θ, w) = a w := fun w hw =>
    extendFrom_eq (hcl w hw) (ha2 w hw)
  have hc : ContinuousOn (extendFrom (S ×ˢ S) A) ({θ} ×ˢ S) :=
    continuousOn_extendFrom (fun p hp => by
      obtain ⟨p1, p2⟩ := p
      obtain rfl : p1 = θ := hp.1
      exact hcl p2 hp.2) fun p hp => by
      obtain ⟨p1, p2⟩ := p
      obtain rfl : p1 = θ := hp.1
      exact ⟨_, ha2 p2 hp.2⟩
  refine ⟨a, ?_, ha1, fun w hw => (ha2 w hw).comp ?_⟩
  · refine ContinuousOn.congr (f := fun w => extendFrom (S ×ˢ S) A (θ, w))
      (hc.comp (by fun_prop) fun w hw => ⟨rfl, hw⟩) fun w hw => (he w hw).symm
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => ⟨hz, hw⟩⟩
    exact ((by fun_prop : Continuous fun z : ℂ => (z, w)).tendsto θ).mono_left nhdsWithin_le_nhds

theorem real_closure_H (θ : ℝ) : (θ : ℂ) ∈ closure H := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(θ : ℂ) + (ε / 2 : ℝ) * Complex.I, by rw [mem_H]; simp; linarith, ?_⟩
  rw [dist_eq_norm]
  simp [abs_of_pos hε]; linarith

theorem real_notin_H (θ : ℝ) : (θ : ℂ) ∉ H := fun h => by rw [mem_H] at h; simp at h

section Hull

variable {K : Set ℂ} (h : Hull K)
include h

/-- The correction is bounded above a boundary point at which it has a limit. -/
theorem cor_bounded {θ : ℝ} {b : ℂ}
    (hb : Tendsto (cor (capOf K) (mapOf K)) (𝓝[H] (θ : ℂ)) (𝓝 b)) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ z ∈ H ∩ Metric.ball (θ : ℂ) ρ, ∀ σ : ℝ, 0 ≤ σ →
      ‖cor (capOf K) (mapOf K) (z + σ * Complex.I)‖ ≤ C := by
  have h1 : ∀ᶠ z in 𝓝[H] (θ : ℂ), ‖cor (capOf K) (mapOf K) z‖ < ‖b‖ + 1 :=
    hb.norm.eventually_lt_const (by linarith)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have h2 : ContinuousOn (logAt D (diskB (capOf K) (mapOf K)) 0 0)
      (Metric.closedBall 0 (Real.exp (-(ρ / 2)))) :=
    (logAt_diskB h.spec h.zero).1.continuousOn.mono fun z hz => by
      show z ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff]
      refine (mem_closedBall_zero_iff.1 hz).trans_lt ?_
      rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn h2
  refine ⟨max C (‖b‖ + 1), ρ / 2, by linarith, fun z hz σ hσ => ?_⟩
  have hz1 : 0 < z.im := hz.1
  have him : (z + σ * Complex.I).im = z.im + σ := by simp
  rcases lt_or_ge (z + σ * Complex.I).im (ρ / 2) with h3 | h3
  · refine (le_of_lt (hρ' ⟨?_, ?_⟩)).trans (le_max_right _ _)
    · rw [Metric.mem_ball, dist_eq_norm]
      have h4 := hz.2
      rw [Metric.mem_ball, dist_eq_norm] at h4
      have h5 := (Complex.abs_re_le_norm (z - θ)).trans_lt h4
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h6 : (z + σ * Complex.I - θ).re = (z - θ).re := by simp
      have h7 : (z + σ * Complex.I - θ).im = z.im + σ := by simp
      rw [h6, h7, abs_of_nonneg (by linarith : 0 ≤ z.im + σ)]
      rw [him] at h3; linarith
    · show 0 < (z + σ * Complex.I).im
      rw [him]; linarith
  · refine (hC _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_E]
    exact Real.exp_le_exp.2 (by linarith)

/-- **The secant argument from the tip.** -/
theorem secant_tip {θ : ℝ} {I : Set ℝ} {v : ℝ → ℂ} (hv : LogArc I v) {τ t : ℝ} (ht : t ∈ I)
    (hτt : τ < t) (hKv : ∀ u ≤ τ, Complex.exp (v u) ∈ K)
    (hvτ : Tendsto (Lg (capOf K) (mapOf K)) (𝓝[H] (θ : ℂ)) (𝓝 (v τ))) {ζ : ℂ} (hζ : ζ ∈ H)
    (hvt : v t = Lg (capOf K) (mapOf K) ζ) {M : ℂ → ℂ → ℝ}
    (hc : ContinuousOn (Function.uncurry M) (H ×ˢ H))
    (ha : ∀ z ∈ H, ∀ w ∈ H, ArgOf (M z w) (N4_2.dd (Lg (capOf K) (mapOf K)) z w))
    (hn : ∀ z ∈ H, ∀ w ∈ H, (∀ τ : ℝ, 0 ≤ τ →
        ‖N4_2.dd (cor (capOf K) (mapOf K)) (z + τ * Complex.I) (w + τ * Complex.I)‖ < 1) →
          M z w ∈ Ioo (-π) 0) :
    Tendsto (fun z => M z ζ) (𝓝[H] (θ : ℂ)) (𝓝 (logSecants I v τ t - (ζ - θ).arg)) := by
  have hs := h.spec
  have h0 := h.zero
  set L := Lg (capOf K) (mapOf K) with hL
  have hLd : DifferentiableOn ℂ L H := Lg_diff hs h0
  have hθc := real_closure_H θ
  have hθn := real_notin_H θ
  have hLK : ∀ w ∈ H, ∀ u ≤ τ, L w ≠ v u := fun w hw u hu he => by
    have h1 := h.F_mem (E_mem_punc hw)
    rw [← phys_eq h hw, ← hL, he] at h1
    exact Hull.ext_disjoint h1 (hKv u hu)
  obtain ⟨a₀, ha₀c, ha₀l, ha₀t⟩ := ext_pair convex_H hθc hθn isOpen_H hLd hvτ
    (fun w hw => hLK w hw τ le_rfl) (A := Function.uncurry M) hc fun p hp => ha _ hp.1 _ hp.2
  -- the argument of `L w - v τ`
  let β : ℂ → ℝ := fun w => a₀ w + (w - θ).arg
  have hsub : ∀ w ∈ H, w - (θ : ℂ) ∈ Complex.slitPlane := fun w hw =>
    Complex.mem_slitPlane_iff.2 (Or.inr (by have : 0 < w.im := hw; simp; exact this.ne'))
  have hsub0 : ∀ w ∈ H, w - (θ : ℂ) ≠ 0 := fun w hw => Complex.slitPlane_ne_zero (hsub w hw)
  have hβc : ContinuousOn β H := ha₀c.add fun w hw =>
    ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => w - θ) (g := Complex.arg)
      (Complex.continuousAt_arg (hsub w hw)) (by fun_prop)
  have hβl : ∀ w ∈ H, ArgOf (β w) (L w - v τ) := fun w hw => by
    have h1 := N27_2.arg_mul (ha₀l w hw) (argOf_arg (hsub0 w hw))
    rwa [div_mul_cancel₀ _ (hsub0 w hw)] at h1
  -- the correction near the tip
  have hcorL : ∀ w ∈ H, cor (capOf K) (mapOf K) w = L w - capOf K + Complex.I * w := fun w hw => by
    rw [hL, Lg_eq hs h0 hw]; ring
  have hcor : Tendsto (cor (capOf K) (mapOf K)) (𝓝[H] (θ : ℂ))
      (𝓝 (v τ - capOf K + Complex.I * θ)) := by
    have h1 : Tendsto (fun w : ℂ => L w - capOf K + Complex.I * w) (𝓝[H] (θ : ℂ))
        (𝓝 (v τ - capOf K + Complex.I * θ)) :=
      (hvτ.sub_const _).add (((continuous_const.mul continuous_id).tendsto (θ : ℂ)).mono_left
        nhdsWithin_le_nhds)
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hcorL w hw).symm)
  obtain ⟨C, ρ, hρ, hC⟩ := cor_bounded h hcor
  have hC0 : 0 ≤ C := by
    have hz : (θ : ℂ) + (ρ / 2 : ℝ) * Complex.I ∈ H ∩ Metric.ball (θ : ℂ) ρ := by
      refine ⟨by rw [mem_H]; simp; linarith, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]; simp [abs_of_pos hρ]; linarith
    exact (norm_nonneg _).trans (hC _ hz 0 le_rfl)
  let W : ℝ → ℂ := fun Y => (θ : ℂ) + Y * Complex.I
  have hWim : ∀ Y, (W Y).im = Y := fun Y => by simp [W]
  have hWH : ∀ Y, 0 < Y → W Y ∈ H := fun Y hY => by rw [mem_H, hWim]; exact hY
  have hWcor : ∀ Y, ρ / 2 ≤ Y → ∀ σ : ℝ, 0 ≤ σ → ‖cor (capOf K) (mapOf K) (W Y + σ * Complex.I)‖ ≤ C := by
    intro Y hY σ hσ
    have hz : (θ : ℂ) + (ρ / 2 : ℝ) * Complex.I ∈ H ∩ Metric.ball (θ : ℂ) ρ := by
      refine ⟨by rw [mem_H]; simp; linarith, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]; simp [abs_of_pos hρ]; linarith
    have h1 := hC _ hz (Y - ρ / 2 + σ) (by linarith)
    convert h1 using 3
    simp only [W]; push_cast; ring
  -- high points
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ u ≤ τ, (v u).re ≤ B := by
    obtain ⟨R, hR⟩ := h.comp.isBounded.exists_norm_le
    have hR1 : 0 < R := (Real.exp_pos (v τ).re).trans_le (by
      rw [← Complex.norm_exp]; exact hR _ (hKv τ le_rfl))
    refine ⟨Real.log R, fun u hu => ?_⟩
    rw [Real.le_log_iff_exp_le hR1, ← Complex.norm_exp]
    exact hR _ (hKv u hu)
  obtain ⟨Y, hYρ, hYC, hYB⟩ : ∃ Y : ℝ, ρ ≤ Y ∧ 2 * C + ρ < Y ∧ B - capOf K + C < Y :=
    ⟨max ρ (max (2 * C + ρ + 1) (B - capOf K + C + 1)), le_max_left _ _,
      (by linarith [le_max_left (2 * C + ρ + 1) (B - capOf K + C + 1),
        le_max_right ρ (max (2 * C + ρ + 1) (B - capOf K + C + 1))]),
      (by linarith [le_max_right (2 * C + ρ + 1) (B - capOf K + C + 1),
        le_max_right ρ (max (2 * C + ρ + 1) (B - capOf K + C + 1))])⟩
  have hY0 : 0 < Y := hρ.trans_le hYρ
  have hLre : B < (L (W Y)).re := by
    rw [hL, Lg_eq hs h0 (hWH Y hY0)]
    have h1 := hWcor Y (by linarith) 0 le_rfl
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (cor (capOf K) (mapOf K) (W Y)))).1
    have h3 : (Complex.I * W Y).re = -Y := by rw [Complex.mul_re]; simp [hWim]
    rw [Complex.add_re, Complex.sub_re, h3, Complex.ofReal_re]
    linarith
  have ha₀Y : a₀ (W Y) ∈ Icc (-π) 0 := by
    refine isClosed_Icc.mem_of_tendsto (ha₀t (W Y) (hWH Y hY0)) ?_
    have hmem : H ∩ Metric.ball (θ : ℂ) ρ ∈ 𝓝[H] (θ : ℂ) := by
      rw [inter_comm]; exact Metric.mem_nhdsWithin_iff.2 ⟨ρ, hρ, Subset.rfl⟩
    filter_upwards [hmem] with z hz
    refine Ioo_subset_Icc_self (hn z hz.1 (W Y) (hWH Y hY0) fun σ hσ => ?_)
    have hd : Y - ρ < ‖W Y - z‖ := by
      have h1 : z.im < ρ := by
        have h2 := hz.2
        rw [Metric.mem_ball, dist_eq_norm] at h2
        have h3 := (Complex.abs_im_le_norm (z - θ)).trans_lt h2
        have h4 : (z - (θ : ℂ)).im = z.im := by simp
        rw [h4] at h3; exact (le_abs_self _).trans_lt h3
      have h2 := Complex.abs_im_le_norm (W Y - z)
      rw [Complex.sub_im, hWim] at h2
      linarith [le_abs_self (Y - z.im)]
    have hd0 : 0 < ‖W Y - z‖ := (by linarith : (0 : ℝ) ≤ Y - ρ).trans_lt hd
    have hne : z + σ * Complex.I ≠ W Y + σ * Complex.I := fun h1 => by
      rw [add_right_cancel h1, sub_self, norm_zero] at hd0; exact hd0.false
    unfold N4_2.dd
    rw [ite_eq_right hne, norm_div, show z + σ * Complex.I - (W Y + σ * Complex.I) = -(W Y - z) by ring,
      norm_neg, div_lt_one hd0]
    have h1 := hC z hz σ hσ
    have h2 := hWcor Y (by linarith) σ hσ
    have h3 := norm_sub_le (cor (capOf K) (mapOf K) (z + σ * Complex.I))
      (cor (capOf K) (mapOf K) (W Y + σ * Complex.I))
    linarith
  have hβY : β (W Y) = (L (W Y) - v τ).arg := by
    have h1 : (W Y - (θ : ℂ)).arg = π / 2 := by
      have : W Y - (θ : ℂ) = (Y : ℂ) * Complex.I := by simp [W]
      rw [this, Complex.arg_real_mul _ hY0, Complex.arg_I]
    have h2 : 0 < (L (W Y) - v τ).re := by
      rw [Complex.sub_re]; linarith [hB τ le_rfl]
    obtain ⟨n, hn'⟩ := argOf_diff (hβl _ (hWH Y hY0)) (argOf_arg (hβl _ (hWH Y hY0)).1)
    have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h2))
    have h4 : β (W Y) = a₀ (W Y) + π / 2 := by show a₀ _ + _ = _; rw [h1]
    have hn0 : n = 0 := by
      have hft : fullTurn = 2 * π := rfl
      have hp := Real.pi_pos
      have h5 : |(n : ℝ) * fullTurn| < fullTurn := by
        rw [← hn', abs_lt, hft, h4]
        constructor <;> linarith [ha₀Y.1, ha₀Y.2, h3.1, h3.2]
      rw [abs_mul, abs_of_pos (by rw [hft]; positivity : 0 < fullTurn)] at h5
      have h6 : |(n : ℝ)| < 1 := by
        by_contra h7
        exact absurd h5 (not_lt.2 (le_mul_of_one_le_left (by rw [hft]; positivity) (not_lt.1 h7)))
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [hn0, Int.cast_zero, zero_mul] at hn'
    linarith
  -- read along a segment in the half-plane
  let g : ℝ → ℂ := fun r => W Y + r * (ζ - W Y)
  have hgH : ∀ r ∈ Icc (0 : ℝ) 1, g r ∈ H := fun r hr => by
    have h1 := hWH Y hY0
    have h2 := convex_H.add_smul_sub_mem h1 hζ hr
    simpa [g] using h2
  have hgc : ContinuousOn g (Icc 0 1) := by fun_prop
  have hread := hv.read (u₁ := τ) (u₂ := t) ht hτt (c := fun r => L (g r))
    (hLd.continuousOn.comp hgc hgH) (by rw [hvt]; simp [g]) (fun r hr u hu => hLK _ (hgH r hr) u hu)
    (fun u hu => (hB u hu).trans_lt (by simpa [g] using hLre)) (α := fun r => β (g r))
    (hβc.comp hgc hgH) (fun r hr => hβl _ (hgH r hr)) (by simpa [g] using hβY)
  have hg1 : g 1 = ζ := by simp [g]
  rw [hread]
  have : β (g 1) - (ζ - θ).arg = a₀ ζ := by rw [hg1]; show a₀ ζ + _ - _ = _; ring
  rw [this]
  exact ha₀t ζ hζ

end Hull

end IGBlueprint.Lib.N27_1Fin
