import IGBlueprint.Lib.N27_1FinTA
import IGBlueprint.Lib.N27_1FinWall
import IGBlueprint.Lib.N27_1FinBdv

/-!
# Node 27.1: the secant argument along the corridor

`Corr.pair`: in the corridor coordinate the log chart has a continuous argument of divided
differences whose diagonal is `aC` minus the imaginary part of the log chart, and whose limit at the
tip gives the normalized secant argument of a log path from the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-- The log chart of the hull in the corridor coordinate. -/
def phiL (K : Set ℂ) (ℓ₁ : ℂ → ℂ) (u : ℂ) : ℂ := Lg (capOf K) (mapOf K) (zet ℓ₁ u)

theorem argOf_div {a b : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b w) (hw : w ≠ 0) :
    ArgOf (a - b) (z / w) := by
  have h1 : ArgOf (-b) w⁻¹ := by
    refine ⟨inv_ne_zero hw, ?_⟩
    conv_lhs => rw [hb.2]
    have h2 : cis (-b) = (cis b)⁻¹ := by
      unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [mul_inv, h2, norm_inv]; push_cast; rfl
  have := N27_2.arg_mul ha h1
  rwa [← sub_eq_add_neg, ← div_eq_mul_inv] at this

section

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
include C L

theorem Corr.exp_phiL {u : ℂ} (hu : u ∈ H) : Complex.exp (phiL K ℓ₁ u) = phys K o (G u) := by
  unfold phiL
  rw [phys_eq C.hull (C.zet_mem L hu), C.phys_zet L hu]

omit C in
theorem Logs.zet_diff : DifferentiableOn ℂ (zet ℓ₁) (S0 δ) := L.d1.const_mul _

theorem Corr.zet_inj : InjOn (zet ℓ₁) H := fun u hu w hw he => by
  refine C.phys_inj hu hw ?_
  show phys K o (G u) = phys K o (G w)
  rw [C.phys_zet L hu, C.phys_zet L hw, he]

theorem Corr.phiL_diff : DifferentiableOn ℂ (phiL K ℓ₁) H :=
  (Lg_diff C.hull.spec C.hull.zero).comp (L.zet_diff.mono subset_union_left) fun _ hu => C.zet_mem L hu

theorem Corr.phiL_inj : InjOn (phiL K ℓ₁) H := fun u hu w hw he => by
  refine C.phys_inj hu hw ?_
  show phys K o (G u) = phys K o (G w)
  rw [← C.exp_phiL L hu, ← C.exp_phiL L hw, he]

/-- The argument of the derivative of the disk coordinate. -/
theorem Corr.zet_arg {u : ℂ} (hu : u ∈ H) :
    ArgOf (aC K ℓ₁ ℓ₂ ℓ₃ u - turnArg K (zet ℓ₁ u)) (deriv (zet ℓ₁) u) := by
  have hz := C.zet_mem L hu
  have h1 := (C.aC_lift L).2 u hu
  have h2 := argOf_turnArg C.hull hz
  have hzd : DifferentiableAt ℂ (zet ℓ₁) u :=
    L.zet_diff.differentiableAt ((isOpen_S0 δ).mem_nhds (Or.inl hu))
  have hFd : DifferentiableAt ℂ (fun w => F K (E w)) (zet ℓ₁ u) := by
    by_contra h3
    exact h2.1 (deriv_zero_of_not_differentiableAt h3)
  have h3 : deriv (fun w => phys K o (G w)) u =
      deriv (fun w => F K (E w)) (zet ℓ₁ u) * deriv (zet ℓ₁) u := by
    have h4 := hFd.hasDerivAt.comp u hzd.hasDerivAt
    exact (h4.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_H.mem_nhds hu)
      fun w hw => C.phys_zet L hw)).deriv
  rw [h3] at h1
  have h5 := argOf_div h1 h2 h2.1
  rwa [mul_div_cancel_left₀ _ h2.1] at h5

theorem Corr.pair : ∃ Λ : ℂ × ℂ → ℝ, ContinuousOn Λ (H ×ˢ H) ∧
    (∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), ArgOf (Λ p) (N4_2.dd (phiL K ℓ₁) p.1 p.2)) ∧
    (∀ z ∈ H, Λ (z, z) = aC K ℓ₁ ℓ₂ ℓ₃ z - (phiL K ℓ₁ z).im) ∧
    ∀ {I : Set ℝ} {v : ℝ → ℂ} {τ t : ℝ}, LogArc I v → t ∈ I → τ < t →
      (∀ u ≤ τ, Complex.exp (v u) ∈ K) →
      Tendsto (Lg (capOf K) (mapOf K)) (𝓝[H] (o.a.w : ℂ)) (𝓝 (v τ)) →
      ∀ w ∈ H, v t = phiL K ℓ₁ w →
        Tendsto (fun z => Λ (z, w)) (𝓝[H] 0) (𝓝 (logSecants I v τ t - w.arg)) := by
  have h := C.hull
  have hδ := C.chart.pos
  have hSo := isOpen_S0 δ
  obtain ⟨M, hMc, hMa, hMn⟩ := exists_turnPair h.spec h.zero
  have hzc : ContinuousOn (zet ℓ₁) H := (L.zet_diff.mono subset_union_left).continuousOn
  -- the diagonal of the disk coordinate
  let a : ℂ → ℝ := fun u => aC K ℓ₁ ℓ₂ ℓ₃ u - turnArg K (zet ℓ₁ u)
  have ha : ContinuousOn a H := ((C.aC_lift L).1).sub
    ((continuousOn_turnArg h).comp hzc fun u hu => C.zet_mem L hu)
  obtain ⟨Z, hZc, hZa, hZd⟩ := exists_pair isOpen_H convex_H ⟨Complex.I, by rw [mem_H]; simp⟩
    (L.zet_diff.mono subset_union_left) (C.zet_inj L) ha fun u hu => C.zet_arg L hu
  refine ⟨fun p => M (zet ℓ₁ p.1) (zet ℓ₁ p.2) + Z p, ?_, ?_, fun z hz => ?_, ?_⟩
  · refine ContinuousOn.add ?_ hZc
    exact hMc.comp (f := fun p : ℂ × ℂ => (zet ℓ₁ p.1, zet ℓ₁ p.2))
      ((hzc.comp continuousOn_fst fun p hp => hp.1).prodMk (hzc.comp continuousOn_snd fun p hp => hp.2))
      fun p hp => ⟨C.zet_mem L hp.1, C.zet_mem L hp.2⟩
  · intro p hp
    have h1 := N27_2.arg_mul (hMa _ (C.zet_mem L hp.1) _ (C.zet_mem L hp.2)) (hZa p hp)
    convert h1 using 1
    by_cases he : p.1 = p.2
    · rw [he, dd_self, dd_self, dd_self]
      have h2 := ((Lg_diff h.spec h.zero).differentiableAt
        (isOpen_H.mem_nhds (C.zet_mem L hp.2))).hasDerivAt.comp p.2
        (L.zet_diff.differentiableAt (hSo.mem_nhds (Or.inl hp.2))).hasDerivAt
      exact h2.deriv
    · have hne : zet ℓ₁ p.1 ≠ zet ℓ₁ p.2 := (C.zet_inj L).ne hp.1 hp.2 he
      unfold N4_2.dd
      rw [ite_eq_right he, ite_eq_right hne, ite_eq_right he]
      unfold phiL
      field_simp [sub_ne_zero.2 hne, sub_ne_zero.2 he]
  · show M _ _ + Z (z, z) = _
    rw [hZd z hz]
    have := turnArg_eq h hMc hMa hMn (C.zet_mem L hz)
    show _ + (_ - turnArg K _) = _ - (Lg _ _ _).im
    rw [this]; ring
  intro I v τ t hv ht hτt hKv hvτ w hw hvt
  have h0 : (0 : ℂ) ∈ S0 δ := zero_mem_S0 hδ
  have hz0 : zet ℓ₁ 0 = (o.a.w : ℂ) := by
    unfold zet; rw [L.n1]; linear_combination (-(o.a.w : ℂ)) * Complex.I_sq
  have hzet0 : Tendsto (zet ℓ₁) (𝓝[H] 0) (𝓝 (o.a.w : ℂ)) := by
    have := (contAt_S0 L.zet_diff h0).tendsto
    rw [hz0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := (secant_tip h hv ht hτt hKv hvτ (C.zet_mem L hw) hvt hMc hMa hMn).comp
    (tendsto_nhdsWithin_iff.2 ⟨hzet0, eventually_mem_nhdsWithin.mono fun z hz => C.zet_mem L hz⟩)
  have h00 : (0 : ℂ) ∉ H := fun h2 => by rw [mem_H] at h2; simp at h2
  have h0c : (0 : ℂ) ∈ closure H := by simpa using real_closure_H 0
  obtain ⟨b, hbc, hba, hbt⟩ := ext_pair convex_H h0c h00 isOpen_H (L.zet_diff.mono subset_union_left)
    hzet0 (fun u hu he => by
      have := C.zet_mem L hu
      rw [he] at this; exact real_notin_H _ this) hZc hZa
  have hbw : ∀ w ∈ H, b w = (zet ℓ₁ w - o.a.w).arg - w.arg := by
    have hsp : ∀ w ∈ H, w ∈ Complex.slitPlane := fun w hw =>
      Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hw))
    have hsz : ∀ w ∈ H, 0 < (zet ℓ₁ w - (o.a.w : ℂ)).im := fun w hw => by
      have : 0 < (zet ℓ₁ w).im := C.zet_mem L hw
      simpa using this
    have hc : ContinuousOn (fun w => b w - ((zet ℓ₁ w - (o.a.w : ℂ)).arg - w.arg)) H := by
      refine hbc.sub (ContinuousOn.sub (fun w hw => ?_) fun w hw =>
        (Complex.continuousAt_arg (hsp w hw)).continuousWithinAt)
      exact ContinuousAt.comp_continuousWithinAt (f := fun w => zet ℓ₁ w - (o.a.w : ℂ)) (g := Complex.arg)
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (hsz w hw).ne')))
        ((hzc w hw).sub continuousWithinAt_const)
    have hint : ∀ w ∈ H, ∃ j : ℤ, b w - ((zet ℓ₁ w - (o.a.w : ℂ)).arg - w.arg) = j * fullTurn := by
      intro w hw
      have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (hsp w hw)
      have h2 := hba w hw
      rw [sub_zero] at h2
      refine argOf_diff h2 (argOf_div (argOf_arg fun h3 => ?_) (argOf_arg hw0) hw0)
      have := hsz w hw; rw [h3] at this; simp at this
    -- small points
    have hq : Tendsto (fun p : ℂ × ℂ => N4_2.dd (zet ℓ₁) p.1 p.2) (𝓝[H ×ˢ H] (0, 0))
        (𝓝 (deriv (zet ℓ₁) 0)) := by
      have h2 := (N4_2.continuousOn_dd hSo L.zet_diff).continuousAt
        ((hSo.prod hSo).mem_nhds (show ((0, 0) : ℂ × ℂ) ∈ S0 δ ×ˢ S0 δ from ⟨h0, h0⟩))
      have h3 := h2.tendsto
      rw [show N4_2.dd (zet ℓ₁) ((0, 0) : ℂ × ℂ).1 ((0, 0) : ℂ × ℂ).2 = deriv (zet ℓ₁) 0 from dd_self _ _] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨c, hc0, hcd⟩ := C.deriv_log L
    have hzd : deriv (zet ℓ₁) 0 = c := by
      have h2 := (hcd.const_mul (-Complex.I)).deriv
      have h3 : deriv (zet ℓ₁) 0 = -Complex.I * (c * Complex.I) := h2
      rw [h3]; linear_combination (-(c : ℂ)) * Complex.I_sq
    obtain ⟨a₀, -, ha₀⟩ := lift_lim (E := ℂ × ℂ) (convex_H.prod convex_H) hZc
      (N4_2.continuousOn_dd isOpen_H (L.zet_diff.mono subset_union_left)) hZa
      (z₀ := (0, 0)) (by rw [closure_prod_eq]; exact ⟨h0c, h0c⟩)
      (by rw [hzd]; exact_mod_cast hc0.ne') hq
    have hdiag : Tendsto (fun z : ℂ => (z, z)) (𝓝[H] 0) (𝓝[H ×ˢ H] (0, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun z : ℂ => (z, z)).tendsto 0).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => ⟨hz, hz⟩⟩
    have ha00 : a₀ = 0 := by
      have hnb : (𝓝[H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0c
      refine tendsto_nhds_unique (ha₀.comp hdiag) ?_
      have h2 : Tendsto (fun u => -(zet ℓ₁ u).re - π / 2 + (ℓ₂ u).im + (ℓ₃ u).im) (𝓝[H] 0) (𝓝 0) := by
        have h3 := (Complex.continuous_re.tendsto _).comp (contAt_S0 L.zet_diff h0).tendsto
        have h4 := (Complex.continuous_im.tendsto _).comp (contAt_S0 L.d2 h0).tendsto
        have h5 := (Complex.continuous_im.tendsto _).comp (contAt_S0 L.d3 h0).tendsto
        have h6 := ((h3.neg.sub_const (π / 2)).add h4).add h5
        have e : -(zet ℓ₁ 0).re - π / 2 + (ℓ₂ 0).im + (ℓ₃ 0).im = 0 := by
          rw [L.n2, L.n3, hz0, Complex.ofReal_re]; ring
        rw [e] at h6
        exact h6.mono_left nhdsWithin_le_nhds
      refine h2.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
      show _ = Z (u, u)
      rw [hZd u hu]
      show _ = aC _ _ _ _ _ - _
      unfold aC; ring
    rw [ha00] at ha₀
    obtain ⟨w₁, hw₁H, hw₁⟩ : ∃ w₁ ∈ H, b w₁ ∈ Icc (-(π / 2)) (π / 2) := by
      have h2 : ∀ᶠ p in 𝓝[H ×ˢ H] ((0, 0) : ℂ × ℂ), Z p ∈ Icc (-(π / 2)) (π / 2) :=
        ha₀.eventually (Icc_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
      obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 h2
      have hw₁ : ((r / 2 : ℝ) * Complex.I : ℂ) ∈ H := by rw [mem_H]; simp; exact hr
      have hnb : (𝓝[H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0c
      refine ⟨_, hw₁, isClosed_Icc.mem_of_tendsto (hbt _ hw₁) ?_⟩
      filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨r, hr, Subset.rfl⟩] with z hz
      refine hr' ⟨?_, hz.2, hw₁⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨hz.1, ?_⟩
      rw [dist_zero_right]; simp [abs_of_pos hr]; linarith
    obtain ⟨n, hn⟩ := hint w₁ hw₁H
    have hn0 : n = 0 := by
      have hft : fullTurn = 2 * π := rfl
      have hp := Real.pi_pos
      have h3 : (w₁.arg) ∈ Ioo 0 π := ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (le_of_lt hw₁H))
        fun h4 => by
          have h5 := (Complex.arg_eq_zero_iff.1 h4.symm).2
          have h6 : 0 < w₁.im := hw₁H
          linarith, lt_of_le_of_ne (Complex.arg_le_pi _) fun h4 => by
          have h5 := (Complex.arg_eq_pi_iff.1 h4).2
          have h6 : 0 < w₁.im := hw₁H
          linarith⟩
      have h4 : (zet ℓ₁ w₁ - (o.a.w : ℂ)).arg ∈ Icc 0 π :=
        ⟨Complex.arg_nonneg_iff.2 (hsz w₁ hw₁H).le, Complex.arg_le_pi _⟩
      have h5 : |(n : ℝ) * fullTurn| < fullTurn := by
        rw [← hn, abs_lt, hft]
        constructor <;> linarith [hw₁.1, hw₁.2, h3.1, h3.2, h4.1, h4.2]
      rw [abs_mul, abs_of_pos (by rw [hft]; positivity : 0 < fullTurn)] at h5
      have h6 : |(n : ℝ)| < 1 := by
        by_contra h7
        exact absurd h5 (not_lt.2 (le_mul_of_one_le_left (by rw [hft]; positivity) (not_lt.1 h7)))
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    intro w hw
    have h7 := connected_turn_constant convex_H.isPreconnected hc hint hw hw₁H
    beta_reduce at h7
    rw [hn, hn0, Int.cast_zero, zero_mul] at h7
    linarith
  have h8 := h1.add (hbt w hw)
  have e : logSecants I v τ t - (zet ℓ₁ w - (o.a.w : ℂ)).arg + b w = logSecants I v τ t - w.arg := by
    rw [hbw w hw]; ring
  rw [e] at h8
  exact h8

end

end IGBlueprint.Lib.N27_1Fin
