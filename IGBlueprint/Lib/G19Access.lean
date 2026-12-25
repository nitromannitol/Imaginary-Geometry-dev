import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Complex.Harmonic.Analytic
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.G19Offset

/-! Imaginary Geometry IV, node G19, bounded components: near a boundary point with a one sided
access the continuous extension of the conformal map stays on the edge of the access and takes each
value once. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.G19

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

/-- A holomorphic function of a half disc which tends to zero at the diameter vanishes near it. -/
theorem zero_of_edge {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ h (halfDisk R))
    (h0 : ∀ y ∈ Ioo (-R) R, Tendsto h (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) :
    EqOn h 0 (halfDisk (R/2)) := by
  have hHo : IsOpen IGBlueprint.H := isOpen_upper
  have hsub : halfDisk (R/2) ⊆ halfDisk R := fun w hw =>
    ⟨hw.1, ball_subset_ball (by linarith) hw.2⟩
  have hDo : ∀ r : ℝ, IsOpen (halfDisk r) := fun r => hHo.inter isOpen_ball
  have hv : Harmonic (halfDisk R) (fun w => (h w).re) := fun w hw =>
    (hd.analyticAt ((hDo R).mem_nhds hw)).harmonicAt_re
  have hv0 : ∀ y ∈ Ioo (-R) R,
      Tendsto (fun w => (h w).re) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := fun y hy => by
    have := (continuous_re.tendsto (0:ℂ)).comp (h0 y hy)
    simpa [Function.comp_def] using this
  obtain ⟨u, hu, hue, -⟩ := Lib.N30_4Fin.odd_of_tendsto hv hv0 (u := R/2)
    ⟨by positivity, by linarith⟩
  obtain ⟨F, hF, hFe⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hu
  have hFd : DifferentiableOn ℂ F (ball 0 (R/2)) := hF.differentiableOn
  have hpre : IsPreconnected (halfDisk (R/2)) :=
    ((convex_upper).inter (convex_ball _ _)).isPreconnected
  have han : AnalyticOnNhd ℂ (fun w => F w - h w) (halfDisk (R/2)) :=
    ((hFd.mono fun w hw => hw.2).sub (hd.mono hsub)).analyticOnNhd (hDo _)
  have hne : (I * ((R/4 : ℝ) : ℂ)) ∈ halfDisk (R/2) := by
    refine ⟨?_, ?_⟩
    · show 0 < (I * ((R/4 : ℝ) : ℂ)).im
      simp
      positivity
    · rw [mem_ball_zero_iff, norm_mul, norm_I, one_mul, norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
  have hcst : ∃ c, ∀ w ∈ halfDisk (R/2), F w - h w = c := by
    rcases han.is_constant_or_isOpen hpre with h1 | h1
    · exact h1
    · exfalso
      have h2 := h1 _ Subset.rfl (hDo _)
      have h3 : (fun w => F w - h w) '' halfDisk (R/2) ⊆ {z | z.re = 0} := by
        rintro _ ⟨w, hw, rfl⟩
        have e1 : (F w).re = u w := hFe hw.2
        have e2 : u w = (h w).re := hue hw
        show (F w - h w).re = 0
        rw [sub_re, e1, e2, sub_self]
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h2 _ (mem_image_of_mem _ hne)
      have h4 : (F (I * ((R/4 : ℝ) : ℂ)) - h (I * ((R/4 : ℝ) : ℂ))) + ((ε/2 : ℝ) : ℂ) ∈
          (fun w => F w - h w) '' halfDisk (R/2) := by
        refine hb ?_
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have h5 : (F (I * ((R/4 : ℝ) : ℂ)) - h (I * ((R/4 : ℝ) : ℂ)) + ((ε/2 : ℝ) : ℂ)).re = 0 :=
        h3 h4
      have h6 : (F (I * ((R/4 : ℝ) : ℂ)) - h (I * ((R/4 : ℝ) : ℂ))).re = 0 :=
        h3 (mem_image_of_mem _ hne)
      rw [add_re, h6, ofReal_re, zero_add] at h5
      linarith
  obtain ⟨c, hc⟩ := hcst
  have hreal : ∀ t ∈ Ioo (-(R/2)) (R/2), F (t:ℂ) = c := by
    intro t ht
    have htb : (t:ℂ) ∈ ball (0:ℂ) (R/2) := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
      exact ht
    have htR : t ∈ Ioo (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hne' : (𝓝[IGBlueprint.H] (t:ℂ)).NeBot := neBot_upper t
    have h1 : Tendsto (fun w => F w - h w) (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 (F (t:ℂ) - 0)) :=
      (((hFd.differentiableAt (isOpen_ball.mem_nhds htb)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds).sub (h0 t htR)
    have h2 : Tendsto (fun w => F w - h w) (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 c) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds htb), self_mem_nhdsWithin]
        with w h3 h4
      exact (hc w ⟨h4, h3⟩).symm
    have := tendsto_nhds_unique h1 h2
    rwa [sub_zero] at this
  have hFc : EqOn F (fun _ => c) (ball 0 (R/2)) := by
    refine hF.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball _ _).isPreconnected (mem_ball_self (by positivity)) ?_
    have hcont : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ofReal_ne_zero.2 ht
    refine hcont.frequently (Eventually.frequently ?_)
    have h1 : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ Ioo (-(R/2)) (R/2) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1] with t ht using hreal t ht
  intro w hw
  have h1 := hc w hw
  rw [hFc hw.2] at h1
  show h w = 0
  linear_combination -h1

section Access

variable {f fb : ℂ → ℂ} {V : Set ℂ} {ξ R0 : ℝ} (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U)
  (hfim : f '' U = V) (hR0 : 0 < R0)
  (hfbc : ContinuousOn fb ({z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0)) (hfbe : EqOn fb f U)

include hfd hfi hfbc hfbe

omit hfd hfi hfbe hfbc in
theorem nhds_upper_le {w : ℂ} (hw : dist w ξ < R0) :
    𝓝[U] w ≤ 𝓝[{z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0] w :=
  nhdsWithin_le_of_mem <| inter_mem
    (mem_of_superset self_mem_nhdsWithin fun v hv => le_of_lt (show 0 < v.im from hv))
    (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball.2 hw)))

/-- The extension takes no value of the open half plane at a real point. -/
theorem bnd_not_mem (hfim : f '' U = V) (y : ℝ) (hy : dist (y:ℂ) ξ < R0) : fb y ∉ V := by
  intro h
  rw [← hfim] at h
  obtain ⟨w1, hw1, he⟩ := h
  have hUo : IsOpen U := isOpen_upper
  have hne : (𝓝[U] (y:ℂ)).NeBot := neBot_upper y
  have h1 : Tendsto f (𝓝[U] (y:ℂ)) (𝓝 (fb y)) := by
    have h2 : Tendsto fb (𝓝[U] (y:ℂ)) (𝓝 (fb y)) :=
      (hfbc (y:ℂ) ⟨by simp, mem_ball.2 hy⟩).mono_left (nhds_upper_le hy)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using hfbe hw
  have h3 : ContinuousAt (QuantumZipper.CA.univalentOPH hUo hfd hfi).symm (fb y) := by
    rw [← he]
    exact ((QuantumZipper.CA.differentiableOn_univalentOPH_symm hUo hfd hfi).differentiableAt
      ((QuantumZipper.CA.univalentOPH hUo hfd hfi).open_target.mem_nhds
        (mem_image_of_mem f hw1))).continuousAt
  have h4 : Tendsto (fun w => (QuantumZipper.CA.univalentOPH hUo hfd hfi).symm (f w))
      (𝓝[U] (y:ℂ)) (𝓝 w1) := by
    have := h3.tendsto.comp h1
    rwa [← he, QuantumZipper.CA.univalentOPH_symm_apply_apply hUo hfd hfi hw1] at this
  have h5 : Tendsto (fun w : ℂ => w) (𝓝[U] (y:ℂ)) (𝓝 w1) := by
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact QuantumZipper.CA.univalentOPH_symm_apply_apply hUo hfd hfi hw
  have h6 := tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h5
  have h7 : 0 < w1.im := hw1
  rw [← h6, ofReal_im] at h7
  exact lt_irrefl _ h7

include hR0 in
/-- Near a point with an access, the reading of the extension in the access chart. -/
theorem access_near (hfim : f '' U = V) {F0 : ℂ ≃ₜ ℂ} (h0 : F0 0 = fb ξ)
    (hsub : F0 '' (IGBlueprint.H ∩ IGBlueprint.D) ⊆ V)
    (hev : ∀ᶠ w in 𝓝[U] (ξ:ℂ), f w ∈ F0 '' (IGBlueprint.H ∩ IGBlueprint.D)) :
    ∃ r > (0:ℝ), r ≤ R0 ∧ ∀ w : ℂ, dist w ξ < r → 0 ≤ w.im → ‖F0.symm (fb w)‖ < 1 ∧
      (0 < w.im → 0 < (F0.symm (fb w)).im) ∧ (w.im = 0 → (F0.symm (fb w)).im = 0) := by
  have hg : ContinuousOn (fun w => F0.symm (fb w)) ({z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0) :=
    F0.symm.continuous.comp_continuousOn hfbc
  have hg0 : F0.symm (fb ξ) = 0 := by rw [← h0, F0.symm_apply_apply]
  have h1 : ∀ᶠ w in 𝓝[{z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0] (ξ:ℂ), ‖F0.symm (fb w)‖ < 1 := by
    have h2 : Tendsto (fun w => F0.symm (fb w)) (𝓝[{z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0] (ξ:ℂ))
        (𝓝 (F0.symm (fb ξ))) := hg (ξ:ℂ) ⟨by simp, mem_ball_self hR0⟩
    rw [hg0] at h2
    have := h2.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const one_pos
  obtain ⟨r1, hr1, hb1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨r2, hr2, hb2⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨r, hr, hrr1, hrr2, hrR⟩ : ∃ r, 0 < r ∧ r ≤ r1 ∧ r ≤ r2 ∧ r ≤ R0 :=
    ⟨min (min r1 r2) R0, lt_min (lt_min hr1 hr2) hR0, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hn : ∀ w : ℂ, dist w ξ < r → 0 ≤ w.im → ‖F0.symm (fb w)‖ < 1 :=
    fun w hw hwi => hb1 ⟨mem_ball.2 (hw.trans_le hrr1), hwi, mem_ball.2 (hw.trans_le hrR)⟩
  have hpos : ∀ w : ℂ, dist w ξ < r → 0 < w.im → 0 < (F0.symm (fb w)).im := by
    intro w hw hwi
    obtain ⟨z, hz, he⟩ := hb2 ⟨mem_ball.2 (hw.trans_le hrr2), hwi⟩
    rw [hfbe hwi, ← he, F0.symm_apply_apply]
    exact hz.1
  refine ⟨r, hr, hrR, fun w hw hwi => ⟨hn w hw hwi, hpos w hw, fun hw0 => ?_⟩⟩
  have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hw0])
  have hne : (𝓝[U] w).NeBot := hwre ▸ neBot_upper w.re
  have hge : 0 ≤ (F0.symm (fb w)).im := by
    have h2 : Tendsto (fun v => (F0.symm (fb v)).im) (𝓝[U] w) (𝓝 (F0.symm (fb w)).im) :=
      (continuous_im.tendsto _).comp ((hg w ⟨hwi, mem_ball.2 (hw.trans_le hrR)⟩).mono_left
        (nhds_upper_le (hw.trans_le hrR)))
    refine ge_of_tendsto h2 ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball.2 hw)),
      self_mem_nhdsWithin] with v hv hvi
    exact (hpos v (mem_ball.1 hv) hvi).le
  refine le_antisymm (not_lt.1 fun hlt => ?_) hge
  have h3 : fb w ∈ V := by
    have h4 : F0.symm (fb w) ∈ IGBlueprint.H ∩ IGBlueprint.D :=
      ⟨hlt, mem_ball_zero_iff.2 (hn w hw hwi)⟩
    have := hsub (mem_image_of_mem F0 h4)
    rwa [F0.apply_symm_apply] at this
  rw [← hwre] at h3
  exact bnd_not_mem hfd hfi hfbc hfbe hfim w.re (by rw [hwre]; exact hw.trans_le hrR) h3

include hR0 in
/-- Near a point with an access, the extension is on the edge of the access at real points and
takes every value only once there. -/
theorem access_inj (hfim : f '' U = V) {F0 : ℂ ≃ₜ ℂ} (h0 : F0 0 = fb ξ)
    (hsub : F0 '' (IGBlueprint.H ∩ IGBlueprint.D) ⊆ V)
    (hev : ∀ᶠ w in 𝓝[U] (ξ:ℂ), f w ∈ F0 '' (IGBlueprint.H ∩ IGBlueprint.D)) :
    ∃ r > (0:ℝ), (∀ y : ℝ, |y - ξ| < r → fb y ∈ F0 '' (Complex.ofReal '' Ioo (-1) 1)) ∧
      ∀ y1 y2 : ℝ, |y1 - ξ| < r → |y2 - ξ| < r → fb y1 = fb y2 → y1 = y2 := by
  obtain ⟨r, hr, hrR, hnear⟩ := access_near hfd hfi hR0 hfbc hfbe hfim h0 hsub hev
  have hdr : ∀ y : ℝ, dist (y:ℂ) (ξ:ℂ) = |y - ξ| := fun y => by
    rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  have hreal : ∀ y : ℝ, |y - ξ| < r → fb y = F0 (((F0.symm (fb y)).re : ℝ) : ℂ) ∧
      (F0.symm (fb y)).re ∈ Ioo (-1 : ℝ) 1 := by
    intro y hy
    obtain ⟨h1, -, h3⟩ := hnear y (by rwa [hdr]) (by simp)
    have him := h3 (ofReal_im y)
    have e : (((F0.symm (fb y)).re : ℝ) : ℂ) = F0.symm (fb y) :=
      Complex.ext (by simp) (by simp [him])
    refine ⟨by rw [e, F0.apply_symm_apply], ?_⟩
    have := (abs_re_le_norm (F0.symm (fb y))).trans_lt h1
    exact abs_lt.1 this
  refine ⟨r, hr, fun y hy => ?_, fun y1 y2 hy1 hy2 he => ?_⟩
  · obtain ⟨h1, h2⟩ := hreal y hy
    rw [h1]
    exact mem_image_of_mem _ (mem_image_of_mem _ h2)
  by_contra hne
  wlog hlt : y1 < y2 generalizing y1 y2 with H
  · exact H y2 y1 hy2 hy1 he.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (y1 + y2) / 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (y2 - y1) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hin : ∀ w : ℂ, dist w (m:ℂ) ≤ ρ → dist w (ξ:ℂ) < r := by
    intro w hw
    have h1 := dist_triangle w (m:ℂ) (ξ:ℂ)
    rw [hdr m] at h1
    have a1 := abs_lt.1 hy1
    have a2 := abs_lt.1 hy2
    have h2 : |m - ξ| < r - ρ := by
      rw [abs_lt, hm, hρ]
      constructor <;> linarith
    linarith
  obtain ⟨g, hgdef⟩ : ∃ g : ℂ → ℂ, g = fun w => F0.symm (fb w) := ⟨_, rfl⟩
  have hgc : ContinuousOn g ({z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0) := by
    rw [hgdef]
    exact F0.symm.continuous.comp_continuousOn hfbc
  obtain ⟨K1, hK1⟩ : ∃ K1 : Set ℂ, K1 = closedBall (m:ℂ) ρ ∩ {z | 0 ≤ z.im} := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Set ℂ, W = ball (m:ℂ) ρ ∩ U := ⟨_, rfl⟩
  have hK1c : IsCompact K1 := hK1 ▸
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  have hUo : IsOpen U := isOpen_upper
  have hWo : IsOpen W := hW ▸ isOpen_ball.inter hUo
  have hWU : W ⊆ U := hW ▸ inter_subset_right
  have hWK : W ⊆ K1 := by
    rw [hW, hK1]
    exact fun w hw => ⟨ball_subset_closedBall hw.1, le_of_lt (show 0 < w.im from hw.2)⟩
  have hgK : ContinuousOn g K1 := hgc.mono fun w hw => by
    rw [hK1] at hw
    exact ⟨hw.2, mem_ball.2 ((hin w (mem_closedBall.1 hw.1)).trans_le hrR)⟩
  have hgn : ∀ w ∈ K1, ‖g w‖ < 1 := by
    intro w hw
    rw [hK1] at hw
    rw [hgdef]
    exact (hnear w (hin w (mem_closedBall.1 hw.1)) hw.2).1
  have hgo : IsOpen (g '' W) := by
    have h1 : IsOpen (f '' W) :=
      QuantumZipper.CA.isOpen_image_of_injOn' hWo (hfd.mono hWU) (hfi.mono hWU)
    have e : g '' W = F0.symm '' (f '' W) := by
      rw [image_image, hgdef]
      exact image_congr fun w hw => by
        show F0.symm (fb w) = F0.symm (f w)
        rw [hfbe (hWU hw)]
    rw [e]
    exact F0.symm.isOpenMap _ h1
  have hgre : ∀ t : ℝ, |t - ξ| < r → (g t).im = 0 := by
    intro t ht
    rw [hgdef]
    exact (hnear t (by rwa [hdr]) (by simp)).2.2 (ofReal_im t)
  have h12 : g y1 = g y2 := by rw [hgdef]; show F0.symm (fb y1) = F0.symm (fb y2); rw [he]
  have hseg : ∀ t : ℝ, t ∈ Icc y1 y2 → g t = g y1 := by
    intro y0 hy0
    by_contra hv
    have hy0ξ : |y0 - ξ| < r := by
      have a1 := abs_lt.1 hy1
      have a2 := abs_lt.1 hy2
      rw [abs_lt]
      constructor <;> linarith [hy0.1, hy0.2]
    have hv1im := hgre y1 hy1
    have hv2im := hgre y0 hy0ξ
    have hre : (g y0).re ≠ (g y1).re := fun h => hv (Complex.ext h (by rw [hv1im, hv2im]))
    obtain ⟨v1, hv1⟩ : ∃ v1 : ℝ, v1 = (g y1).re := ⟨_, rfl⟩
    obtain ⟨v2, hv2⟩ : ∃ v2 : ℝ, v2 = (g y0).re := ⟨_, rfl⟩
    rw [← hv1, ← hv2] at hre
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = |v2 - v1| / 2 := ⟨_, rfl⟩
    have hd0 : 0 < d := by
      rw [hd]
      exact half_pos (abs_pos.2 (sub_ne_zero.2 hre))
    obtain ⟨c, hc⟩ : ∃ c : Set ℂ, c = sphere (m:ℂ) ρ ∩ {z | 0 ≤ z.im} := ⟨_, rfl⟩
    have hcK : c ⊆ K1 := by
      rw [hc, hK1]
      exact inter_subset_inter_left _ sphere_subset_closedBall
    have hcc : IsCompact c := hc ▸
      (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_im)
    obtain ⟨T, hT⟩ : ∃ T : Set ℂ, T = (g '' c) ∩ {z | d ≤ |z.re - v1|} := ⟨_, rfl⟩
    have hTc : IsCompact T := hT ▸ (hcc.image_of_continuousOn (hgK.mono hcK)).inter_right
      (isClosed_le continuous_const ((continuous_re.sub continuous_const).abs))
    have hTim : ∀ z ∈ T, 0 < z.im := by
      intro z hz
      rw [hT] at hz
      obtain ⟨⟨w, hw, rfl⟩, hzd⟩ := hz
      have hwK := hcK hw
      rw [hc] at hw
      have hws : dist w (m:ℂ) = ρ := mem_sphere.1 hw.1
      rcases (show 0 ≤ w.im from hw.2).lt_or_eq with hwi | hwi
      · rw [hgdef]
        exact (hnear w (hin w hws.le) hwi.le).2.1 hwi
      · exfalso
        have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [← hwi])
        have h1 : |w.re - m| = ρ := by
          rw [← hws, ← hwre, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, ofReal_re]
        have h2 : g w = g y1 := by
          rcases (abs_eq hρ0.le).1 h1 with h | h
          · have : w.re = y2 := by rw [hm, hρ] at h; linarith
            rw [← hwre, this, h12]
          · have : w.re = y1 := by rw [hm, hρ] at h; linarith
            rw [← hwre, this]
        have h3 : d ≤ |(g w).re - v1| := hzd
        rw [h2, ← hv1, sub_self, abs_zero] at h3
        linarith
    obtain ⟨η, hη, hηT⟩ : ∃ η > (0:ℝ), ∀ z ∈ T, η ≤ z.im := by
      rcases T.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
      · obtain ⟨z0, hz0, hmin⟩ := hTc.exists_isMinOn h continuous_im.continuousOn
        exact ⟨z0.im, hTim z0 hz0, fun z hz => hmin hz⟩
    -- a point of the image of the half disc near `g y0`
    have hy0m : |y0 - m| < ρ := by
      have h1 : y0 ≠ y1 := fun h => hv (by rw [h])
      have h2 : y0 ≠ y2 := fun h => hv (by rw [h, h12])
      have h3 := lt_of_le_of_ne hy0.1 (Ne.symm h1)
      have h4 := lt_of_le_of_ne hy0.2 h2
      rw [abs_lt, hm, hρ]
      constructor <;> linarith
    obtain ⟨w, hwW, hwg⟩ : ∃ w ∈ W, dist (g w) (g y0) < min d η := by
      have hy0R : dist (y0:ℂ) ξ < R0 := by rw [hdr]; exact hy0ξ.trans_le hrR
      have h1 : ContinuousWithinAt g ({z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0) (y0:ℂ) :=
        hgc _ ⟨by simp, mem_ball.2 hy0R⟩
      have h2 : ∀ᶠ w in 𝓝[U] (y0:ℂ), dist (g w) (g y0) < min d η :=
        (h1.mono_left (nhds_upper_le hy0R)).eventually (ball_mem_nhds _ (lt_min hd0 hη))
      have h3 : ∀ᶠ w in 𝓝[U] (y0:ℂ), w ∈ ball (m:ℂ) ρ := by
        refine nhdsWithin_le_nhds (isOpen_ball.mem_nhds ?_)
        rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
        exact hy0m
      have hne0 : (𝓝[U] (y0:ℂ)).NeBot := neBot_upper y0
      obtain ⟨w, ⟨h4, h5⟩, h6⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
      exact ⟨w, hW ▸ ⟨h5, h6⟩, h4⟩
    obtain ⟨q, hq⟩ : ∃ q, q = g w := ⟨_, rfl⟩
    rw [← hq] at hwg
    have hwU : 0 < w.im := hWU hwW
    have hqim : 0 < q.im := by
      have hwK := hWK hwW
      rw [hK1] at hwK
      rw [hq, hgdef]
      exact (hnear w (hin w (mem_closedBall.1 hwK.1)) hwK.2).2.1 hwU
    have hqd : |q.re - v2| < d ∧ q.im < η := by
      rw [dist_eq_norm] at hwg
      have h1 := abs_re_le_norm (q - g y0)
      have h2 := abs_im_le_norm (q - g y0)
      rw [sub_re, ← hv2] at h1
      rw [sub_im, hv2im, sub_zero] at h2
      exact ⟨h1.trans_lt (hwg.trans_le (min_le_left _ _)),
        (le_abs_self _).trans_lt (h2.trans_lt (hwg.trans_le (min_le_right _ _)))⟩
    obtain ⟨s, hs, hsv⟩ : ∃ s : ℝ, |s| = 1 ∧ s * (v2 - v1) = |v2 - v1| := by
      rcases le_total 0 (v2 - v1) with h | h
      · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos h]⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Set ℂ, σ = (fun t : ℝ => q + ((s * t : ℝ) : ℂ)) '' Icc 0 4 := ⟨_, rfl⟩
    have hσp : IsPreconnected σ := hσ ▸
      (convex_Icc (0:ℝ) 4).isPreconnected.image _ (Continuous.continuousOn (by fun_prop))
    have hσim : ∀ z ∈ σ, z.im = q.im := by
      intro z hz
      rw [hσ] at hz
      obtain ⟨t, -, rfl⟩ := hz
      simp
    have hσre : ∀ z ∈ σ, d ≤ |z.re - v1| := by
      intro z hz
      rw [hσ] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have h1 : d ≤ s * (q.re - v1) := by
        have h2 : |s * (q.re - v2)| < d := by rw [abs_mul, hs, one_mul]; exact hqd.1
        have h3 := (abs_lt.1 h2).1
        have h4 : s * (q.re - v1) = s * (q.re - v2) + s * (v2 - v1) := by ring
        rw [h4, hsv]
        rw [hd] at h3 ⊢
        linarith
      have hss : s * s = 1 := by
        rw [← abs_mul_abs_self, hs, one_mul]
      have e : s * ((q + ((s * t : ℝ) : ℂ)).re - v1) = s * (q.re - v1) + t := by
        rw [add_re, ofReal_re]
        linear_combination t * hss
      have h5 : d ≤ s * ((q + ((s * t : ℝ) : ℂ)).re - v1) := by rw [e]; linarith [ht.1]
      have h6 := h5.trans (le_abs_self _)
      rwa [abs_mul, hs, one_mul] at h6
    have hqσ : q ∈ σ := by
      rw [hσ]
      exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
    have hsubσ : σ ⊆ g '' W := by
      refine hσp.subset_of_closure_inter_subset hgo ⟨q, hqσ, hq ▸ mem_image_of_mem g hwW⟩ ?_
      rintro z ⟨hz1, hzσ⟩
      have hz2 : z ∈ g '' K1 :=
        closure_minimal (image_mono hWK) (hK1c.image_of_continuousOn hgK).isClosed hz1
      obtain ⟨w', hw', he'⟩ := hz2
      have hw'2 := hw'
      rw [hK1] at hw'2
      have hzim : 0 < z.im := by rw [hσim z hzσ]; exact hqim
      have hw'i : 0 < w'.im := by
        refine (show 0 ≤ w'.im from hw'2.2).lt_of_ne fun h => ?_
        have hwre : ((w'.re : ℝ) : ℂ) = w' := Complex.ext (by simp) (by simp [← h])
        have h1 := (hnear w' (hin w' (mem_closedBall.1 hw'2.1)) hw'2.2).2.2 h.symm
        have h2 : g w' = F0.symm (fb w') := by rw [hgdef]
        rw [← h2, he'] at h1
        linarith
      have hw'b : dist w' (m:ℂ) < ρ := by
        refine lt_of_le_of_ne (mem_closedBall.1 hw'2.1) fun h => ?_
        have h1 : z ∈ T := by
          rw [hT, hc]
          exact ⟨⟨w', ⟨mem_sphere.2 h, hw'2.2⟩, he'⟩, hσre z hzσ⟩
        have h2 := hηT z h1
        rw [hσim z hzσ] at h2
        linarith [hqd.2]
      exact ⟨w', hW ▸ ⟨mem_ball.2 hw'b, hw'i⟩, he'⟩
    have hend : q + ((s * 4 : ℝ) : ℂ) ∈ σ := by
      rw [hσ]
      exact ⟨4, ⟨by norm_num, le_rfl⟩, rfl⟩
    obtain ⟨w', hw', he'⟩ := hsubσ hend
    have h1 := hgn w' (hWK hw')
    rw [he'] at h1
    have h2 : ‖q‖ < 1 := hq ▸ hgn w (hWK hwW)
    have h3 := norm_sub_le (q + ((s * 4 : ℝ) : ℂ)) q
    rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul] at h3
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at h3
    linarith
  -- the extension is constant on the segment, hence the map is constant
  obtain ⟨p, hp⟩ : ∃ p, p = fb y1 := ⟨_, rfl⟩
  have hfbseg : ∀ t : ℝ, t ∈ Icc y1 y2 → fb t = p := by
    intro t ht
    have h1 := hseg t ht
    rw [hgdef] at h1
    rw [hp]
    exact F0.symm.injective h1
  have hmap : ∀ w ∈ halfDisk ρ, (m:ℂ) + w ∈ U := by
    intro w hw
    have h1 : 0 < w.im := hw.1
    show 0 < ((m:ℂ) + w).im
    simpa using h1
  have hhd : DifferentiableOn ℂ (fun w => f ((m:ℂ) + w) - p) (halfDisk ρ) := by
    intro w hw
    exact (((hfd.differentiableAt (hUo.mem_nhds (hmap w hw))).comp w
      (differentiableAt_id.const_add _)).sub_const p).differentiableWithinAt
  have hh0 : ∀ t ∈ Ioo (-ρ) ρ,
      Tendsto (fun w => f ((m:ℂ) + w) - p) (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 0) := by
    intro t ht
    have hmt : m + t ∈ Icc y1 y2 := by
      constructor <;> linarith [ht.1, ht.2]
    have hmR : dist (((m + t : ℝ)) : ℂ) ξ < R0 := by
      refine lt_of_lt_of_le ?_ hrR
      rw [hdr]
      have a1 := abs_lt.1 hy1
      have a2 := abs_lt.1 hy2
      rw [abs_lt]
      constructor <;> linarith [hmt.1, hmt.2]
    have h0m : Tendsto (fun w : ℂ => (m:ℂ) + w) (𝓝[IGBlueprint.H] (t:ℂ))
        (𝓝 ((m + t : ℝ) : ℂ)) := by
      rw [ofReal_add]
      exact ((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun w : ℂ => (m:ℂ) + w) (𝓝[IGBlueprint.H] (t:ℂ))
        (𝓝[{z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0] ((m + t : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0m ?_
      filter_upwards [self_mem_nhdsWithin, h0m.eventually (isOpen_ball.mem_nhds (mem_ball.2 hmR))]
        with w hw hwb
      have h2 : 0 < w.im := hw
      exact ⟨show 0 ≤ ((m:ℂ) + w).im by simpa using h2.le, hwb⟩
    have h2 : Tendsto fb (𝓝[{z : ℂ | 0 ≤ z.im} ∩ ball (ξ:ℂ) R0] ((m + t : ℝ) : ℂ)) (𝓝 p) := by
      have := hfbc ((m + t : ℝ) : ℂ) ⟨show 0 ≤ (((m + t : ℝ) : ℂ)).im by rw [ofReal_im],
        mem_ball.2 hmR⟩
      rwa [ContinuousWithinAt, hfbseg _ hmt] at this
    have h3 := (h2.comp h1).sub_const p
    rw [sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h4 : 0 < w.im := hw
    show fb ((m:ℂ) + w) - p = f ((m:ℂ) + w) - p
    rw [hfbe (show 0 < ((m:ℂ) + w).im by simpa using h4)]
  have hz := zero_of_edge hρ0 hhd hh0
  have hpt : ∀ t : ℝ, 0 < t → t < ρ/2 → I * (t:ℂ) ∈ halfDisk (ρ/2) := by
    intro t h1 h2
    refine ⟨?_, ?_⟩
    · show 0 < (I * (t:ℂ)).im
      simpa using h1
    · rw [mem_ball_zero_iff, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg h1.le]
      exact h2
  have hx1 := hpt (ρ/4) (by positivity) (by linarith)
  have hx2 := hpt (ρ/8) (by positivity) (by linarith)
  have e1 : f ((m:ℂ) + I * ((ρ/4 : ℝ) : ℂ)) = p := sub_eq_zero.1 (hz hx1)
  have e2 : f ((m:ℂ) + I * ((ρ/8 : ℝ) : ℂ)) = p := sub_eq_zero.1 (hz hx2)
  have hsm : ∀ t : ℝ, 0 < t → (m:ℂ) + I * (t:ℂ) ∈ U := by
    intro t ht
    show 0 < ((m:ℂ) + I * (t:ℂ)).im
    simpa using ht
  have h5 := hfi (hsm (ρ/4) (by positivity)) (hsm (ρ/8) (by positivity)) (e1.trans e2.symm)
  have h6 := congrArg Complex.im h5
  simp at h6
  linarith

end Access

end IGBlueprint.Lib.G19
