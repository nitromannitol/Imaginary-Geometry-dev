import IGBlueprint.Lib.N27_6FinRte

/-!
# Node 27.6: the wall side of the sector

`real_turn`: the turning of a chart which is real on a segment from the origin is constant there. `chart_flat`: near a real point at
which the chart is real it extends to a flat map, it covers a half ball, and the lift of its argument tends to zero if the turning
vanishes. `wallSide`: part 4.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall

theorem argOf_zero {r : ℝ} (hr : 0 < r) : ArgOf 0 (r : ℂ) :=
  ⟨Complex.ofReal_ne_zero.2 hr.ne', by simp [cis, abs_of_pos hr]⟩

/-- The turning along a real segment. -/
theorem real_turn {K : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (hL : PairLift K f L) (hf : ContinuousOn f K) {t t₂ : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ((s * t : ℝ) : ℂ) ∈ K) (h2 : (t₂ : ℂ) ∈ K) (hne : ∀ s ∈ Icc (0 : ℝ) 1, s * t ≠ t₂)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, (f ((s * t : ℝ) : ℂ)).im = 0) (hr2 : (f t₂).im = 0) (h0 : L 0 t₂ = 0) : L t t₂ = 0 := by
  set q : ℝ → ℂ := fun s => (f t₂ - f ((s * t : ℝ) : ℂ)) / ((t₂ : ℂ) - ((s * t : ℝ) : ℂ)) with hq
  have hne' : ∀ s ∈ Icc (0 : ℝ) 1, ((s * t : ℝ) : ℂ) ≠ t₂ := fun s hs h => hne s hs (Complex.ofReal_injective h)
  have hc1 : ContinuousOn (fun s : ℝ => f ((s * t : ℝ) : ℂ)) (Icc 0 1) :=
    hf.comp (by fun_prop) fun s hs => hK s hs
  have hqc : ContinuousOn q (Icc 0 1) := (continuousOn_const.sub hc1).div (by fun_prop)
    fun s hs => sub_ne_zero.2 (hne' s hs).symm
  have ha : ∀ s ∈ Icc (0 : ℝ) 1, ArgOf (L ((s * t : ℝ) : ℂ) t₂) (q s) := fun s hs =>
    (hL.2 _ (hK s hs) _ h2 (hne' s hs)).1
  have hqr : ∀ s ∈ Icc (0 : ℝ) 1, q s = ((q s).re : ℂ) := fun s hs => by
    have h3 : f t₂ = ((f t₂).re : ℂ) := Complex.ext rfl hr2
    have h4 : f ((s * t : ℝ) : ℂ) = ((f ((s * t : ℝ) : ℂ)).re : ℂ) := Complex.ext rfl (hr s hs)
    refine Complex.ext rfl ?_
    show ((f t₂ - f ((s * t : ℝ) : ℂ)) / ((t₂ : ℂ) - ((s * t : ℝ) : ℂ))).im = 0
    rw [h3, h4, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hq0 : 0 < (q 0).re := by
    have h3 := ha 0 h01
    rw [zero_mul, Complex.ofReal_zero, h0] at h3
    have h4 := h3.2
    rw [show cis 0 = 1 by simp [cis], mul_one] at h4
    rw [h4, Complex.ofReal_re]; exact norm_pos_iff.2 h3.1
  have hqp : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (q s).re := fun s hs => by
    by_contra hn
    push Not at hn
    have h3 : ContinuousOn (fun s => (q s).re) (Icc 0 s) :=
      (Complex.continuous_re.comp_continuousOn hqc).mono (Icc_subset_Icc_right hs.2)
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs.1 h3 ⟨hn, hq0.le⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs.2⟩
    refine (ha u hu').1 ?_
    rw [hqr u hu', show (q u).re = 0 from hu0, Complex.ofReal_zero]
  have hLc : ContinuousOn (fun s : ℝ => L ((s * t : ℝ) : ℂ) t₂) (Icc 0 1) :=
    hL.1.comp (f := fun s : ℝ => (((s * t : ℝ) : ℂ), (t₂ : ℂ))) (by fun_prop) fun s hs => ⟨hK s hs, h2, hne' s hs⟩
  have h5 := N27_4Fin.lift_diff (S := Icc (0 : ℝ) 1) isPreconnected_Icc hLc (continuousOn_const (c := (0 : ℝ))) ha
    (fun s hs => by rw [hqr s hs]; exact argOf_zero (hqp s hs)) (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ h01
  simp only [one_mul, zero_mul, Complex.ofReal_zero, h0, sub_zero] at h5
  exact h5

/-- **The chart at a real point at which it is real.** -/
theorem chart_flat {r₁ r₂ : ℝ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ f (halfDisk r₁))
    (hi : InjOn f (halfDisk r₁)) (hc : ContinuousOn f (closure (halfDisk r₁))) (hm : MapsTo f (halfDisk r₁) (halfDisk r₂))
    (hL : PairLift (closure (halfDisk r₁)) f L) (hα : ∀ z ∈ halfDisk r₁, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z)))
    {y ε : ℝ} (hε : 0 < ε) (hin : ∀ t : ℝ, |t - y| < ε → |t| < r₁ ∧ (f t).im = 0)
    (hL0 : ∀ s t : ℝ, |s - y| < ε → |t - y| < ε → s ≠ t → L s t = 0) :
    (∃ ρ > 0, ∀ z ∈ H ∩ ball (((f y).re : ℝ) : ℂ) ρ, ∃ w ∈ halfDisk r₁, f w = z) ∧ Tendsto α (𝓝[H] (y : ℂ)) (𝓝 0) := by
  -- a small ball
  have hy1 : |y| < r₁ := (hin y (by simpa using hε)).1
  obtain ⟨ρ, hρ, hρε, hρr⟩ : ∃ ρ > 0, ρ ≤ ε ∧ ball (y : ℂ) ρ ⊆ ball 0 r₁ :=
    ⟨min ε (r₁ - |y|), lt_min hε (by linarith), min_le_left _ _, fun z hz => by
      have h1 := mem_ball_iff_norm.1 hz
      have h2 := norm_le_norm_add_norm_sub' z (y : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      rw [mem_ball_zero_iff]
      linarith [min_le_right ε (r₁ - |y|)]⟩
  have hsub : H ∩ ball (y : ℂ) ρ ⊆ halfDisk r₁ := fun z hz => ⟨hz.1, hρr hz.2⟩
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) ρ → |t - y| < ε := fun t ht => by
    have h1 := mem_ball_iff_norm.1 ht
    rw [← Complex.ofReal_sub, Complex.norm_real] at h1
    exact h1.trans_le hρε
  have hlim : ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) ρ → Tendsto f (𝓝[H ∩ ball (y : ℂ) ρ] (t : ℂ)) (𝓝 (f t)) := fun t ht =>
    (hc t (real_mem (hin t (hreal t ht)).1)).mono_left (nhdsWithin_mono _ (hsub.trans subset_closure))
  obtain ⟨G, hG, hGe⟩ := exists_flat_ext (φ := f) hρ (hd.mono hsub) (hi.mono hsub) (fun z hz => (hm (hsub hz)).1) fun t ht => by
    rw [inter_comm]
    have h1 := (Complex.continuous_im.tendsto _).comp (hlim t ht)
    rwa [(hin t (hreal t ht)).2] at h1
  have hGr : ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) ρ → G t = f t := fun t ht => by
    have h1 : Tendsto G (𝓝[H ∩ ball (y : ℂ) ρ] (t : ℂ)) (𝓝 (G t)) :=
      (hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : (𝓝[H ∩ ball (y : ℂ) ρ] (t : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨ht, real_closure_H t⟩
    exact tendsto_nhds_unique h1 ((hlim t ht).congr' (eventually_mem_nhdsWithin.mono fun z hz => (hGe hz).symm))
  have hyb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  refine ⟨?_, ?_⟩
  · obtain ⟨r', hr', k, hk, hkm, hkv, -⟩ := hG.inverse hρ
    rw [hGr y hyb] at hk hkm hkv
    refine ⟨r', hr', fun z hz => ⟨k z, ?_, ?_⟩⟩
    · exact hsub ⟨hk.up z hz.2 hz.1, hkm hz.2⟩
    · rw [← hGe ⟨hk.up z hz.2 hz.1, hkm hz.2⟩]; exact hkv z hz.2
  · -- the derivative has positive real part near the point
    have hdc : ContinuousOn (deriv G) (ball (y : ℂ) ρ) := (hG.diff.deriv isOpen_ball).continuousOn
    have h1 : ContinuousAt (deriv G) y := hdc.continuousAt (isOpen_ball.mem_nhds hyb)
    have h2 := (Complex.continuous_re.continuousAt.comp h1).eventually (lt_mem_nhds (hG.pos y hyb).2)
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (y : ℂ) hρ) h2)
    have hrb : ball (y : ℂ) r ⊆ ball (y : ℂ) ρ := fun z hz => (hrs hz).1
    have hpos : ∀ z ∈ ball (y : ℂ) r, 0 < (cis (-0) * deriv G z).re := fun z hz => by
      rw [show cis (-0) = 1 by simp [cis], one_mul]; exact (hrs hz).2
    set O := H ∩ ball (y : ℂ) r with hO
    have hOs : O ⊆ H ∩ ball (y : ℂ) ρ := fun z hz => ⟨hz.1, hrb hz.2⟩
    have hOo : IsOpen O := isOpen_H.inter isOpen_ball
    have hOc : Convex ℝ O := convex_H.inter (convex_ball _ _)
    have hOcl : ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) r → (t : ℂ) ∈ closure O := fun t ht => by
      rw [hO, inter_comm]
      exact isOpen_ball.inter_closure ⟨ht, real_closure_H t⟩
    have hOn : O.Nonempty := closure_nonempty_iff.1 ⟨_, hOcl y (mem_ball_self hr)⟩
    have hLO : PairLift O G L := by
      refine ⟨hL.1.mono fun z hz => ⟨subset_closure (hsub (hOs hz.1)), subset_closure (hsub (hOs hz.2.1)), hz.2.2⟩, ?_⟩
      intro z hz w hw hzw
      rw [hGe (hOs hz), hGe (hOs hw)]
      exact hL.2 z (subset_closure (hsub (hOs hz))) w (subset_closure (hsub (hOs hw))) hzw
    obtain ⟨c, hc1, hc2⟩ := N27_4Fin.local_diag hOo hOc hOn (hG.diff.mono fun z hz => hrb hz.2) (β := 0)
      (fun z hz => hpos z hz.2) hLO (α := fun z => 0 + (cis (-0) * deriv G z).arg) fun z _ => rfl
    -- the constant
    have hc0 : c = 0 := by
      set t : ℝ := y + r / 2 with ht
      have hyt : (y : ℂ) ≠ t := fun h => by have := Complex.ofReal_injective h; linarith
      have htb : (t : ℂ) ∈ ball (y : ℂ) r := by
        rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg] <;> linarith
      have hyr : (y : ℂ) ∈ ball (y : ℂ) r := mem_ball_self hr
      have hne : (𝓝[O ×ˢ O] ((y : ℂ), (t : ℂ))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_prod_eq]; exact ⟨hOcl y hyr, hOcl t htb⟩)
      have hev : ∀ᶠ z : ℂ × ℂ in 𝓝[O ×ˢ O] ((y : ℂ), (t : ℂ)), z.1 ≠ z.2 :=
        nhdsWithin_le_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hyt)
      have a1 : Tendsto (Function.uncurry L) (𝓝[O ×ˢ O] ((y : ℂ), (t : ℂ))) (𝓝 (L y t)) := by
        have b1 := hL.1 ((y : ℂ), (t : ℂ)) ⟨real_mem hy1, real_mem (hin t (hreal t (hrb htb))).1, hyt⟩
        refine b1.mono_left (nhdsWithin_le_iff.2 ?_)
        filter_upwards [self_mem_nhdsWithin, hev] with z hz hz'
        exact ⟨subset_closure (hsub (hOs hz.1)), subset_closure (hsub (hOs hz.2)), hz'⟩
      have hqp := N27_4Fin.re_quot isOpen_ball (convex_ball _ _) (hG.diff.mono hrb) hpos hyr htb hyt
      have hqr : (cis (-0) * N27_4Fin.quot G y t).arg = 0 := by
        rw [Complex.arg_eq_zero_iff]
        refine ⟨hqp.le, ?_⟩
        have b1 : G y = ((G y).re : ℂ) := Complex.ext rfl (hG.real y hyb (Complex.ofReal_im y))
        have b2 : G t = ((G t).re : ℂ) := Complex.ext rfl (hG.real t (hrb htb) (Complex.ofReal_im t))
        rw [show cis (-0) = 1 by simp [cis], one_mul]
        show ((G t - G y) / ((t : ℂ) - y)).im = 0
        rw [b1, b2, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]
      have a2 : Tendsto (fun z : ℂ × ℂ => 0 + (cis (-0) * N27_4Fin.quot G z.1 z.2).arg + c) (𝓝[O ×ˢ O] ((y : ℂ), (t : ℂ)))
          (𝓝 (0 + (cis (-0) * N27_4Fin.quot G y t).arg + c)) := by
        have b1 := (N27_4Fin.quot_cont (hG.diff.mono hrb).continuousOn) ((y : ℂ), (t : ℂ)) ⟨hyr, htb, hyt⟩
        have b2 : Tendsto (fun z : ℂ × ℂ => N27_4Fin.quot G z.1 z.2) (𝓝[O ×ˢ O] ((y : ℂ), (t : ℂ)))
            (𝓝 (N27_4Fin.quot G y t)) := by
          refine Tendsto.mono_left (f := fun z : ℂ × ℂ => N27_4Fin.quot G z.1 z.2) b1 (nhdsWithin_le_iff.2 ?_)
          filter_upwards [self_mem_nhdsWithin, hev] with z hz hz'
          exact ⟨hz.1.2, hz.2.2, hz'⟩
        have b3 := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hqp))).tendsto.comp
          (b2.const_mul (cis (-0)))
        exact (b3.const_add 0).add_const c
      have a3 := tendsto_nhds_unique a1 (a2.congr' (by
        filter_upwards [self_mem_nhdsWithin, hev] with z hz hz'
        exact (hc1 z.1 hz.1 z.2 hz.2 hz').symm))
      rw [hL0 y t (hreal y hyb) (hreal t (hrb htb)) (fun h => hyt (by rw [h])), hqr] at a3
      linarith
    have a4 : Tendsto (fun z => (deriv G z).arg) (𝓝[H] (y : ℂ)) (𝓝 0) := by
      have b1 := hG.pos y hyb
      have b2 := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl b1.2))).tendsto.comp h1.tendsto
      rw [show (deriv G y).arg = 0 from Complex.arg_eq_zero_iff.2 ⟨b1.2.le, b1.1⟩] at b2
      exact b2.mono_left nhdsWithin_le_nhds
    refine a4.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) hr)] with z hz hz'
    have hzO : z ∈ O := ⟨hz, hz'⟩
    have b1 := tendsto_nhds_unique (hc2 z hzO) (hα z (hsub (hOs hzO)))
    rw [hc0, add_zero, zero_add, show cis (-0) = 1 by simp [cis], one_mul] at b1
    exact b1

/-- **Part 4.** -/
theorem wallSide : WallSide := by
  intro p U m W γ μ V g hp hq hU hW hN hnp hP F j x hl e d hd S α hS y hy hyr
  have hlim := sector_lim hS hyr
  have hm' := F.maps hW hS
  have hS' := hS
  obtain ⟨hr, hα, hT, hSi, hSc, hS0, hSd, hSm, -, hw, -⟩ := hS'
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 1 := subset_rfl
  have hy0 : 0 < |y| := abs_pos.2 fun h => by rw [h] at hy; simp [Side.ray] at hy
  set ε := min (|y| / 2) (S.r - |y|) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hray : ∀ t : ℝ, |t - y| < ε → t ∈ e.opp.ray ∧ |t| < S.r := fun t ht => by
    have h1 := ht.trans_le (min_le_left _ _)
    have h2 := ht.trans_le (min_le_right _ _)
    constructor
    · have h3 : 0 < e.opp.sign * y := hy
      show 0 < e.opp.sign * t
      cases e <;> simp only [Side.opp, Side.sign, one_mul, neg_mul, neg_pos] at h3 ⊢
      · rw [abs_of_pos h3] at h1; linarith [(abs_lt.1 h1).1]
      · rw [abs_of_neg h3] at h1; linarith [(abs_lt.1 h1).2]
    · have := abs_sub_abs_le_abs_sub t y; linarith
  have hin : ∀ t : ℝ, |t - y| < ε → |t| < S.r ∧ (S.f t).im = 0 := fun t ht =>
    ⟨(hray t ht).2, (hw t (hray t ht).1 (hray t ht).2).1⟩
  -- the turning vanishes along the wall
  have hseg : ∀ s t : ℝ, s ∈ e.opp.ray → t ∈ e.opp.ray → |s| < |t| → |t| < S.r → S.turn s t = 0 := by
    intro s t hs ht hst htr
    refine real_turn hT hSc (t := s) (t₂ := t) (fun u hu => real_mem ?_) (real_mem htr) (fun u hu h => ?_) (fun u hu => ?_)
      (hw t ht htr).1 (hw t ht htr).2.2
    · rw [abs_mul, abs_of_nonneg hu.1]; nlinarith [abs_nonneg s, hu.2]
    · have : |u * s| = |t| := by rw [h]
      rw [abs_mul, abs_of_nonneg hu.1] at this; nlinarith [abs_nonneg s, hu.2]
    · rcases hu.1.eq_or_lt with h | h
      · rw [← h, zero_mul, Complex.ofReal_zero, hS0]; exact Complex.ofReal_im x
      · refine (hw (u * s) ?_ ?_).1
        · have h3 : 0 < e.opp.sign * s := hs
          show 0 < e.opp.sign * (u * s)
          have := mul_pos h h3; linarith
        · rw [abs_mul, abs_of_nonneg hu.1]; nlinarith [abs_nonneg s, hu.2]
  have hL0 : ∀ s t : ℝ, |s - y| < ε → |t - y| < ε → s ≠ t → S.turn s t = 0 := by
    intro s t hs ht hst
    obtain ⟨a1, a2⟩ := hray s hs
    obtain ⟨b1, b2⟩ := hray t ht
    have hne : |s| ≠ |t| := fun h => by
      rcases abs_eq_abs.1 h with h | h
      · exact hst h
      · have h1 : 0 < e.opp.sign * s := a1
        have h2 : 0 < e.opp.sign * t := b1
        rw [h] at h1; linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact hseg s t a1 b1 h b2
    · rw [(hT.2 s (real_mem a2) t (real_mem b2) fun h => hst (Complex.ofReal_injective h)).2]
      exact hseg t s b1 a1 h a2
  obtain ⟨⟨ρ, hρ, hcov⟩, hα0⟩ := chart_flat hSd (hSi.mono subset_closure) hSc hSm hT hα.2 hε0 hin hL0
  obtain ⟨hy1, hy2, -⟩ := hw y hy hyr
  set a := (S.f y).re with ha
  have hya : S.f y = (a : ℂ) := Complex.ext rfl hy1
  have haW : a ∈ Ioo (-W.r) W.r := by
    rw [hya, Complex.norm_real] at hy2; exact abs_lt.1 hy2
  rw [hya] at hlim
  have h1 := F.wall a ρ hρ (fun z hz => by
    obtain ⟨w, hw1, rfl⟩ := hcov z hz
    exact hSm hw1) fun z hz => by
    obtain ⟨w, hw1, rfl⟩ := hcov z hz
    exact hm' hw1
  have h2 := h1.comp (hlim.mono_right (nhdsWithin_mono _ inter_subset_left))
  obtain ⟨u, hu, he, hod⟩ := hW.2.2.2.2.2.2
  have hab : (a : ℂ) ∈ ball (0 : ℂ) W.r := by rw [mem_ball_zero_iff, ← hya]; exact hy2
  have hu0 : u a = 0 := by
    have := hod a hab
    rw [show star (a : ℂ) = a from Complex.conj_ofReal a] at this; linarith
  have h3 : Tendsto (fun z => u (S.f z)) (𝓝[H] (y : ℂ)) (𝓝 0) := by
    rw [← hu0]
    exact ((hu a hab).1.continuousAt.tendsto).comp (hlim.mono_right nhdsWithin_le_nhds)
  have h4 := ((h2.add h3).add_const W.value).sub (hα0.const_mul p.σ)
  rw [zero_add, zero_add, mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
    (show (y : ℂ) ∈ ball (0 : ℂ) S.r by rw [mem_ball_zero_iff, Complex.norm_real]; exact hyr))] with z hz hz'
  have h5 : u (S.f z) = _ := he (hSm ⟨hz, hz'⟩)
  simp only [h5, Function.comp_apply, secMean]; ring

end IGBlueprint.Lib.N27_6Fin
