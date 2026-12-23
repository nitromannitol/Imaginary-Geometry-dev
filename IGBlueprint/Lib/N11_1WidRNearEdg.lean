import IGBlueprint.Lib.N11_1RepNearEdg
import IGBlueprint.Lib.N11_1WidVan
import IGBlueprint.Lib.N11_1WidPair

/-! # Node 11.1 for wider gates, `Near`: from the interior of a gate to the whole gate -/

set_option autoImplicit false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.eq
  Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low
  Lft.mk Lft.rail Lft.rec Lft.recOn Lft.top Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos
  Rail.flip Rail.inj Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec
  Rail.recOn Rail.rf_neg Rail.rinj Rail.up ball_cell' ball_sub ball_wide bot_tall box_tall box_wide
  conj_low ct ct_inn deriv_turn duo_E exists_levels inn inn_box inn_convex log_E lowBox low_tall
  neg_E q_box q_low rail_ne real_box reg_bot reg_top rf_diff seg_low sp sp_acc sp_lim sp_lim' sp_mem
  tall top_path top_tall turn turn_box turn_diff turn_im turn_re turn_tall turn_turn up_mem
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinDec hiding Van Van.casesOn Van.flip Van.grad Van.harm Van.le Van.mk
  Van.neg Van.nonneg Van.one_side Van.rail Van.rec Van.recOn Van.small hb_mb mb turn_mb
open IGBlueprint.Lib.Wid.N11_1FinDec

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

variable {d : ℂ → ℝ} {C c c₁ χ ε : ℝ}

/-- Close to the lower rail. -/
theorem low_near (hd : HarmonicOnNhd d (box J 0 Hh)) (hC : ∀ z ∈ box J 0 Hh, |z.re| ≤ 18 / 5 → |d z| ≤ C)
    (h0 : ∀ p : ℂ, |p.re| < 7 / 2 → p.im = 0 → Tendsto d (𝓝[box J 0 Hh] p) (𝓝 c)) {z : ℂ}
    (hx : |z.re| < 17 / 5) (hy0 : 0 < z.im) (hy : z.im < 1 / 20) : |d z - c| ≤ 160 * C * z.im := by
  have hc : |c| ≤ C := by
    have := rail_ne isOpen_J box_J_ne
    refine le_of_tendsto (h0 ((0 : ℝ) : ℂ) (by simp) (by simp)).abs ?_
    have h1 : ∀ᶠ z : ℂ in 𝓝 (((0 : ℝ) : ℂ)), |z.re| < 18 / 5 := by
      have : ContinuousAt (fun z : ℂ => |z.re|) (((0 : ℝ) : ℂ)) := Complex.continuous_re.abs.continuousAt
      exact this.eventually (gt_mem_nhds (by simp))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with z hz h2 using hC z hz h2.le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hc
  rw [abs_lt] at hx
  have hsub : ∀ w ∈ hb z.re (1 / 20), w ∈ box J 0 Hh ∧ |w.re| ≤ 18 / 5 := fun w hw => by
    have h1 : ‖w - z.re‖ < 1 / 20 := by simpa [dist_eq_norm] using hw.1
    have h2 := (Complex.abs_re_le_norm _).trans_lt h1
    have h3 := (Complex.abs_im_le_norm _).trans_lt h1
    have h4 : 0 < w.im := hw.2
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_lt] at h3
    exact ⟨⟨⟨by linarith [h2.1, hx.1], by linarith [h2.2, hx.2]⟩, h4, by linarith [h3.2, one_le_Hh]⟩,
      abs_le.2 ⟨by linarith [h2.1, hx.1], by linarith [h2.2, hx.2]⟩⟩
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → s * (d z - c) ≤ 160 * C * z.im := fun s hs => by
    have h1 := decay (x := z.re) (r := 1 / 20) (B := 2 * C) (u := fun w => s * (d w - c)) (by norm_num) (by positivity)
      (fun w hw => ((hd w (hsub w hw).1).sub (harmonicAt_const c)).const_smul (c := s)) (fun w hw => ?_)
      (fun t ht => ?_) hy0 hy
    · have e1 : (z.re : ℂ) + z.im * Complex.I = z := Complex.re_add_im z
      rw [e1] at h1
      refine h1.trans (le_of_eq ?_)
      ring
    · have h2 := abs_le.1 (hC w (hsub w hw).1 (hsub w hw).2)
      have h3 := abs_le.1 hc
      rcases hs with rfl | rfl <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · have h2 := h0 (t : ℂ) (by
        rw [abs_le] at ht
        rw [Complex.ofReal_re, abs_lt]
        constructor <;> linarith [ht.1, ht.2]) (by simp)
      have h3 := ((h2.mono_left (nhdsWithin_mono _ fun w hw => (hsub w hw).1)).sub_const c).const_mul s
      simpa using h3
  exact abs_le.2 ⟨by linarith [key (-1) (Or.inr rfl)], by linarith [key 1 (Or.inl rfl)]⟩

theorem turn_box {z : ℂ} (hz : z ∈ box J 0 Hh) : turn z ∈ box J 0 Hh := by
  refine ⟨?_, ?_⟩
  · rw [turn_re]; exact neg_J.2 hz.1
  · rw [turn_im]; exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩

theorem turn_tend {p : ℂ} : Tendsto turn (𝓝[box J 0 Hh] p) (𝓝[box J 0 Hh] (turn p)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using turn_box hz⟩
  exact ((continuous_const.sub continuous_id).tendsto p).mono_left nhdsWithin_le_nhds

/-- Close to the upper rail. -/
theorem top_near (hd : HarmonicOnNhd d (box J 0 Hh)) (hC : ∀ z ∈ box J 0 Hh, |z.re| ≤ 18 / 5 → |d z| ≤ C)
    (h0 : ∀ p : ℂ, |p.re| < 7 / 2 → p.im = Hh → Tendsto d (𝓝[box J 0 Hh] p) (𝓝 c)) {z : ℂ}
    (hx : |z.re| < 17 / 5) (hy0 : z.im < Hh) (hy : Hh - z.im < 1 / 20) : |d z - c| ≤ 160 * C * (Hh - z.im) := by
  have h1 := low_near (d := fun z => d (turn z)) (C := C) (c := c) (z := turn z)
    (fun w hw => IGBlueprint.Lib.N4_1.harmonicAt_comp (f := turn) (hd _ (turn_box hw))
      (analyticAt_const.sub analyticAt_id))
    (fun w hw hw' => hC _ (turn_box hw) (by rwa [turn_re, abs_neg]))
    (fun p hp hp' => (h0 (turn p) (by rwa [turn_re, abs_neg]) (by rw [turn_im, hp']; norm_num)).comp turn_tend)
    (by rwa [turn_re, abs_neg]) (by rw [turn_im]; linarith) (by rw [turn_im]; exact hy)
  rwa [turn_turn, turn_im] at h1

/-- Zero limits at the rails and a bound. -/
theorem van_of (hd : HarmonicOnNhd d (box J 0 Hh)) (hC : ∀ z ∈ mb, |d z| ≤ C)
    (h0 : ∀ p : ℂ, |p.re| < 7 / 2 → (p.im = 0 ∨ p.im = Hh) → Tendsto d (𝓝[box J 0 Hh] p) (𝓝 0)) : Van C d where
  harm z hz := hd z (box_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) 0 Hh hz)
  le := hC
  rail p hp hp' := (h0 p (hp.trans (by norm_num)) hp').mono_left
    (nhdsWithin_mono _ (box_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) 0 Hh))

theorem mb_box {z : ℂ} (hz : z ∈ mb) : z ∈ box J 0 Hh ∧ |z.re| < 17 / 5 :=
  ⟨box_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) 0 Hh hz, abs_lt.2 hz.1⟩

/-- **From the interior to the whole gate.** The value at the upper rail and the shift in the interior are
multiples of `2πχ`; if the function is small in the interior up to the shift, both vanish. -/
theorem exists_edge (χ : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) : ∃ η, 0 < η ∧ η ≤ 1 / 40 ∧ ∃ ε' > 0,
    ∀ (d : ℂ → ℝ) (s s₁ : ℤ), HarmonicOnNhd d (box J 0 Hh) → (∀ z ∈ box J 0 Hh, |z.re| ≤ 18 / 5 → |d z| ≤ C) →
      (∀ p : ℂ, |p.re| < 7 / 2 → p.im = 0 → Tendsto d (𝓝[box J 0 Hh] p) (𝓝 0)) →
      (∀ p : ℂ, |p.re| < 7 / 2 → p.im = Hh → Tendsto d (𝓝[box J 0 Hh] p) (𝓝 (χ * (s₁ * (2 * Real.pi))))) →
      (∀ z ∈ inn η, |d z + χ * (s * (2 * Real.pi))| ≤ ε') → Van ε d := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, hρ, hρε, hdis⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ ε ∧ ∀ s : ℤ, |χ * (s * (2 * Real.pi))| < ρ →
      χ * (s * (2 * Real.pi)) = 0 := by
    by_cases h0 : χ = 0
    · exact ⟨ε, hε, le_rfl, fun s _ => by rw [h0, zero_mul]⟩
    · have h1 := abs_pos.2 h0
      refine ⟨min ε (|χ| * (2 * Real.pi)), by positivity, min_le_left _ _, fun s hs => ?_⟩
      have h2 := hs.trans_le (min_le_right _ _)
      by_cases hs0 : s = 0
      · rw [hs0]; simp
      · exfalso
        have h3 : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs0
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
        have h4 : |χ| * (2 * Real.pi) * 1 ≤ |χ| * (2 * Real.pi) * |(s : ℝ)| := by gcongr
        nlinarith
  set η := min (1 / 40) (ρ / (8 * (160 * C + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 40 := min_le_left _ _
  have hη2 : 160 * C * η ≤ ρ / 8 := by
    have h1 : η ≤ ρ / (8 * (160 * C + 1)) := min_le_right _ _
    have h2 : 160 * C * η ≤ (160 * C + 1) * (ρ / (8 * (160 * C + 1))) := by gcongr; linarith
    refine h2.trans (le_of_eq ?_)
    field_simp
  refine ⟨η, hη0, hη1, ρ / 8, by positivity, fun d s s₁ hd hb h0 h1 hi => ?_⟩
  have hH := one_le_Hh
  have hz0 : ((⟨0, η⟩ : ℂ)) ∈ inn η := ⟨by simp; norm_num, le_rfl, by show η ≤ Hh - η; linarith⟩
  have hz1 : ((⟨0, Hh - η⟩ : ℂ)) ∈ inn η := ⟨by simp; norm_num, by show η ≤ Hh - η; linarith, le_rfl⟩
  have a0 := low_near hd hb h0 (z := ⟨0, η⟩) (by simp) hη0 (by show η < 1 / 20; linarith)
  have a1 := top_near hd hb h1 (z := ⟨0, Hh - η⟩) (by simp) (by show Hh - η < Hh; linarith)
    (by show Hh - (Hh - η) < 1 / 20; linarith)
  have b0 := hi _ hz0
  have b1 := hi _ hz1
  simp only [sub_zero] at a0
  have e3 : Hh - (Hh - η) = η := by ring
  simp only [e3] at a1
  have hs : χ * (s * (2 * Real.pi)) = 0 := by
    refine hdis s ?_
    have h2 : χ * (s * (2 * Real.pi)) = (d ⟨0, η⟩ + χ * (s * (2 * Real.pi))) - d ⟨0, η⟩ := by ring
    rw [h2]
    exact (abs_sub _ _).trans_lt (by linarith)
  rw [hs, add_zero] at b1
  have hs1 : χ * (s₁ * (2 * Real.pi)) = 0 := by
    refine hdis s₁ ?_
    have h2 : χ * (s₁ * (2 * Real.pi)) = d ⟨0, Hh - η⟩ - (d ⟨0, Hh - η⟩ - χ * (s₁ * (2 * Real.pi))) := by ring
    rw [h2]
    exact (abs_sub _ _).trans_lt (by linarith)
  rw [hs1] at h1
  refine van_of hd (fun z hz => ?_) fun p hp hp' => ?_
  · obtain ⟨hzb, hzx⟩ := mb_box hz
    rcases lt_or_ge z.im η with h2 | h2
    · have h3 := low_near hd hb h0 hzx hz.2.1 (by linarith)
      rw [sub_zero] at h3
      have h4 : 160 * C * z.im ≤ 160 * C * η := by gcongr
      linarith
    · rcases lt_or_ge (Hh - z.im) η with h3 | h3
      · have h5 := top_near hd hb h1 hzx hz.2.2 (by linarith)
        rw [sub_zero] at h5
        have h4 : 160 * C * (Hh - z.im) ≤ 160 * C * η := by gcongr
        linarith
      · have h5 := hi z ⟨hzx.le.trans (by norm_num), h2, by linarith⟩
        rw [hs, add_zero] at h5
        linarith
  · rcases hp' with h | h
    · exact h0 p hp h
    · exact h1 p hp h

end IGBlueprint.Lib.Wid.N11_1RepNear
