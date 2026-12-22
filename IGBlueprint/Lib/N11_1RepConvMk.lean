import IGBlueprint.Lib.N11_1RepConvNear

/-! # Node 11.1, `Conv`: the angles at the marks and at the tip near a free point of the line -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (fwdHull fwdMap IsForwardSol logDerivFwd)
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

variable {x r ε m : ℝ}

theorem near_pt (hr : 0 < r) (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) (hε : 0 < ε) : ∃ ρ > 0, ρ ≤ r ∧ ∀ (W : ℝ → ℝ) (s : ℝ), Free₀ W s x r →
    (∀ t : ℝ, |t - x| < ρ → ∃ u, IsForwardSol W (t : ℂ) s u) ∧ ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im →
      ∀ t : ℝ, |t - x| < ρ → |(fwdMap W s z - ((fwdMap W s t).re : ℝ)).arg - (z - t).arg| ≤ ε := by
  set θ := min (1 / 2) (ε / 2)
  have hθ : 0 < θ := lt_min (by norm_num) (half_pos hε)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hb : ∀ {t : ℝ}, |t - x| < rad (r / 2) θ → (t : ℂ) ∈ ball (x : ℂ) (rad (r / 2) θ) := fun {t} ht => by
    rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  refine ⟨rad (r / 2) θ, rad_pos (half_pos hr) hθ, (rad_lt hr).le, fun W s h => ?_⟩
  obtain ⟨f, A, hf, he, ht⟩ := flow_nearLin h.cont h.zero h.nonneg hr hθ (hθ1.trans (by norm_num)) h.dis h00
  refine ⟨fun t h1 => (ht t (hb h1)).1, fun z hz hzi t h1 => ?_⟩
  have h2 := (h.im_pos (ball_subset_ball (rad_lt hr).le hz) hzi).2
  have h3 := hf.arg hθ1 hz hzi (by rw [he ⟨hz, hzi⟩]; exact h2) (hb h1)
  rw [he ⟨hz, hzi⟩, (ht t (hb h1)).2] at h3
  exact h3.trans (by have : θ ≤ ε / 2 := min_le_right _ _; linarith)

theorem arg_mem_Icc {w : ℂ} (hw : 0 < w.im) (p : ℝ) : 0 ≤ (w - p).arg ∧ (w - p).arg ≤ Real.pi :=
  ⟨Complex.arg_nonneg_iff.2 (by simpa using hw.le), Complex.arg_le_pi _⟩

/-- The right images against the alive points. -/
theorem right_le {W : ℝ → ℝ} {s t : ℝ} (hW : Continuous W) (h0 : W 0 = 0) (hs : 0 ≤ s) (hm : 0 ≤ m) (hmt : m < t)
    (ht : ∃ u, IsForwardSol W (t : ℂ) s u) : rightImg W m s - W s ≤ (fwdMap W s t).re := by
  obtain ⟨h1, h2⟩ := N4_1Gap.right_flow hW h0 hs (hm.trans_lt hmt) ht
  have := rightImg_le_gImg hW hs hmt h1
  linarith

theorem le_right {W : ℝ → ℝ} {s t : ℝ} (hW : Continuous W) (h0 : W 0 = 0) (hs : 0 ≤ s) (htm : t ≤ m)
    (ht : ∃ u, IsForwardSol W (t : ℂ) s u) : (fwdMap W s t).re ≤ rightImg W m s - W s := by
  rcases (N4_1Gap.ne_zero_of_alive h0 hs ht).lt_or_gt with h | h
  · have h1 := (N4_1Gap.real_flow hW h0 ht ⟨hs, le_rfl⟩).2.2 h
    have h2 := le_rightImg hW m hs
    linarith
  · obtain ⟨h1, h2⟩ := N4_1Gap.right_flow hW h0 hs h ht
    have h3 := rightImg_mono_index hW hs htm
    rw [rightImg_eq_gImg hW hs h1, h2] at h3
    linarith

theorem near_right (hr : 0 < r) (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) (hm : 0 ≤ m) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), ∀ (W : ℝ → ℝ) (s : ℝ), Free₀ W s x r →
      |(fwdMap W s z - ((rightImg W m s - W s : ℝ) : ℂ)).arg - (z - (m : ℝ)).arg| ≤ ε := by
  obtain ⟨ρ, hρ, hρr, H⟩ := near_pt hr h00 (half_pos hε)
  have hball : ball (x : ℂ) ρ ∩ QuantumZipper.H ∈ 𝓝[QuantumZipper.H] (x : ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin
  have hxx : |x - x| < ρ := by simpa using hρ
  rcases lt_trichotomy m x with hmx | hmx | hmx
  · obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hmx (sub_lt_self x hρ))
    have ht3 : |t - x| < ρ := by rw [abs_lt]; constructor <;> linarith [le_max_right m (x - ρ)]
    have hmt : m < t := (le_max_left _ _).trans_lt ht1
    filter_upwards [hball, (tendsto_arg_left ht2).eventually (gt_mem_nhds (half_pos hε))] with z hz hz2 W s h
    obtain ⟨h1, h2⟩ := H W s h
    have hF := (h.im_pos (ball_subset_ball hρr hz.1) hz.2).2
    have h3 := abs_le.1 (h2 z hz.1 hz.2 t ht3)
    have h4 := arg_sub_mono hF (right_le h.cont h.zero h.nonneg hm hmt (h1 t ht3))
    have h5 := arg_sub_mono (show 0 < z.im from hz.2) hmt.le
    have h6 := arg_mem_Icc hF (rightImg W m s - W s)
    have h7 := arg_mem_Icc (show 0 < z.im from hz.2) m
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · subst hmx
    filter_upwards [hball] with z hz W s h
    obtain ⟨h1, h2⟩ := H W s h
    have hal := h1 m hxx
    have hm0 : 0 < m := lt_of_le_of_ne hm (N4_1Gap.ne_zero_of_alive h.zero h.nonneg hal).symm
    obtain ⟨h3, h4⟩ := N4_1Gap.right_flow h.cont h.zero h.nonneg hm0 hal
    rw [rightImg_eq_gImg h.cont h.nonneg h3, h4, add_sub_cancel_right]
    exact (h2 z hz.1 hz.2 m hxx).trans (by linarith)
  · obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min hmx (lt_add_of_pos_right x hρ))
    have ht3 : |t - x| < ρ := by rw [abs_lt]; constructor <;> linarith [min_le_right m (x + ρ)]
    have htm : t < m := ht2.trans_le (min_le_left _ _)
    filter_upwards [hball, (tendsto_arg_right ht1).eventually (lt_mem_nhds (sub_lt_self Real.pi (half_pos hε)))] with z hz hz2 W s h
    obtain ⟨h1, h2⟩ := H W s h
    have hF := (h.im_pos (ball_subset_ball hρr hz.1) hz.2).2
    have h3 := abs_le.1 (h2 z hz.1 hz.2 t ht3)
    have h4 := arg_sub_mono hF (le_right h.cont h.zero h.nonneg htm.le (h1 t ht3))
    have h5 := arg_sub_mono (show 0 < z.im from hz.2) htm.le
    have h6 := arg_mem_Icc hF (rightImg W m s - W s)
    have h7 := arg_mem_Icc (show 0 < z.im from hz.2) m
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The mirror -/

theorem mirror_ball {z : ℂ} : -conj z ∈ ball ((-x : ℝ) : ℂ) r ↔ z ∈ ball (x : ℂ) r := by
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, show -conj z - ((-x : ℝ) : ℂ) = -conj (z - x) by
    rw [map_sub, Complex.conj_ofReal]; push_cast; ring, norm_neg, Complex.norm_conj]

theorem Free₀.mirror {W : ℝ → ℝ} {s : ℝ} (h : Free₀ W s x r) : Free₀ (fun s => -W s) s (-x) r := by
  refine ⟨h.cont.neg, by simp [h.zero], h.nonneg, Set.disjoint_left.2 fun z hz hz2 => ?_⟩
  have e : z = -conj (-conj z) := by simp
  rw [e] at hz hz2
  exact Set.disjoint_left.1 h.dis (mirror_ball.1 hz) ((QuantumZipper.LoewnerAlgebra.mem_fwdHull_reflect_iff W h.nonneg _).1 hz2)

theorem mirror_nhds : Tendsto (fun z : ℂ => -conj z) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] ((-x : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun z : ℂ => -conj z) (𝓝 (x : ℂ)) (𝓝 (-conj (x : ℂ))) := (Complex.continuous_conj.neg).tendsto _
    rw [Complex.conj_ofReal, ← Complex.ofReal_neg] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    show 0 < (-conj z).im
    simpa using (show 0 < z.im from hz)

theorem mirror_zero (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) : (0 : ℂ) ∉ ball ((-x : ℝ) : ℂ) r := fun h => h00 (by
  have h1 : -conj (0 : ℂ) ∈ ball ((-x : ℝ) : ℂ) r := by simpa using h
  exact mirror_ball.1 h1)

theorem near_left (hr : 0 < r) (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) (hm : m ≤ 0) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), ∀ (W : ℝ → ℝ) (s : ℝ), Free₀ W s x r →
      |(fwdMap W s z - ((-rightImg (fun s => -W s) (-m) s - W s : ℝ) : ℂ)).arg - (z - (m : ℝ)).arg| ≤ ε := by
  filter_upwards [mirror_nhds.eventually (near_right hr (mirror_zero h00) (neg_nonneg.2 hm) hε), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with z hz hzi hzb W s h
  have h1 := hz _ s h.mirror
  have h2 := (h.im_pos hzb hzi).1
  rw [mirror_arg h.cont h.nonneg h2] at h1
  have h3 : (-conj z - ((-m : ℝ) : ℂ)).arg = Real.pi - (z - (m : ℝ)).arg := by
    have h4 : 0 < (z - (m : ℝ)).im := by simpa using (show 0 < z.im from hzi)
    rw [← arg_neg_conj h4, map_sub, Complex.conj_ofReal]
    congr 1; push_cast; ring
  rw [h3, show -(rightImg (fun s => -W s) (-m) s - -W s) = -rightImg (fun s => -W s) (-m) s - W s by ring] at h1
  rw [abs_sub_comm]
  convert h1 using 2
  ring

theorem near_tip_pos (hr : 0 < r) (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) (hx : 0 < x) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), ∀ (W : ℝ → ℝ) (s : ℝ), Free₀ W s x r → |(fwdMap W s z).arg - z.arg| ≤ ε := by
  filter_upwards [near_right hr h00 le_rfl hε, (tendsto_arg_left hx).eventually (gt_mem_nhds hε), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with z hz hz2 hzi hzb W s h
  have h1 := abs_le.1 (hz W s h)
  have hF := (h.im_pos hzb hzi).2
  have h2 := arg_sub_mono hF (show (0 : ℝ) ≤ rightImg W 0 s - W s by linarith [le_rightImg h.cont 0 h.nonneg])
  have h3 := arg_mem_Icc hF 0
  have h4 := arg_mem_Icc (show 0 < z.im from hzi) 0
  simp only [Complex.ofReal_zero, sub_zero] at h1 h2 h3 h4 hz2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem near_tip (hr : 0 < r) (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), ∀ (W : ℝ → ℝ) (s : ℝ), Free₀ W s x r → |(fwdMap W s z).arg - z.arg| ≤ ε := by
  have hx0 : x ≠ 0 := by rintro rfl; exact h00 (by simpa using hr)
  rcases hx0.lt_or_gt with hx | hx
  · filter_upwards [mirror_nhds.eventually (near_tip_pos hr (mirror_zero h00) (neg_pos.2 hx) hε), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with z hz hzi hzb W s h
    have h1 := hz _ s h.mirror
    have h2 := mirror_arg h.cont h.nonneg (h.im_pos hzb hzi).1 0
    simp only [neg_zero, Complex.ofReal_zero, sub_zero] at h2
    rw [h2, arg_neg_conj (show 0 < z.im from hzi)] at h1
    rw [abs_sub_comm]
    convert h1 using 2
    ring
  · exact near_tip_pos hr h00 hx hε

end IGBlueprint.Lib.N11_1Rep
