import IGBlueprint.Lib.N27_1FinRing

/-!
# Node 27.1: the corridor from the tip of a prefix to the wall

`K` is a hull in the closed disk of radius one half and `o` an opening of its uniformizing disk.
`exists_corr` gives a conformal map `G` from `H` into the opening coordinate, flat at `0` over the
tip and at `s = 1` or `-1` over the wall point seen at `-i` (the origin of the half-plane, when the
seed is `i`). Everything stays in the half-disk `physB`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-- The physical position of a point of the opening coordinate. -/
def phys (K : Set ℂ) (o : Opening) (p : ℂ) : ℂ := F K (o.f p)

theorem inv_diff (o : Opening) (hz : 0 < o.z.im) : DifferentiableOn ℂ o.inv D := by
  intro v hv
  have h1 : v ≠ o.poleImage := fun e => by
    have h2 := mem_ball_zero_iff.1 (show v ∈ ball (0 : ℂ) 1 from hv)
    rw [e, N24_1Fin.norm_pole hz] at h2; exact lt_irrefl _ h2
  have h3 : v - o.poleImage ≠ 0 := sub_ne_zero.2 h1
  unfold Opening.inv
  have a1 : DifferentiableAt ℂ (fun v : ℂ => v * star o.z - o.poleImage * o.z) v := by fun_prop
  have a2 : DifferentiableAt ℂ (fun v : ℂ => v - o.poleImage) v := by fun_prop
  exact (a1.div a2 h3).differentiableWithinAt

theorem inv_injOn (o : Opening) (hz : 0 < o.z.im) : InjOn o.inv D := fun v hv w hw h => by
  rw [← (N24_1Fin.f_inv_D hz hv).1, ← (N24_1Fin.f_inv_D hz hw).1, h]

theorem inv_zero (o : Opening) (hz : 0 < o.z.im) : o.inv 0 = o.z := by
  have h := N24_1Fin.inv_f hz hz.le
  rwa [N24_1Fin.f_center] at h

/-- The conformal corridor. -/
theorem exists_corr {K : Set ℂ} (h : Hull K) (hK : K ⊆ closedBall 0 (1 / 2)) (o : Opening)
    (hz : 0 < o.z.im) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (G k₀ Q : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ DifferentiableOn ℂ G H ∧ InjOn G H ∧
      (∀ u ∈ H, G u ∈ H ∧ o.f (G u) ≠ 0 ∧ phys K o (G u) ∈ physB) ∧
      (FlatAt k₀ 0 δ ∧ k₀ 0 = 0 ∧ EqOn G k₀ (H ∩ ball 0 δ)) ∧
      (FlatAt Q s δ ∧ Q s = 0 ∧ EqOn (fun u => phys K o (G u) + Complex.I) Q (H ∩ ball (s : ℂ) δ)) := by
  obtain ⟨hL1, hLc, hLconn, hLr⟩ := disc_ring h hK
  set Ld := {w : ℂ | ‖w‖ ≤ 1 ∧ (w = 0 ∨ F K w ∉ physB)} with hLd
  set L := o.inv '' Ld with hL
  have hcont : ContinuousOn o.inv D := (inv_diff o hz).continuousOn
  have hLH : L ⊆ H := by
    rintro _ ⟨v, hv, rfl⟩; exact (N24_1Fin.f_inv_D hz (hL1 hv)).2
  have hLc' : IsCompact L := hLc.image_of_continuousOn (hcont.mono hL1)
  have hLconn' : IsConnected L := hLconn.image _ (hcont.mono hL1)
  have hHL : H \ L = o.inv '' (ball 0 1 \ Ld) := by
    ext p
    constructor
    · rintro ⟨hp, hpL⟩
      have hp' : 0 < p.im := hp
      exact ⟨o.f p, ⟨N24_1Fin.f_mem_D hz hp', fun h1 => hpL ⟨_, h1, N24_1Fin.inv_f hz hp'.le⟩⟩,
        N24_1Fin.inv_f hz hp'.le⟩
    · rintro ⟨v, ⟨hv, hvL⟩, rfl⟩
      refine ⟨(N24_1Fin.f_inv_D hz hv).2, ?_⟩
      rintro ⟨w, hw, he⟩
      exact hvL (inv_injOn o hz (hL1 hw) hv he ▸ hw)
  have hpre : IsPreconnected (H \ L) := by
    rw [hHL]; exact hLr.image _ (hcont.mono sdiff_subset)
  have hout : ∀ p ∈ H, p ∉ L → o.f p ≠ 0 ∧ phys K o p ∈ physB := fun p hp hpL => by
    have hp' : 0 < p.im := hp
    have h1 : o.f p ∉ Ld := fun h1 => hpL ⟨_, h1, N24_1Fin.inv_f hz hp'.le⟩
    have h2 := mem_ball_zero_iff.1 (N24_1Fin.f_mem_D hz hp')
    constructor
    · exact fun h0 => h1 ⟨h2.le, Or.inl h0⟩
    · by_contra h0; exact h1 ⟨h2.le, Or.inr h0⟩
  -- the wall point
  have hIe : (-Complex.I : ℂ) ∈ ext K := ext_of_far h hK (by rw [norm_neg, Complex.norm_I]; norm_num)
  set σ : ℂ → ℂ := fun v => o.inv (J K (v - Complex.I)) with hσ
  have hJD : ∀ z ∈ ext K, J K z ∈ D := fun z hz' => (h.J_mem hz').1
  have hσphys : ∀ v, v - Complex.I ∈ ext K → σ v ∈ H ∧ o.f (σ v) = J K (v - Complex.I) ∧
      phys K o (σ v) = v - Complex.I := fun v hv => by
    have h1 := N24_1Fin.f_inv_D hz (hJD _ hv)
    refine ⟨h1.2, h1.1, ?_⟩
    show F K (o.f (o.inv (J K (v - Complex.I)))) = _
    rw [h1.1, h.F_J hv]
  -- the cut
  have hq := hσphys 0 (by rw [zero_sub]; exact hIe)
  set q := (σ 0).re with hqd
  obtain ⟨z₁, hz₁, hz₁0, hz₁q⟩ : ∃ z₁ ∈ L, z₁.re ≠ 0 ∧ z₁.re ≠ q := by
    have h1 : ∀ᶠ w : ℂ in 𝓝 0, w ∈ Ld := by
      have h2 : ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 0 →
          ‖F K w - (Real.exp (capOf K) : ℂ) / w‖ ≤ 5 * Real.exp (capOf K) := fun w => h.F_est
      set c := Real.exp (capOf K) with hc
      have hc0 : 0 < c := Real.exp_pos _
      have h3 : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < min 1 (c / (5 * c + 3)) := by
        have := (continuous_norm (E := ℂ)).tendsto 0
        rw [norm_zero] at this
        exact this.eventually (gt_mem_nhds (lt_min one_pos (by positivity)))
      filter_upwards [h3] with w hw
      have hw1 : ‖w‖ ≤ 1 := (hw.trans_le (min_le_left _ _)).le
      refine ⟨hw1, ?_⟩
      by_cases h0 : w = 0
      · exact Or.inl h0
      · refine Or.inr fun hB => ?_
        have h4 := h2 w hw1 h0
        have h5 := norm_of_mem_physB hB
        have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
        have h6 : ‖(c : ℂ) / w‖ = c / ‖w‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le]
        have h7 : ‖(c : ℂ) / w‖ ≤ ‖F K w - (c : ℂ) / w‖ + ‖F K w‖ := by
          have := norm_sub_le (F K w) (F K w - (c : ℂ) / w)
          rw [sub_sub_cancel] at this; linarith
        have h8 : 5 * c + 3 < c / ‖w‖ := by
          rw [lt_div_iff₀ hw0]
          have h9 := hw.trans_le (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at h9
          linarith
        rw [h6] at h7
        linarith
    have h2 : ∀ᶠ p : ℂ in 𝓝 o.z, p ∈ L := by
      have hfc : ContinuousAt o.f o.z :=
        (N24_1Fin.fbij hz).1.continuousOn.continuousAt (isOpen_H.mem_nhds hz)
      have h3 := hfc.tendsto
      rw [N24_1Fin.f_center] at h3
      filter_upwards [h3.eventually h1, isOpen_H.mem_nhds hz] with p hp hpH
      exact ⟨_, hp, N24_1Fin.inv_f hz (le_of_lt hpH)⟩
    have h3 : Tendsto (fun t : ℝ => o.z + t) (𝓝[≠] 0) (𝓝 o.z) := by
      have : Continuous fun t : ℝ => o.z + t := by fun_prop
      have h4 := this.tendsto 0
      rw [Complex.ofReal_zero, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h4 : ∀ a : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, (o.z + t).re ≠ a := fun a => by
      by_cases ha : a = o.z.re
      · filter_upwards [self_mem_nhdsWithin] with t ht h5
        rw [Complex.add_re, Complex.ofReal_re, ha] at h5
        exact ht (by simpa using h5)
      · have h5 : ∀ᶠ p : ℂ in 𝓝 o.z, p.re ≠ a :=
          Complex.continuous_re.continuousAt.eventually_ne (Ne.symm ha)
        exact h3.eventually h5
    obtain ⟨t, ht1, ht2, ht3⟩ := ((h3.eventually h2).and ((h4 0).and (h4 q))).exists
    exact ⟨_, ht1, ht2, ht3⟩
  obtain ⟨y₁, hy₁, hΩo, hΩc, hΩs⟩ := slit_domain hLc' hLH hLconn' hpre hz₁
  set Ω := H \ (L ∪ vcut z₁.re y₁) with hΩ
  have hne : Ω ≠ univ := fun he => by
    have : (0 : ℂ) ∈ Ω := he ▸ mem_univ _
    exact absurd (show 0 < (0 : ℂ).im from this.1) (by simp)
  -- the chart at the tip
  obtain ⟨r₀, hr₀, hb₀⟩ : ∃ r₀ > 0, ball (0 : ℂ) r₀ ⊆ (L ∪ vcut z₁.re y₁)ᶜ := by
    refine Metric.isOpen_iff.1 (hLc'.isClosed.union (isClosed_vcut _ _)).isOpen_compl 0 ?_
    rintro (h1 | h1)
    · exact absurd (show 0 < (0 : ℂ).im from hLH h1) (by simp)
    · exact hz₁0 h1.1.symm
  have B₀ : BdChart Ω id 0 r₀ := by
    refine ⟨hr₀, differentiableOn_id, injOn_id _, fun z hz' => ⟨hz'.1, hb₀ (by simpa using hz'.2)⟩,
      fun t _ ht => ?_⟩
    have : 0 < (id (t : ℂ)).im := ht.1
    simp at this
  -- the chart at the wall
  obtain ⟨r₁, hr₁, hb₁⟩ : ∃ r₁ > 0, ∀ v ∈ ball (0 : ℂ) r₁, v - Complex.I ∈ ext K ∧ (σ v).re ≠ z₁.re ∧
      ‖v‖ < 2 := by
    have e1 : ∀ᶠ v : ℂ in 𝓝 0, v - Complex.I ∈ ext K := by
      have h1 : ContinuousAt (fun v : ℂ => v - Complex.I) 0 := by fun_prop
      exact h1.preimage_mem_nhds (by
        rw [zero_sub]; exact h.isOpen_ext.mem_nhds hIe)
    have hc : ContinuousAt σ 0 := by
      have h1 : ContinuousAt (fun v : ℂ => v - Complex.I) 0 := by fun_prop
      have h2 : ContinuousAt (J K) ((0 : ℂ) - Complex.I) := by
        rw [zero_sub]; exact h.J_diff.continuousOn.continuousAt (h.isOpen_ext.mem_nhds hIe)
      have h3 : ContinuousAt o.inv (J K ((0 : ℂ) - Complex.I)) :=
        hcont.continuousAt (isOpen_ball.mem_nhds (by
          rw [zero_sub]; exact hJD _ hIe))
      exact h3.comp (f := fun v : ℂ => J K (v - Complex.I))
        (h2.comp (f := fun v : ℂ => v - Complex.I) h1)
    have e2 : ∀ᶠ v : ℂ in 𝓝 0, (σ v).re ≠ z₁.re :=
      (Complex.continuous_re.continuousAt.comp hc).eventually_ne (Ne.symm hz₁q)
    have e3 : ∀ᶠ v : ℂ in 𝓝 0, ‖v‖ < 2 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) two_pos] with v hv using mem_ball_zero_iff.1 hv
    exact Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  have hσd : DifferentiableOn ℂ σ (ball 0 r₁) :=
    (inv_diff o hz).comp (h.J_diff.comp ((differentiableOn_id).sub_const _) fun v hv => (hb₁ v hv).1)
      fun v hv => hJD _ (hb₁ v hv).1
  have hσi : InjOn σ (ball 0 r₁) := fun v hv w hw he => by
    have h1 := (hσphys v (hb₁ v hv).1).2.2
    have h2 := (hσphys w (hb₁ w hw).1).2.2
    rw [he, h2] at h1
    exact (sub_left_injective h1).symm
  have hB : ∀ v ∈ ball (0 : ℂ) r₁, (v - Complex.I ∈ physB ↔ 0 < v.im) := fun v hv => by
    constructor
    · intro h1
      have := h1.1
      rw [Complex.sub_im, Complex.I_im] at this; linarith
    · intro h1
      refine ⟨by rw [Complex.sub_im, Complex.I_im]; linarith, ?_⟩
      rw [sub_add_cancel]; exact (hb₁ v hv).2.2
  have hinL : ∀ v ∈ ball (0 : ℂ) r₁, (σ v ∈ L ↔ ¬ 0 < v.im) := fun v hv => by
    have h1 := hσphys v (hb₁ v hv).1
    rw [← hB v hv, ← h1.2.2]
    constructor
    · rintro ⟨w, hw, he⟩ hB'
      have h2 : o.f (σ v) = w := by rw [← he]; exact (N24_1Fin.f_inv_D hz (hL1 hw)).1
      unfold phys at hB'
      rw [h2] at hB'
      rcases hw.2 with h0 | h0
      · rw [h0] at h2
        rw [h1.2.1] at h2
        exact (h.J_mem (hb₁ v hv).1).2 h2
      · exact h0 hB'
    · intro hB'
      by_contra h2
      exact hB' (hout _ h1.1 h2).2
  have B₁ : BdChart Ω σ 0 r₁ := by
    refine ⟨hr₁, by simpa using hσd, by simpa using hσi, fun v hv => ?_, fun t ht hm => ?_⟩
    · have hv2 : v ∈ ball (0 : ℂ) r₁ := by simpa using hv.2
      refine ⟨(hσphys v (hb₁ v hv2).1).1, ?_⟩
      rintro (h1 | h1)
      · exact (hinL v hv2).1 h1 hv.1
      · exact (hb₁ v hv2).2.1 h1.1
    · have ht2 : (t : ℂ) ∈ ball (0 : ℂ) r₁ := by simpa using ht
      exact hm.2 (Or.inl ((hinL t ht2).2 (by simp)))
  have hd : id ((0 : ℝ) : ℂ) ≠ σ ((0 : ℝ) : ℂ) := fun he => by
    have h1 : 0 < (σ 0).im := hq.1
    rw [Complex.ofReal_zero] at he
    rw [← he] at h1
    simp at h1
  obtain ⟨G, k₀, k₁, δ, hδ, hGd, hGb, ⟨hk₀, hk₀0, -, hk₀e⟩, ⟨hk₁, hk₁0, hk₁m, hk₁e⟩⟩ :=
    exists_two_flat hΩo hΩc hΩs hne B₀ B₁ hd hs
  refine ⟨G, k₀, k₁, δ, hδ, hGd, hGb.injOn, fun u hu => ?_,
    ⟨hk₀, by rw [hk₀0, Complex.ofReal_zero], hk₀e⟩,
    ⟨hk₁, by rw [hk₁0, Complex.ofReal_zero], fun u hu => ?_⟩⟩
  · have h1 := hGb.mapsTo hu
    exact ⟨h1.1, hout _ h1.1 fun h2 => h1.2 (Or.inl h2)⟩
  · have h1 : k₁ u ∈ ball (0 : ℂ) r₁ := by simpa using hk₁m hu.2
    show phys K o (G u) + Complex.I = k₁ u
    rw [hk₁e hu]
    show phys K o (σ (k₁ u)) + Complex.I = k₁ u
    rw [(hσphys _ (hb₁ _ h1).1).2.2, sub_add_cancel]

end IGBlueprint.Lib.N27_1Fin
