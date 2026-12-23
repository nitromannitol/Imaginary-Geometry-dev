import IGBlueprint.Lib.N14_1FinTrcRomBld

/-!
# Node 14.1, room at a tip: the arc along a model

The model `g` may touch the wall, so the arc is taken in a thin connected neighbourhood of the model in the open half-plane. It starts with the segment
of the box in front of the tip and stops at its first visit of the level `ℓ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N14_1FinTrcCor (JArc jarc_seg arc_join)
open QuantumZipper (H)

attribute [-instance] curveTopology

/-- **A thin neighbourhood of a path in the closed half-plane** is connected in the open half-plane. -/
theorem half_thick {g : ℝ → ℂ} {τ c : ℝ} (hg : ContinuousOn g (Icc τ c)) (hτ : τ ≤ c) (hu : ∀ r ∈ Icc τ c, 0 ≤ (g r).im) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (thickening ε (g '' Icc τ c) ∩ H) ∧ ∀ r ∈ Icc τ c, g r + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ thickening ε (g '' Icc τ c) ∩ H := by
  set f : ℝ → ℂ := fun r => g r + ((ε / 2 : ℝ) : ℂ) * Complex.I
  have hd : ∀ r, dist (f r) (g r) < ε := fun r => by
    rw [dist_eq_norm]; show ‖g r + _ - g r‖ < ε
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hfH : ∀ r ∈ Icc τ c, f r ∈ H := fun r hr => by
    show 0 < (g r + ((ε / 2 : ℝ) : ℂ) * Complex.I).im
    have : (g r + ((ε / 2 : ℝ) : ℂ) * Complex.I).im = (g r).im + ε / 2 := by simp
    rw [this]; linarith [hu r hr]
  have hf : ∀ r ∈ Icc τ c, f r ∈ thickening ε (g '' Icc τ c) ∩ H := fun r hr => ⟨mem_thickening_iff.2 ⟨_, ⟨r, hr, rfl⟩, hd r⟩, hfH r hr⟩
  refine ⟨?_, hf⟩
  have hfc : IsPreconnected (f '' Icc τ c) := isPreconnected_Icc.image _ (hg.add continuousOn_const)
  refine isPreconnected_of_forall (f τ) fun y hy => ?_
  obtain ⟨_, ⟨r, hr, rfl⟩, hxy⟩ := mem_thickening_iff.1 hy.1
  refine ⟨f '' Icc τ c ∪ ball (g r) ε ∩ H, union_subset (by rintro _ ⟨r, hr, rfl⟩; exact hf r hr)
    (inter_subset_inter_left _ (ball_subset_thickening (mem_image_of_mem g hr) ε)), .inl ⟨τ, ⟨le_rfl, hτ⟩, rfl⟩, .inr ⟨hxy, hy.2⟩, ?_⟩
  exact hfc.union (f r) ⟨r, hr, rfl⟩ ⟨hd r, hfH r hr⟩ ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected

variable {F : ℂ → ℂ} {g : ℝ → ℂ} {τ c ℓ s₁ : ℝ} {W D : Set ℂ}

/-- **The arc.** -/
theorem arc_of (hFc : ContinuousOn F fr) (hFi : InjOn F fr) (hFu : MapsTo F fr H) (hg : ContinuousOn g (Icc τ c)) (hτ : τ ≤ c)
    (hu : ∀ r ∈ Icc τ c, 0 ≤ (g r).im) (hD : IsOpen D) (hgD : ∀ r ∈ Icc τ c, g r ∈ D) (hDW : D ∩ H ⊆ W)
    (hDB : ∀ w ∈ fr, -(1 / 8) ≤ w.re → |w.im| ≤ 1 / 2 → F w ∉ D) (hbox : ∀ z ∈ fr, -(1 / 4) < z.re → z.re < 0 → |z.im| < 1 → F z ∈ W)
    (gc : g c = F ⟨-(3 / 16), 0⟩) (hτl : ‖g τ‖ < Real.exp ℓ) (hbl : ∀ z ∈ fr, -(1 / 4) < z.re → z.re < 0 → |z.im| < 1 → Real.exp ℓ < ‖F z‖)
    (h0 : 0 < s₁) (h1 : s₁ ≤ 1 / 8) : ∃ (L₀ : Set ℂ) (p : ℂ), JArc L₀ (F ⟨-s₁, -(1 / 2)⟩) p ∧ ‖p‖ = Real.exp ℓ ∧ L₀ ⊆ W ∧
      (∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), F ⟨-s₁, y⟩ ∈ L₀) ∧ ∀ z ∈ L₀, Real.exp ℓ ≤ ‖z‖ := by
  have hK : IsCompact (g '' Icc τ c) := isCompact_Icc.image_of_continuousOn hg
  obtain ⟨ε₁, e1, t1⟩ := hK.exists_cthickening_subset_open hD (by rintro _ ⟨r, hr, rfl⟩; exact hgD r hr)
  set ε := min ε₁ (Real.exp ℓ - ‖g τ‖)
  have e0 : 0 < ε := lt_min e1 (by linarith)
  obtain ⟨v1, v2⟩ := half_thick hg hτ hu e0
  set V₁ := thickening ε (g '' Icc τ c) ∩ H
  have hV₁ : V₁ ⊆ D ∩ H := inter_subset_inter_left _ ((thickening_subset_cthickening _ _).trans ((cthickening_mono (min_le_left _ _) _).trans t1))
  -- the part in the box
  set R : Set ℂ := Ioo (-(1 / 4)) (-(1 / 8)) ×ℂ Ioo (-1) 1
  have hRf : R ⊆ fr := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hRo : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hmR : (⟨-(3 / 16), 0⟩ : ℂ) ∈ R := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  set m := F ⟨-(3 / 16), 0⟩
  set V := V₁ ∪ F '' R
  have hVo : IsOpen V := (isOpen_thickening.inter N1_1.isOpen_H).union (N14_1FinTrcInn.open_image hRo (hFc.mono hRf) (hFi.mono hRf))
  have hm1 : m ∈ V₁ := ⟨self_subset_thickening e0 _ ⟨c, ⟨hτ, le_rfl⟩, gc⟩, hFu (hRf hmR)⟩
  have hVc : IsPreconnected V := v1.union m hm1 ⟨_, hmR, rfl⟩ ((cvx (convex_Ioo _ _) (convex_Ioo _ _)).isPreconnected.image _ (hFc.mono hRf))
  have hVW : V ⊆ W := union_subset (hV₁.trans hDW) (by
    rintro _ ⟨z, hz, rfl⟩; exact hbox z (hRf hz) hz.1.1 (by linarith [hz.1.2]) (abs_lt.2 hz.2))
  -- the arc to the level `ℓ`
  obtain ⟨A, hAV, hA⟩ := arc_join hVo hVc (.inr ⟨_, hmR, rfl⟩ : m ∈ V) (.inl (v2 τ ⟨le_rfl, hτ⟩))
  have hmn : Real.exp ℓ < ‖m‖ := hbl _ (hRf hmR) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p, hp, A₁, hA₁, j1, j2⟩ := hA.first (K := {z | ‖z‖ ≤ Real.exp ℓ}) (isClosed_le continuous_norm continuous_const) (by
    show ‖g τ + _‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ε ≤ Real.exp ℓ - ‖g τ‖ := min_le_right _ _
    linarith)
  have hA₁l : ∀ z ∈ A₁, z ≠ p → Real.exp ℓ < ‖z‖ := fun z hz hn => by
    by_contra h; exact hn (j2 ⟨hz, not_lt.1 h⟩)
  have hmp : m ≠ p := fun e => by rw [e] at hmn; exact absurd hp (not_le.2 hmn)
  have hpn : ‖p‖ = Real.exp ℓ := by
    refine le_antisymm hp ?_
    have : A₁ \ {p} ⊆ {z | Real.exp ℓ ≤ ‖z‖} := fun z hz => (hA₁l z hz.1 hz.2).le
    exact (isClosed_le continuous_const continuous_norm).closure_subset_iff.2 this (j1.acc hmp)
  -- the segments in the box
  set x₀ : ℂ := ⟨-s₁, -(1 / 2)⟩
  set x₁ : ℂ := ⟨-s₁, 1 / 2⟩
  set x₂ : ℂ := ⟨-(3 / 16), 0⟩
  set T₁ := segment ℝ x₀ x₁
  set T₂ := segment ℝ x₁ x₂
  have hT₁ : T₁ ⊆ {z | z.re = -s₁ ∧ z.im ∈ Icc (-(1 / 2)) (1 / 2)} :=
    Convex.segment_subset (cvx (convex_singleton (-s₁)) (convex_Icc (-(1 / 2) : ℝ) (1 / 2))) ⟨rfl, by norm_num, by norm_num⟩ ⟨rfl, by norm_num, by norm_num⟩
  have hT₂ : ∀ z ∈ T₂, z = x₁ ∨ z.re < -s₁ ∧ -(3 / 16) ≤ z.re ∧ z.im ∈ Icc 0 (1 / 2) := by
    intro z hz
    rw [show T₂ = _ from segment_eq_image' ℝ x₁ x₂] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    rcases hr.1.eq_or_lt with h | h
    · left; rw [← h]; simp
    · right
      have a1 : (x₁ + r • (x₂ - x₁)).re = -s₁ + r * (-(3 / 16) + s₁) := by simp [x₁, x₂]
      have a2 : (x₁ + r • (x₂ - x₁)).im = 1 / 2 - r * (1 / 2) := by simp [x₁, x₂]; ring
      show (x₁ + r • (x₂ - x₁)).re < -s₁ ∧ -(3 / 16) ≤ (x₁ + r • (x₂ - x₁)).re ∧ (x₁ + r • (x₂ - x₁)).im ∈ _
      rw [a1, a2]
      exact ⟨by nlinarith, by nlinarith [hr.2], by linarith [hr.2], by linarith⟩
  have big : ∀ z ∈ T₁ ∪ T₂, z ∈ fr ∧ -(1 / 4) < z.re ∧ z.re < 0 ∧ |z.im| < 1 := by
    have : ∀ z : ℂ, -(1 / 4) < z.re → z.re < 0 → z.im ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → z ∈ fr ∧ -(1 / 4) < z.re ∧ z.re < 0 ∧ |z.im| < 1 := fun z a b c =>
      ⟨⟨⟨by linarith, by linarith⟩, by linarith [c.1], by linarith [c.2]⟩, a, b, abs_lt.2 ⟨by linarith [c.1], by linarith [c.2]⟩⟩
    rintro z (hz | hz)
    · obtain ⟨a, b⟩ := hT₁ hz; exact this z (by linarith) (by linarith) b
    · rcases hT₂ z hz with rfl | ⟨a, b, c1, c2⟩
      · exact this _ (by show -(1 / 4) < -s₁; linarith) (by show -s₁ < 0; linarith) ⟨by norm_num, by norm_num⟩
      · exact this z (by linarith) (by linarith) ⟨by linarith, c2⟩
  have f1 : T₁ ⊆ fr := fun z hz => (big z (.inl hz)).1
  have f2 : T₂ ⊆ fr := fun z hz => (big z (.inr hz)).1
  have hB1 : Disjoint V (F '' T₁) := by
    refine disjoint_right.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzV
    obtain ⟨a, b⟩ := hT₁ hz
    rcases hzV with h | ⟨w, hw, e⟩
    · exact hDB z (f1 hz) (by linarith) (abs_le.2 b) (hV₁ h).1
    · rw [hFi (hRf hw) (f1 hz) e] at hw; linarith [hw.1.2]
  obtain ⟨_, ⟨q, hq, rfl⟩, A₂, hA₂, j3, j4⟩ := j1.symm.first (K := F '' T₂)
    (((jarc_seg x₁ x₂).compact.image_of_continuousOn (hFc.mono f2)).isClosed) ⟨x₂, right_mem_segment ℝ _ _, rfl⟩
  have hqT : segment ℝ x₁ q ⊆ T₂ := (convex_segment x₁ x₂).segment_subset (left_mem_segment ℝ _ _) hq
  have J1 := (jarc_seg x₀ x₁).image (hFc.mono f1) (hFi.mono f1)
  have J2 := (jarc_seg x₁ q).image (hFc.mono (hqT.trans f2)) (hFi.mono (hqT.trans f2))
  have J3 := J1.union J2 (by
    rintro _ ⟨⟨z, hz, rfl⟩, w, hw, e⟩
    rw [hFi (f2 (hqT hw)) (f1 hz) e] at hw
    rcases hT₂ z (hqT hw) with rfl | ⟨a, -⟩
    · rfl
    · exact absurd (hT₁ hz).1 a.ne)
  have J4 := J3.union j3.symm (by
    rintro z ⟨h | h, hz⟩
    · exact absurd h (disjoint_left.1 hB1 (hAV (hA₁ (hA₂ hz))))
    · exact j4 ⟨hz, image_mono hqT h⟩)
  refine ⟨_, p, J4, hpn, ?_, fun y hy => .inl (.inl ⟨⟨-s₁, y⟩, ?_, rfl⟩), ?_⟩
  · rintro z ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | hz)
    · obtain ⟨a, b, c1, d⟩ := big w (.inl hw); exact hbox w a b c1 d
    · obtain ⟨a, b, c1, d⟩ := big w (.inr (hqT hw)); exact hbox w a b c1 d
    · exact hVW (hAV (hA₁ (hA₂ hz)))
  · rw [segment_eq_image']
    refine ⟨y + 1 / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, Complex.ext ?_ ?_⟩
    · simp [x₀, x₁]
    · simp [x₀, x₁]; ring
  · rintro z ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | hz)
    · obtain ⟨a, b, c1, d⟩ := big w (.inl hw); exact (hbl w a b c1 d).le
    · obtain ⟨a, b, c1, d⟩ := big w (.inr (hqT hw)); exact (hbl w a b c1 d).le
    · by_cases h : z = p
      · rw [h, hpn]
      · exact (hA₁l z (hA₂ hz) h).le

end IGBlueprint.Lib.N14_1FinTrcRom
