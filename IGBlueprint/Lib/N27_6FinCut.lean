import IGBlueprint.Lib.N27_6FinFib

/-!
# Node 27.6: the cut of a landing ray

`Cut`: after the time `s` the ray stays in the image of the collar, does not meet its past, and tends in the collar to the real
point `x`. `exists_cut`: each landing has such a rational time. `Cut.comp`, `Cut.tip_comp`: the rest of the ray and a
neighbourhood of its tip lie in the component next to `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

structure Cut (W : WallCollar) (U : Window) (γ : Ray) (s x : ℝ) : Prop where
  mem : s ∈ Alive U γ
  hx : x ∈ Ioo (-W.r) W.r
  inn : ∀ t ∈ Alive U γ, s ≤ t → posAt U γ t ∈ W.f '' halfDisk W.r
  off : ∀ t ∈ Alive U γ, s < t → ∀ u ≤ s, posAt U γ u ≠ posAt U γ t
  lim : Tendsto (fun t => W.inv (posAt U γ t)) (late (Alive U γ)) (𝓝 (x : ℂ))

variable {W : WallCollar} {U : Window} {γ : Ray} {s x : ℝ}

theorem continuousOn_winv (hW : bankChart (points U) W.r W.f) : ContinuousOn W.inv (W.f '' halfDisk W.r) :=
  (winv_diff hW).continuousOn

theorem isOpen_coll (hW : bankChart (points U) W.r W.f) : IsOpen (W.f '' halfDisk W.r) :=
  SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_halfDisk _) hW.2.1 hW.2.2.1

/-- In the collar the ray is simple. -/
theorem simple_coll (h : Fine U γ) (hW : bankChart (points U) W.r W.f) (hbc : ContinuousOn W.branch (halfDisk W.r))
    (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) {a b : ℝ} (hb : b ∈ Alive U γ)
    (hin : ∀ t ∈ Icc a b, posAt U γ t ∈ W.f '' halfDisk W.r) (hab : a ≤ b) (he : posAt U γ a = posAt U γ b) : a = b := by
  have hw := h.walks
  have hal : ∀ t ∈ Icc a b, t ∈ Alive U γ := fun t ht => low_alive hb ht.2
  have hv : ∀ t ∈ Icc a b, Complex.exp (Ray.logPath U γ t) = posAt U γ t := fun t ht =>
    hw.exp_logPath (hal t ht) (h.ne_zero (hal t ht))
  have h1 := N29_1.connected_turn_constant (U := Icc a b)
    (d := fun t => (Ray.logPath U γ t).im - W.branch (W.inv (posAt U γ t))) isPreconnected_Icc
    ((Complex.continuous_im.comp_continuousOn fun t ht =>
        (hw.continuousAt_logPath (hal t ht) (h.ne_zero (hal t ht))).continuousWithinAt).sub
      (hbc.comp ((continuousOn_winv hW).comp (fun t ht => (hw.continuousAt_pos (hal t ht)).continuousWithinAt) hin)
        fun t ht => (winv_mem (hin t ht)).1))
    (fun t ht => by
      refine N27_1Fin.argOf_diff (N27_1Fin.argOf_im (hv t ht)) ?_
      have h2 := winv_mem (hin t ht)
      have h3 := hba _ h2.1
      rwa [h2.2] at h3) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have h4 : (Ray.logPath U γ a).im = (Ray.logPath U γ b).im := by
    have : (Ray.logPath U γ a).im - _ = (Ray.logPath U γ b).im - _ := h1
    rw [he] at this; linarith
  have h5 : (Ray.logPath U γ a).re = (Ray.logPath U γ b).re := by
    have e1 := congrArg norm (hv a (left_mem_Icc.2 hab))
    have e2 := congrArg norm (hv b (right_mem_Icc.2 hab))
    rw [Complex.norm_exp] at e1 e2
    rw [he, ← e2] at e1
    exact Real.exp_injective e1
  have h6 := (h.logArc 0).inj (hal a (left_mem_Icc.2 hab)) (hal b (right_mem_Icc.2 hab))
    (show deck 0 _ = deck 0 _ from congrArg _ (Complex.ext h5 h4))
  exact h6

/-- **Each landing in the collar has a rational cut.** -/
theorem exists_cut (h : Fine U γ) (hW : bankChart (points U) W.r W.f) (hbc : ContinuousOn W.branch (halfDisk W.r))
    (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) (h0 : (0 : ℂ) ∈ points U) (hx : x ∈ Ioo (-W.r) W.r)
    (hin : ∀ᶠ t in late (Alive U γ), posAt U γ t ∈ W.f '' halfDisk W.r)
    (hlim : Tendsto (fun t => W.inv (posAt U γ t)) (late (Alive U γ)) (𝓝 (x : ℂ))) {q : ℝ → Prop}
    (hq : ∀ᶠ t in late (Alive U γ), q t) :
    ∃ s : ℚ, Cut W U γ s x ∧ ∀ t ∈ Alive U γ, (s : ℝ) ≤ t → q t := by
  have hw := h.walks
  have ho := isOpen_alive hw
  have hl : ∀ t ∈ Alive U γ, Iic t ⊆ Alive U γ := fun t ht => low_alive ht
  have hne : (Alive U γ).Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  obtain ⟨c, hc, h1⟩ := (late_iff ho hl hne).1 (hin.and hq)
  obtain ⟨c', hc', hcc⟩ : ∃ c' ∈ Alive U γ, (c : ℝ) < c' := by
    obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.1 ho c hc
    exact ⟨c + e / 2, h1 (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos he)]; linarith), by linarith⟩
  -- the past up to `c'` is compact in the domain
  obtain ⟨n, hn⟩ := hw.level hc'
  have hKc : IsCompact ((γ n).trace c') := (hull_trace (hw.geo n) hn.le).comp
  have hKU : (γ n).trace c' ⊆ points U := by
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact h0
    · exact hw.inside n u ((mem_Iic.1 hu).trans hn.le)
  have h2 : ∀ᶠ t in late (Alive U γ), posAt U γ t ∉ (γ n).trace c' := by
    have h3 : Tendsto (fun t => W.inv (posAt U γ t)) (late (Alive U γ)) (𝓝[halfDisk W.r] (x : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, hin.mono fun t ht => (winv_mem ht).1⟩
    filter_upwards [h3.eventually (hW.2.2.2.2 x hx _ hKU hKc), hin] with t h4 h5
    rwa [(winv_mem h5).2] at h4
  obtain ⟨s, hs, h3⟩ := (late_iff ho hl hne).1 (h2.and (N25_6Fin.late_mem hc'))
  have hcs : (c' : ℝ) ≤ s := by
    by_contra h4
    have h4 := not_le.1 h4
    exact lt_irrefl _ (mem_Ioi.1 (h3 c' hc' h4).2.2)
  refine ⟨s, ⟨hs, hx, fun t ht hst => (h1 t ht (by linarith)).1, fun t ht hst u hu he => ?_, hlim⟩,
    fun t ht hst => (h1 t ht (by linarith)).2⟩
  by_cases huc : u ≤ c'
  · refine (h3 t ht hst).1 (Or.inr ⟨u, huc, ?_⟩)
    rw [← he, (hw.read (huc.trans hn.le)).2]
  · have h5 := simple_coll h hW hbc hba ht (fun y hy => (h1 y (low_alive ht hy.2) (by linarith [hy.1])).1)
      (hu.trans hst.le) he
    linarith

/-- The component next to a boundary point of the collar. -/
theorem exists_next (hW : bankChart (points U) W.r W.f) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U)
    (hx : x ∈ Ioo (-W.r) W.r) : ∃ ε > 0, ∃ q ∈ W.f '' halfDisk W.r \ K, ∀ z ∈ H ∩ ball (x : ℂ) ε,
      z ∈ halfDisk W.r ∧ W.f z ∈ connectedComponentIn (W.f '' halfDisk W.r \ K) q := by
  have h1 := hW.2.2.2.2 x hx K hKU hK
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) W.r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
  obtain ⟨ε₁, hε₁, h2⟩ := Metric.isOpen_iff.1 isOpen_ball _ hxb
  obtain ⟨ε₂, hε₂, h3⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  have h4 : ∀ z ∈ H ∩ ball (x : ℂ) ε, z ∈ halfDisk W.r ∧ W.f z ∈ W.f '' halfDisk W.r \ K := fun z hz => by
    have h5 : z ∈ halfDisk W.r := ⟨hz.1, h2 (ball_subset_ball (min_le_left _ _) hz.2)⟩
    exact ⟨h5, ⟨z, h5, rfl⟩, h3 ⟨ball_subset_ball (min_le_right _ _) hz.2, h5⟩⟩
  have hne : ((x : ℂ) + (ε / 2 : ℝ) * Complex.I) ∈ H ∩ ball (x : ℂ) ε := by
    refine ⟨?_, ?_⟩
    · show 0 < ((x : ℂ) + (ε / 2 : ℝ) * Complex.I).im
      simp; exact hε0
    · rw [mem_ball_iff_norm]; simp [abs_of_pos hε0]; exact hε0
  refine ⟨ε, hε0, _, (h4 _ hne).2, fun z hz => ⟨(h4 z hz).1, ?_⟩⟩
  have h6 : IsPreconnected (W.f '' (H ∩ ball (x : ℂ) ε)) :=
    ((N27_1Fin.convex_H.inter (convex_ball _ _)).isPreconnected).image _
      (hW.2.1.continuousOn.mono fun z hz => (h4 z hz).1)
  exact h6.subset_connectedComponentIn ⟨_, hne, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact (h4 z hz).2) ⟨z, hz, rfl⟩

/-- **The rest of the ray is in the component next to its landing point.** -/
theorem Cut.comp (C : Cut W U γ s x) (h : Fine U γ) {K : Set ℂ} (hK : K = insert 0 (posAt U γ '' Iic s)) {q : ℂ} {ε : ℝ}
    {x₀ : ℝ} (hq : ∀ z ∈ H ∩ ball (x₀ : ℂ) ε, z ∈ halfDisk W.r ∧ W.f z ∈ connectedComponentIn (W.f '' halfDisk W.r \ K) q)
    (hx : |x - x₀| < ε) : ∀ t ∈ Alive U γ, s < t → posAt U γ t ∈ connectedComponentIn (W.f '' halfDisk W.r \ K) q := by
  have hw := h.walks
  have ho := isOpen_alive hw
  have hin : ∀ t ∈ Alive U γ ∩ Ioi s, posAt U γ t ∈ W.f '' halfDisk W.r \ K := fun t ht => by
    refine ⟨C.inn t ht.1 (le_of_lt ht.2), fun hc => ?_⟩
    rw [hK] at hc
    rcases hc with h1 | ⟨u, hu, h1⟩
    · exact h.ne_zero ht.1 h1
    · exact C.off t ht.1 ht.2 u hu h1
  have hpre : IsPreconnected (posAt U γ '' (Alive U γ ∩ Ioi s)) :=
    ((N25_6Fin.ordConnected_alive.inter ordConnected_Ioi).isPreconnected).image _ fun t ht =>
      (hw.continuousAt_pos ht.1).continuousWithinAt
  have hNB : (late (Alive U γ)).NeBot := N43_2Fin.neBot_late ⟨s, C.mem⟩ ho
  obtain ⟨t₁, ht₁, h2⟩ : ∃ t ∈ Alive U γ ∩ Ioi s, W.inv (posAt U γ t) ∈ ball (x₀ : ℂ) ε := by
    have h1 := C.lim.eventually (isOpen_ball.mem_nhds (show (x : ℂ) ∈ ball (x₀ : ℂ) ε by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hx))
    obtain ⟨t, h3, h4⟩ := (h1.and (N25_6Fin.late_mem C.mem)).exists
    exact ⟨t, h4, h3⟩
  have h3 := winv_mem (hin t₁ ht₁).1
  have h4 := (hq _ ⟨h3.1.1, h2⟩).2
  rw [h3.2] at h4
  intro t ht hst
  have h5 := hpre.subset_connectedComponentIn ⟨t₁, ht₁, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hin t ht)
  rw [← connectedComponentIn_eq h4] at h5
  exact h5 ⟨t, ⟨ht, hst⟩, rfl⟩

end IGBlueprint.Lib.N27_6Fin
