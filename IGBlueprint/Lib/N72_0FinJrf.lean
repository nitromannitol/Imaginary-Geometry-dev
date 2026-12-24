import IGBlueprint.Lib.N47_2FinSpa
import IGBlueprint.Lib.RMkFlow

/-!
# Node 72.0, JoinStep: the flow of an arc of the circle

`fwd`: between two characteristics of the driver, and a little beyond them, every point of the circle has a characteristic up to the time `T`.
`arc_free`: hence no point of the arc is on the trace up to `T`, and the disk side of a neighbourhood of each point is in the domain.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N47_2Fin GapPath

variable {W : Angle} {T : ℝ≥0} {θ₁ θ₂ : ℝ → ℝ}

/-- Solutions keep the order. -/
theorem sol_mono {b w : ℝ → ℝ} (hb : Admissible b) (ha : Antitone b) (hw : Continuous w) {x y : ℝ} (hxy : x ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    pathSol b x w t ≤ pathSol b y w t := by
  have hcb : Continuous b := by obtain ⟨⟨K, hK⟩, -⟩ := hb; exact hK.continuous
  have cx := continuousOn_pathSol (x := x) hb hw ht
  have cy := continuousOn_pathSol (x := y) hb hw ht
  by_contra! hno
  have hc : ContinuousOn (fun u => pathSol b x w u - pathSol b y w u) (Icc 0 t) := cx.sub cy
  let S := {u ∈ Icc (0 : ℝ) t | pathSol b x w u - pathSol b y w u ≤ 0}
  have hS : IsCompact S := by
    have e : S = Icc 0 t ∩ (fun u => pathSol b x w u - pathSol b y w u) ⁻¹' Iic 0 := rfl
    rw [e]
    exact isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, by
    show pathSol b x w 0 - pathSol b y w 0 ≤ 0
    unfold pathSol; rw [uncSol_zero hb hw, uncSol_zero hb hw]; linarith⟩
  have hs := hS.sSup_mem ⟨0, h0⟩
  set s := sSup S
  have hint : ∀ z, ∀ a ∈ Icc (0 : ℝ) t, ∀ c ∈ Icc (0 : ℝ) t, IntervalIntegrable (fun u => b (pathSol b z w u)) volume a c := fun z a ha c hc =>
    ((hcb.comp_continuousOn (continuousOn_pathSol (x := z) hb hw ht)).mono (by
      exact ordConnected_Icc.uIcc_subset ha hc)).intervalIntegrable
  have m0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have mt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have e : ∀ z, pathSol b z w t - pathSol b z w s = w t - w s + ∫ u in s..t, b (pathSol b z w u) := fun z => by
    rw [pathSol_eq hb hw ht, pathSol_eq hb hw hs.1.1, ← intervalIntegral.integral_add_adjacent_intervals (hint z 0 m0 s hs.1) (hint z s hs.1 t mt)]
    ring
  have h1 : ∫ u in s..t, b (pathSol b x w u) ≤ ∫ u in s..t, b (pathSol b y w u) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs.1.2 (hint x s hs.1 t mt) (hint y s hs.1 t mt) fun u hu => ha ?_
    by_contra! h
    exact absurd (le_csSup hS.bddAbove (show u ∈ S from ⟨⟨hs.1.1.trans hu.1.le, hu.2.le⟩, by linarith⟩)) (not_le.2 hu.1)
  have e1 := e x
  have e2 := e y
  have h2 : pathSol b x w s - pathSol b y w s ≤ 0 := hs.2
  linarith

/-- A characteristic is a solution. -/
theorem char_sol (hW : Continuous W) {θ : ℝ → ℝ} (h : IsChar W 0 T θ) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    (hm : ∀ u ∈ Icc (0 : ℝ) T, θ u - W u.toNNReal ∈ Icc ε (2 * π - ε)) :
    ∀ u ∈ Icc (0 : ℝ) T, θ u - W u.toNNReal = pathSol (gDrift 1 0 ε) (θ 0 - W 0) (fun u => -(W u.toNNReal - W 0)) u := by
  refine eq_pathSol (WinDet.admissible_one hε hεπ) (((cont_real hW).sub continuous_const).neg) T.2 (h.cont hW) fun t ht => ?_
  have h1 := (h.mono le_rfl ht.2).integral hW ht.1
  have h2 : ∫ s in (0 : ℝ)..t, gDrift 1 0 ε (θ s - W s.toNNReal) = ∫ s in (0 : ℝ)..t, Real.cot ((θ s - W s.toNNReal) / 2) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      rw [gDrift_of_mem (hm s ⟨hs.1, hs.2.trans ht.2⟩)]; ring
  rw [h2, h1]
  show _ = θ 0 - W 0 + -(W t.toNNReal - W 0) + _
  ring

theorem char_room (hW : Continuous W) {θ : ℝ → ℝ} (h : IsChar W 0 T θ) : ∃ ε, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) T, θ u - W u.toNNReal ∈ Icc ε (2 * π - ε) := by
  have hc := h.cont hW
  obtain ⟨a, ha, h1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (T.2 : (0 : ℝ) ≤ T)) hc
  obtain ⟨b, hb, h2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (T.2 : (0 : ℝ) ≤ T)) hc
  refine ⟨min (θ a - W a.toNNReal) (2 * π - (θ b - W b.toNNReal)), lt_min (h a ha).2.1 (by linarith [(h b hb).2.2]), fun u hu => ⟨(min_le_left _ _).trans (h1 hu), ?_⟩⟩
  have h3 : θ u - W u.toNNReal ≤ θ b - W b.toNNReal := h2 hu
  linarith [min_le_right (θ a - W a.toNNReal) (2 * π - (θ b - W b.toNNReal))]

/-- **The flow of an arc.** -/
theorem fwd (hW : Continuous W) (h₁ : IsChar W 0 T θ₁) (h₂ : IsChar W 0 T θ₂) :
    ∃ ε > 0, ∃ Φ : ℝ → ℝ → ℝ, (Continuous fun x => Φ x T) ∧ ∀ x ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε), Φ x 0 = x ∧ IsChar W 0 T (Φ x) := by
  obtain ⟨e₁, p₁, m₁⟩ := char_room hW h₁
  obtain ⟨e₂, p₂, m₂⟩ := char_room hW h₂
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, T.2⟩
  let ε := min e₁ e₂ / 2
  have hε : 0 < ε := half_pos (lt_min p₁ p₂)
  have l₁ : 2 * ε ≤ e₁ := by simp only [ε]; linarith [min_le_left e₁ e₂]
  have l₂ : 2 * ε ≤ e₂ := by simp only [ε]; linarith [min_le_right e₁ e₂]
  have hεπ : ε < π := by have := (m₁ 0 m0).1.trans (m₁ 0 m0).2; linarith
  let b := gDrift 1 0 ε
  let w : ℝ → ℝ := fun u => -(W u.toNNReal - W 0)
  have hw : Continuous w := ((cont_real hW).sub continuous_const).neg
  have hb : Admissible b := WinDet.admissible_one hε hεπ
  have ha : Antitone b := antitone_gDrift zero_le_one hε hεπ.le
  have s₁ := char_sol hW h₁ hε hεπ fun u hu => ⟨by linarith [(m₁ u hu).1], by linarith [(m₁ u hu).2]⟩
  have s₂ := char_sol hW h₂ hε hεπ fun u hu => ⟨by linarith [(m₂ u hu).1], by linarith [(m₂ u hu).2]⟩
  let Φ : ℝ → ℝ → ℝ := fun x u => pathSol b (x - W 0) w u + W u.toNNReal
  have lip : ∀ x y, ∀ u : ℝ, 0 ≤ u → |pathSol b (x - W 0) w u - pathSol b (y - W 0) w u| ≤ |x - y| := fun x y u hu => by
    have := RMk.abs_pathSol_sub_le hb ha hw (x - W 0) (y - W 0) hu
    rwa [sub_sub_sub_cancel_right] at this
  refine ⟨ε, hε, Φ, ?_, fun x hx => ⟨?_, fun u hu => ?_⟩⟩
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    simp only [Φ, add_sub_add_right_eq_sub]
    exact lip x y T T.2
  · show uncSol b (x - W 0) w 0 + w 0 + W (0 : ℝ).toNNReal = x
    rw [uncSol_zero hb hw]; simp [w]
  · have hm : pathSol b (x - W 0) w u ∈ Icc ε (2 * π - ε) := by
      constructor
      · have h1 : pathSol b (θ₁ 0 - ε - W 0) w u ≤ pathSol b (x - W 0) w u := sol_mono hb ha hw (by linarith [hx.1]) hu.1
        have h2 := (abs_le.1 (lip (θ₁ 0 - ε) (θ₁ 0) u hu.1)).1
        rw [show |θ₁ 0 - ε - θ₁ 0| = ε by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε], ← s₁ u hu] at h2
        linarith [(m₁ u hu).1]
      · have h1 : pathSol b (x - W 0) w u ≤ pathSol b (θ₂ 0 + ε - W 0) w u := sol_mono hb ha hw (by linarith [hx.2]) hu.1
        have h2 := (abs_le.1 (lip (θ₂ 0 + ε) (θ₂ 0) u hu.1)).2
        rw [show |θ₂ 0 + ε - θ₂ 0| = ε by rw [add_sub_cancel_left, abs_of_pos hε], ← s₂ u hu] at h2
        linarith [(m₂ u hu).2]
    have hr : Φ x u - W u.toNNReal = pathSol b (x - W 0) w u := add_sub_cancel_right _ _
    refine ⟨?_, by rw [hr]; exact ⟨hε.trans_le hm.1, by linarith [hm.2]⟩⟩
    have h1 := (uncSol_hasDerivWithinAt (x := x - W 0) hb hw T.2 u hu).add_const (W 0)
    have e1 : (fun v => uncSol b (x - W 0) w v + W 0) = Φ x := by
      funext v; show _ = uncSol b (x - W 0) w v + -(W v.toNNReal - W 0) + W v.toNNReal; ring
    rw [e1] at h1
    refine h1.congr_deriv ?_
    rw [hr, show b (pathSol b (x - W 0) w u) = _ from gDrift_of_mem hm]; ring

/-- **The points of the arc are free.** -/
theorem arc_free (hA : AllGen W) (h₁ : IsChar W 0 T θ₁) (h₂ : IsChar W 0 T θ₂) {x : ℝ} (hx : x ∈ Icc (θ₁ 0) (θ₂ 0)) :
    cis x ∉ radialTip W '' Icc 0 T ∧ ∃ N ∈ 𝓝 (cis x), N ∩ D ⊆ radialDomain W T := by
  have hW := hA.cont
  have hg := hA.gen0 T
  obtain ⟨ε, hε, Φ, hc, hΦ⟩ := fwd hW h₁ h₂
  have h0 : ∀ y ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε), y ∈ Ioo (W 0) (W 0 + 2 * π) := fun y hy => by
    obtain ⟨e, h⟩ := hΦ y hy
    have := (h 0 ⟨le_rfl, T.2⟩).2
    rw [e, Real.toNNReal_zero] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hinv : ∀ y ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε), radialInv W T (cis (Φ y T)) = cis y := fun y hy => by
    obtain ⟨e, h⟩ := hΦ y hy
    rw [h.inv_eq hW hg, e]
  have hcis : ∀ a ∈ Ioo (W 0) (W 0 + 2 * π), ∀ b ∈ Ioo (W 0) (W 0 + 2 * π), a < b → cis a ≠ cis b :=
    fun a ha b hb hab he => hab.ne (N28_1Fin.cis_injOn (α := a) (β := b) (by linarith [ha.1, hb.2]) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ he)
  have hmono : ∀ y ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε), ∀ z ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε), y < z → Φ y T < Φ z T := by
    intro y hy z hz hyz
    rcases lt_trichotomy (Φ y T) (Φ z T) with h | h | h
    · exact h
    · exact absurd ((hinv y hy).symm.trans ((congrArg (fun a => radialInv W T (cis a)) h).trans (hinv z hz))) (hcis y (h0 y hy) z (h0 z hz) hyz)
    · have := (hΦ z hz).2.sep (hΦ y hy).2 hW T.2 h
      rw [(hΦ z hz).1, (hΦ y hy).1] at this; linarith
  have ma : x - ε ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have mb : x + ε ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have mx : x ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have k1 := hmono _ ma _ mx (by linarith)
  have k2 := hmono _ mx _ mb (by linarith)
  let ρ := min (Φ x T - Φ (x - ε) T) (Φ (x + ε) T - Φ x T)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have key : ∀ y ∈ Ioo (Φ x T - ρ) (Φ x T + ρ), ∃ z ∈ Icc (θ₁ 0 - ε) (θ₂ 0 + ε), Φ z T = y := fun y hy => by
    obtain ⟨z, hz, e⟩ := intermediate_value_Icc (show x - ε ≤ x + ε by linarith) hc.continuousOn
      (show y ∈ Icc (Φ (x - ε) T) (Φ (x + ε) T) from ⟨by linarith [hy.1, min_le_left (Φ x T - Φ (x - ε) T) (Φ (x + ε) T - Φ x T)],
        by linarith [hy.2, min_le_right (Φ x T - Φ (x - ε) T) (Φ (x + ε) T - Φ x T)]⟩)
    exact ⟨z, ⟨ma.1.trans hz.1, hz.2.trans mb.2⟩, e⟩
  obtain ⟨-, N, hN, hND⟩ := disk_ext hW hg hρ (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := key y hy
      rw [hinv z hz]; exact N28_1Fin.cis_mem_circle _) (by
      intro y hy y' hy' he
      obtain ⟨z, hz, rfl⟩ := key y hy
      obtain ⟨z', hz', rfl⟩ := key y' hy'
      have he : cis z = cis z' := (hinv z hz).symm.trans (he.trans (hinv z' hz'))
      rcases lt_trichotomy z z' with h | h | h
      · exact absurd he (hcis z (h0 z hz) z' (h0 z' hz') h)
      · rw [h]
      · exact absurd he.symm (hcis z' (h0 z' hz') z (h0 z hz) h))
  rw [hinv x mx] at hN
  refine ⟨off_trace hA (fun he => ?_) hN hND, N, hN, hND⟩
  have h3 := h0 x mx
  exact h3.1.ne (N28_1Fin.cis_injOn (α := W 0) (β := x) (by linarith [h3.2]) ⟨le_rfl, h3.1.le⟩ ⟨h3.1.le, le_rfl⟩ he.symm)

/-- A force which stays inside the turn is a characteristic. -/
theorem force_char {P : Angle} (hP : ForceEq W P) (hin : ∀ t, P t ∈ Ioo 0 (2 * π)) (T : ℝ≥0) :
    IsChar W 0 T fun u => W u.toNNReal + P u.toNNReal := by
  have hcP : Continuous fun u : ℝ => P u.toNNReal := hP.cont.comp continuous_real_toNNReal
  have hcot : Continuous fun u : ℝ => Real.cot (P u.toNNReal / 2) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have hs : Real.sin (P u.toNNReal / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hin u.toNNReal).1]) (by linarith [(hin u.toNNReal).2])).ne'
    exact ContinuousAt.comp (f := fun u : ℝ => P u.toNNReal) (g := fun v => Real.cot (v / 2)) (GapContraction.hasDerivAt_cot_half hs).continuousAt hcP.continuousAt
  intro u hu
  refine ⟨?_, by rw [add_sub_cancel_left]; exact hin _⟩
  rw [add_sub_cancel_left]
  have h1 := (hasDerivWithinAt_integral_Icc (T := T) hcot.continuousOn hu).const_add (W 0 + P 0)
  refine h1.congr (fun v hv => ?_) ?_
  · have := hP.integral le_rfl hv.1
    rw [this, Real.toNNReal_zero]; ring
  · have := hP.integral le_rfl hu.1
    rw [this, Real.toNNReal_zero]; ring

end IGBlueprint.Lib.N72_0Fin.Loj
