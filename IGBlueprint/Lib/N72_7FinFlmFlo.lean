import IGBlueprint.Lib.N72_0FinJrf
import IGBlueprint.Lib.N64_7FinLab
import IGBlueprint.Lib.N38_3FinAlive

/-!
# Node 72.7, `MarkStep`: the flow of a point of the circle up to its last time

`char_of_free`: a free point has a characteristic. `char_unique`: only one. `under`: a real access between the mark and the characteristic has a real value.
`dies`: if the characteristic of `β` exists up to every time before `t`, not up to `t`, and does not come near the driver from above, then it comes near the driver from below.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Flk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.GapPath
open IGBlueprint.Lib.N64_7Fin (back_track real_ext value_at value_zero continuousOn_backim step_self)

variable {W X : Angle}

/-- **A free point of the circle has a characteristic.** -/
theorem char_of_free (hA : AllGen W) {s : ℝ≥0} {β : ℝ} (hβ : β - W 0 ∈ Ioo 0 (2 * π)) (hno : ∀ u ≤ s, radialTip W u ≠ cis β)
    (hcl : cis β ∈ closure (radialDomain W s)) : ∃ θ : ℝ → ℝ, θ 0 = β ∧ IsChar W 0 s θ := by
  have hp := Real.pi_pos
  obtain ⟨θ, h0, h1, h2⟩ := N38_3Fin.alive_of_closure hA hno hcl
  have hc : ContinuousOn (fun u => θ u - W u.toNNReal) (Icc 0 (s : ℝ)) :=
    (show ContinuousOn θ (Icc 0 (s : ℝ)) from fun u hu => (h1 u hu).continuousWithinAt).sub (cont_real hA.cont).continuousOn
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) s := ⟨le_rfl, s.2⟩
  have e0 : θ 0 - W (0 : ℝ).toNNReal = β - W 0 := by rw [h0, Real.toNNReal_zero]
  have a1 := gt_of_ne ordConnected_Icc hc m0 (c := 0) (by rw [e0]; exact hβ.1) fun u hu e => h2 u hu (by rw [e]; simp)
  have a2 := lt_of_ne ordConnected_Icc hc m0 (c := 2 * π) (by rw [e0]; exact hβ.2) fun u hu e => h2 u hu (by
    rw [e, show 2 * π / 2 = π by ring, Real.sin_pi])
  exact ⟨θ, h0, fun u hu => ⟨h1 u hu, a1 u hu, a2 u hu⟩⟩

theorem char_unique (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {θ η : ℝ → ℝ} (h : IsChar W 0 s θ) (h' : IsChar W 0 s η) (e : θ 0 = η 0) : θ s = η s := by
  rcases lt_trichotomy (θ s) (η s) with h1 | h1 | h1
  · have := h.sep h' hW hs h1; linarith
  · exact h1
  · have := h'.sep h hW hs h1; linarith

/-- **Accesses between the mark and a characteristic have real values.** -/
theorem under (hA : AllGen W) (hF : ForceEq W X) {t : ℝ≥0} {θ : ℝ → ℝ} (h : IsChar W 0 t θ) {y : ℝ} (h1 : W t + X t < y) (h2 : y < θ t) :
    ∃ b : ℝ, radialCoverInv W t y = b := by
  have hWc := cont_real hA.cont
  have hXc := cont_real hF.cont
  have hθc : ContinuousOn θ (Icc 0 (t : ℝ)) := fun u hu => (h u hu).1.continuousWithinAt
  have hp := continuousOn_backre hA t y (a := 0) (b := t) le_rfl
  have et := step_self hA t y
  obtain ⟨a, ha, a1, a2, a3⟩ := back_track (t := t) t.2 (J := fun u => (coverStep W u.toNNReal t y).im)
    (D := fun u => (coverStep W u.toNNReal t y).re - W u.toNNReal - X u.toNNReal) (N := fun u => θ u - (coverStep W u.toNNReal t y).re)
    (continuousOn_backim hA t y le_rfl) ((hp.sub hWc.continuousOn).sub hXc.continuousOn) (hθc.sub hp)
    (by simp only [Real.toNNReal_coe, et, Complex.ofReal_im]) (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; linarith)
    (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; linarith)
    (fun a ha g => gap_mono_right hA hF t y ha.1 ha.2 le_rfl (fun u hu => (g u hu).1) fun u hu =>
      ⟨by linarith [(g u hu).2.1], by linarith [(g u hu).2.2, (h u ⟨ha.1.trans hu.1, hu.2⟩).2.2]⟩)
    (fun a ha b1 b2 b3 => real_ext hA t y ha b1 ⟨by linarith [(hF.mem a.toNNReal).1], by linarith [(h a ⟨ha.1.le, ha.2⟩).2.2]⟩)
  have hv := value_at hA ha.2 a1
  rcases a3 with a3 | ⟨rfl, -⟩
  · have e1 : (coverStep W a.toNNReal t y).re = θ a := by linarith
    have hac : (a.toNNReal : ℝ) = a := Real.coe_toNNReal _ ha.1
    have h3 := (show IsChar W 0 a.toNNReal θ from by rw [hac]; exact h.mono le_rfl ha.2).inv_eq hA.cont (hA.gen0 _)
    rw [hac] at h3
    have h4 := (radialCoverInv_spec hA.cont (hA.gen0 a.toNNReal)).2.2.2.2.2.1 (θ a : ℂ) (by simp)
    rw [← N23_1Fin.cis_eq_exp, h3, N23_1Fin.cis_eq_exp] at h4
    obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq h4
    exact ⟨θ 0 + 2 * π * n, by rw [hv, e1, hn]; push_cast; rfl⟩
  · rw [Real.toNNReal_zero, value_zero hA] at hv
    exact ⟨_, hv⟩

/-- **A characteristic which ends at `t` comes near the driver.** -/
theorem dies (hW : Continuous W) {t : ℝ≥0} (ht : 0 < t) {β : ℝ} (h : ∀ s < t, ∃ θ : ℝ → ℝ, θ 0 = β ∧ IsChar W 0 s θ)
    (hn : ¬ ∃ θ : ℝ → ℝ, θ 0 = β ∧ IsChar W 0 t θ) {ε : ℝ} (hε : 0 < ε) {s₀ : ℝ≥0} (h0 : s₀ < t)
    (hlow : ∀ s, s₀ ≤ s → s < t → ∀ θ : ℝ → ℝ, θ 0 = β → IsChar W 0 s θ → ε ≤ θ s - W s) :
    ∃ s, s₀ ≤ s ∧ s < t ∧ ∃ θ : ℝ → ℝ, θ 0 = β ∧ IsChar W 0 s θ ∧ 2 * π - ε < θ s - W s := by
  by_contra! hno
  obtain ⟨η, e0, hη⟩ := h s₀ h0
  obtain ⟨δ, hδ, hr⟩ := N72_0Fin.Loj.char_room hW hη
  set k := min (min ε δ) 1 with hk
  have hk0 : 0 < k := lt_min (lt_min hε hδ) one_pos
  have hkε : k ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hkδ : k ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hkπ : k < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hroom : ∀ s < t, ∀ θ : ℝ → ℝ, θ 0 = β → IsChar W 0 s θ → ∀ u ∈ Icc (0 : ℝ) s, θ u - W u.toNNReal ∈ Icc k (2 * π - k) := fun s hs θ e1 hθ u hu => by
    have hc := hθ.mono le_rfl hu.2
    rcases le_total u s₀ with h1 | h1
    · rw [char_unique hW hu.1 hc (hη.mono le_rfl h1) (e1.trans e0.symm)]
      have := hr u ⟨hu.1, h1⟩
      exact ⟨hkδ.trans this.1, by linarith [this.2]⟩
    · have huc : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
      have h2 : s₀ ≤ u.toNNReal := NNReal.coe_le_coe.1 (by rw [huc]; exact h1)
      have h3 : u.toNNReal < t := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans_lt hs
      have hc' : IsChar W 0 u.toNNReal θ := by rw [huc]; exact hc
      have a1 := hlow _ h2 h3 θ e1 hc'
      have a2 := hno _ h2 h3 θ e1 hc'
      rw [huc] at a1 a2
      exact ⟨hkε.trans a1, by linarith⟩
  -- the solution of the cut equation is the characteristic
  let w : ℝ → ℝ := fun u => -(W u.toNNReal - W 0)
  have hw : Continuous w := ((cont_real hW).sub continuous_const).neg
  have hb : Admissible (gDrift 1 0 k) := WinDet.admissible_one hk0 hkπ
  let P : ℝ → ℝ := pathSol (gDrift 1 0 k) (β - W 0) w
  have hP : ContinuousOn P (Icc 0 (t : ℝ)) := continuousOn_pathSol hb hw t.2
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hPi : ∀ u ∈ Ico (0 : ℝ) t, P u ∈ Icc k (2 * π - k) := fun u hu => by
    have huc : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
    have h3 : u.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hu.1).2 hu.2
    obtain ⟨θ, e1, hθ⟩ := h _ h3
    have h4 := hroom _ h3 θ e1 hθ
    have hm : u ∈ Icc (0 : ℝ) u.toNNReal := ⟨hu.1, huc.ge⟩
    have h5 := N72_0Fin.Loj.char_sol hW hθ hk0 hkπ h4 u hm
    rw [e1] at h5
    show pathSol _ _ _ u ∈ _
    rw [← h5]; exact h4 u hm
  have hPt : P t ∈ Icc k (2 * π - k) := by
    have : (𝓝[Ico (0 : ℝ) t] (t : ℝ)).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht']; infer_instance
    exact isClosed_Icc.mem_of_tendsto ((hP t ⟨ht'.le, le_rfl⟩).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)) (eventually_mem_nhdsWithin.mono hPi)
  have hPa : ∀ u ∈ Icc (0 : ℝ) t, P u ∈ Icc k (2 * π - k) := fun u hu => by
    rcases hu.2.eq_or_lt with e | e
    · rw [e]; exact hPt
    · exact hPi u ⟨hu.1, e⟩
  refine hn ⟨fun u => P u + W u.toNNReal, ?_, fun u hu => ?_⟩
  · show uncSol _ (β - W 0) w 0 + w 0 + W (0 : ℝ).toNNReal = β
    rw [uncSol_zero hb hw]; simp [w]
  · have hm := hPa u hu
    have hr : P u + W u.toNNReal - W u.toNNReal = P u := add_sub_cancel_right _ _
    refine ⟨?_, by rw [hr]; exact ⟨hk0.trans_le hm.1, by linarith [hm.2]⟩⟩
    have h1 := (uncSol_hasDerivWithinAt (x := β - W 0) hb hw t.2 u hu).add_const (W 0)
    have e1 : (fun v => uncSol (gDrift 1 0 k) (β - W 0) w v + W 0) = fun v => P v + W v.toNNReal := by
      funext v; show _ = uncSol _ (β - W 0) w v + -(W v.toNNReal - W 0) + W v.toNNReal; ring
    rw [e1] at h1
    refine h1.congr_deriv ?_
    rw [hr, show gDrift 1 0 k (pathSol (gDrift 1 0 k) (β - W 0) w u) = _ from gDrift_of_mem hm]; ring

end IGBlueprint.Lib.N72_7Fin.Flk
