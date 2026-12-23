import IGBlueprint.Lib.N72_7FinKfbOne
import IGBlueprint.Lib.N72_7FinKfbMrk
import IGBlueprint.Lib.N72_7FinKfbGap

/-!
# Node 72.7, `FlankB`: the foot is not visited after its copy

At the first visit `t₁` of `1 + q` the foot was visited only once (`once_before`). So `1 + q` has only one access at `t₁`, the tip (`one_acc`): each copy of the past off `1 + q` is
connected to a real point outside the pocket. A later visit of the foot would be a return to the tip of the time `t₁`, against `RetL`: at `t₁` the gap is `0` (`gap_close`) and no point of the circle is free (`Flo.window`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Kfb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverInv_step tip_step traceSet_disjoint continuous_coverTip)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_bij)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_real)
open IGBlueprint.Lib.N72_7Fin.Flk (Free New pocket tip_cv cv_of_tip em_val)
open IGBlueprint.Lib.RadSew (shiftW)

variable {r : Radial} {q : ℝ}

theorem rg_of (h : Nib r) : Flo.Rg r := ⟨h.gen, force h, gap_zero h⟩

/-- **The only access of `1 + q` at its first visit.** -/
theorem one_acc (h : Nib r) (hB : Bfo r q) {t t₁ : ℝ≥0} (htt : t < t₁) (ht₁ : cv r t₁ = ((1 + q : ℝ) : ℂ)) (h1 : ∀ s < t₁, cv r s ≠ ((1 + q : ℝ) : ℂ))
    (h2 : ∀ s ≤ t₁, cv r s = q → s = t) (ht0 : 0 < t) {a b : ℝ} (hab : a < b) (ha : em r.W t₁ a = ((r.W 0 + 2 * π * (1 + q) : ℝ) : ℂ))
    (hb : em r.W t₁ b = ((r.W 0 + 2 * π * (1 + q) : ℝ) : ℂ)) : False := by
  have hA := h.gen
  have hq := hB.foot
  obtain ⟨G, hGo, hGb, hGH, hfr, hin⟩ := pocket hA hab (ha.trans hb.symm)
  rw [ha] at hfr
  have hreal : ∀ x : ℝ, (r.W 0 + 2 * π * (x + 0 : ℂ) : ℂ) ∉ G := fun x hx => by
    have := hGH _ hx
    rw [show (r.W 0 + 2 * π * (x + 0 : ℂ) : ℂ) = ((r.W 0 + 2 * π * x : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im] at this
    exact lt_irrefl _ this
  have hcop : ∀ (u : ℝ≥0) (m : ℤ), radialCoverTip r.W u + 2 * π * m = r.W 0 + 2 * π * (cv r u + m) := fun u m => by rw [tip_cv]; ring
  have hr : ∀ (u : ℝ≥0) (y : ℝ) (m : ℤ), cv r u = y → radialCoverTip r.W u + 2 * π * m ∉ G := fun u y m hu => by
    rw [hcop, hu, show ((y : ℂ) + m) = ((y + m : ℝ) : ℂ) + 0 by push_cast; ring]; exact hreal _
  have hz : cv r 0 = ((0 : ℝ) : ℂ) := by
    unfold cv; rw [radialCoverTip_zero hA.cont (hA.gen0 0)]; simp
  -- a copy on the edge of the pocket is the foot or its copy
  have hedge : ∀ u ≤ t₁, ∀ m : ℤ, radialCoverTip r.W u + 2 * π * m ∈ frontier G → (m = 0 ∧ u = t₁) ∨ (m = 1 ∧ u = t) := fun u hu m hf => by
    rcases hfr _ hf with e | e
    · have h3 : cv r u = (q : ℂ) + ((1 - m : ℤ) : ℂ) := by
        rw [hcop] at e
        refine mul_left_cancel₀ (show (2 * π : ℂ) ≠ 0 by simp [Real.pi_ne_zero]) ?_
        push_cast at e ⊢; linear_combination e
      rcases hB.copy le_rfl hq.2 h3 with h4 | ⟨h4, -⟩
      · refine Or.inr ⟨by omega, h2 u hu ?_⟩
        rw [h3, h4]; simp
      · refine Or.inl ⟨by omega, ?_⟩
        by_contra hne
        exact h1 u (lt_of_le_of_ne hu hne) (by rw [h3, h4]; push_cast; ring)
    · exact (tip_nmem h hu m e).elim
  have hcc : ∀ m : ℤ, Continuous fun u => radialCoverTip r.W u + 2 * π * m := fun m => (continuous_coverTip hA).add continuous_const
  -- a connected piece of a copy off the edge with a real point is off the pocket
  have hpc : ∀ (m : ℤ) (S : Set ℝ≥0), IsPreconnected S → (∀ u ∈ S, radialCoverTip r.W u + 2 * π * m ∉ frontier G) → ∀ u₀ ∈ S, radialCoverTip r.W u₀ + 2 * π * m ∉ G →
      ∀ u ∈ S, radialCoverTip r.W u + 2 * π * m ∉ G := fun m S hS hf u₀ hu₀ h0 u hu hG => by
    obtain ⟨_, ⟨w, hw, rfl⟩, hwf⟩ := N21_3.inter_frontier_nonempty_of_isPreconnected (hS.image _ (hcc m).continuousOn) ⟨u, hu, rfl⟩ hG ⟨u₀, hu₀, rfl⟩ h0
    exact hf w hw hwf
  have hoff : ∀ (m : ℤ) (u : ℝ≥0), u ≤ t₁ → radialCoverTip r.W u + 2 * π * m ∉ G := fun m u hu => by
    have h0 := hr 0 0 m hz
    rcases eq_or_ne u t₁ with rfl | hne
    · exact hr u _ m ht₁
    have hu' : u < t₁ := lt_of_le_of_ne hu hne
    by_cases hm : m = 1
    · subst hm
      rcases lt_trichotomy u t with h3 | rfl | h3
      · refine hpc 1 (Iio t) isPreconnected_Iio (fun w hw hf => ?_) 0 ht0 h0 u h3
        have hw : w < t := hw
        rcases hedge w (hw.trans htt).le 1 hf with ⟨h4, -⟩ | ⟨-, h4⟩
        · exact one_ne_zero h4
        · exact hw.ne h4
      · obtain ⟨t₀, h4, -⟩ := hB.first
        by_cases h5 : cv r u = q
        · exact hr u q 1 h5
        · refine hpc 1 (Icc 0 t₁) isPreconnected_Icc (fun w hw hf => ?_) 0 ⟨le_rfl, bot_le⟩ h0 u ⟨bot_le, hu⟩
          rcases hedge w hw.2 1 hf with ⟨h6, -⟩ | ⟨-, h6⟩
          · exact one_ne_zero h6
          · subst h6
            rcases hfr _ hf with e | e
            · refine h5 ?_
              rw [hcop] at e
              refine mul_left_cancel₀ (show (2 * π : ℂ) ≠ 0 by simp [Real.pi_ne_zero]) ?_
              push_cast at e ⊢; linear_combination e
            · exact tip_nmem h hu 1 e
      · refine hpc 1 (Ioc t t₁) isPreconnected_Ioc (fun w hw hf => ?_) t₁ ⟨htt, le_rfl⟩ (hr t₁ _ 1 ht₁) u ⟨h3, hu⟩
        rcases hedge w hw.2 1 hf with ⟨h4, -⟩ | ⟨-, h4⟩
        · exact one_ne_zero h4
        · exact hw.1.ne' h4
    · refine hpc m (Iio t₁) isPreconnected_Iio (fun w hw hf => ?_) 0 (ht0.trans htt) h0 u hu'
      have hw : w < t₁ := hw
      rcases hedge w hw.le m hf with ⟨-, h4⟩ | ⟨h4, -⟩
      · exact hw.ne h4
      · exact hm h4
  -- so the values between the two accesses are constant
  refine QuantumZipper.CA.Car.not_forall_eq_const_Ioo (em_diff (T := t₁) hA) (em_bij hA).injOn (fun _ _ => rfl) (em_cont hA) hab (((r.W 0 + 2 * π * (1 + q) : ℝ)) : ℂ) fun τ hτ => ?_
  have k1 := N23_1Fin.real_mem_liftSet hA.cont (hA.gen0 t₁) hA.tip0.continuousOn (r.W t₁ + 2 * π * τ)
  rw [← em_val] at k1
  have k2 : em r.W t₁ τ ∉ G := by
    rcases k1 with k1 | ⟨s, hs, e⟩
    · intro h3; have := hGH _ h3; rw [N23_1Fin.exp_mem_circle_iff.1 k1] at this; exact lt_irrefl _ this
    · rw [← radialCoverTip_exp hA.cont (hA.gen0 s)] at e
      obtain ⟨m, hm⟩ := N23_1.deck_eq_of_cover_exp_eq e.symm
      rw [hm]; exact hoff m s hs.2
  rcases hfr _ ⟨hin τ hτ, by rwa [hGo.interior_eq]⟩ with e | e
  · exact e
  · exact (traceSet_disjoint (hA.gen0 t₁) k1 e).elim

/-- When the foot and its copy are visited, no point of the circle is free. -/
theorem none_free (hA : AllGen r.W) {t t₁ : ℝ≥0} (htt : t ≤ t₁) (ht : cv r t = q) (ht₁ : cv r t₁ = ((1 + q : ℝ) : ℂ)) (φ : ℝ) : ¬ Free r t₁ φ := fun hf => by
  -- the copy of `φ` in `[-1, 0)`
  set n : ℤ := ⌊φ⌋ with hn
  set ψ : ℝ := φ - n - 1 with hψ
  have h1 := Int.floor_le φ
  have h2 := Int.lt_floor_add_one φ
  have e : cis (r.W 0 + 2 * π * ψ) = cis (r.W 0 + 2 * π * φ) := by
    rw [← Flo.cis_turn (r.W 0 + 2 * π * ψ) (n + 1)]; congr 1; rw [hψ]; push_cast; ring
  have hfψ : Free r t₁ ψ := by unfold Free at hf ⊢; rw [e]; exact hf
  have h3 : ψ ∈ Ico (-1 : ℝ) 0 := ⟨by rw [hψ]; linarith, by rw [hψ]; linarith⟩
  rcases h3.1.eq_or_lt with h4 | h4
  · refine hfψ.2 ⟨0, ⟨le_rfl, bot_le⟩, ?_⟩
    have h5 : cv r 0 = ((0 : ℝ) : ℂ) := by
      unfold cv; rw [radialCoverTip_zero hA.cont (hA.gen0 0)]; simp
    have h6 := tip_cis hA h5
    show r.tip 0 = _
    rw [h6, ← h4, ← Flo.cis_turn (r.W 0 + 2 * π * -1) 1]; congr 1; push_cast; ring
  · have h5 := Flo.window hA ⟨h4, h3.2⟩ hfψ htt ht
    have h6 := Flo.window hA ⟨h4, h3.2⟩ hfψ le_rfl ht₁
    linarith [h5.1, h6.2]

/-- **The foot is visited once.** -/
theorem once_all (h : Nib r) (hB : Bfo r q) (hC : CutL r) (hL : LeftL r) (hR : RetL r) {t t' : ℝ≥0} (hN : New r t q) (hI : InjOn (em r.W t) {z | 0 ≤ z.im}) (hg : r.oneGap t < 2 * π)
    (htt : t < t') : cv r t' ≠ q := fun ht' => by
  have hp := Real.pi_pos
  have hA := h.gen
  have hq := hB.foot
  have hcv : Continuous (cv r) := ((continuous_coverTip hA).sub continuous_const).div_const _
  have hG := rg_of h
  by_cases hno : ∀ s ≤ t', cv r s ≠ ((1 + q : ℝ) : ℂ)
  · exact once_before hG hB hC hL htt hN.2.1 ht' hno
  push Not at hno
  obtain ⟨s₀, hs₀, es₀⟩ := hno
  -- the first visit of the copy
  set E : Set ℝ≥0 := {s | cv r s = ((1 + q : ℝ) : ℂ)} with hE
  have hEc : IsClosed E := isClosed_eq hcv continuous_const
  obtain ⟨t₁, ht₁, hm, hts⟩ : ∃ t₁, cv r t₁ = ((1 + q : ℝ) : ℂ) ∧ (∀ s < t₁, cv r s ≠ ((1 + q : ℝ) : ℂ)) ∧ t₁ ≤ s₀ :=
    ⟨sInf E, hEc.csInf_mem ⟨s₀, es₀⟩ (OrderBot.bddBelow E), fun s hs e => notMem_of_lt_csInf hs (OrderBot.bddBelow E) e, csInf_le (OrderBot.bddBelow E) es₀⟩
  have h1 : t < t₁ := by
    by_contra! hlt
    exact hB.before hN t₁ hlt ht₁
  have h2 : t₁ < t' := lt_of_le_of_ne (hts.trans hs₀) fun e => by
    rw [e, ht'] at ht₁
    have : q = 1 + q := by exact_mod_cast ht₁
    linarith
  have ht0 : 0 < t := pos_iff_ne_zero.2 fun e => by
    have h3 := hN.2.1
    rw [e] at h3; unfold cv at h3
    rw [radialCoverTip_zero hA.cont (hA.gen0 0), sub_self, zero_div] at h3
    exact hq.2.ne' (by exact_mod_cast h3)
  have h3 : ∀ s ≤ t₁, cv r s = q → s = t := fun s hs e => by
    rcases lt_trichotomy s t with h4 | h4 | h4
    · exact absurd (hN.2.2 s h4 q e) (lt_irrefl _)
    · exact h4
    · refine (once_before hG hB hC hL h4 hN.2.1 e fun u hu e' => ?_).elim
      rcases (hu.trans hs).eq_or_lt with h5 | h5
      · have : s = t₁ := le_antisymm hs (h5 ▸ hu)
        rw [this, ht₁] at e
        have : 1 + q = q := by exact_mod_cast e
        linarith
      · exact hm u h5 e'
  -- the access of the foot at the time `t₁`
  have hv : radialCoverInv r.W t' (r.W t') = ((r.W 0 + 2 * π * q : ℝ) : ℂ) := by
    show radialCoverTip r.W t' = _
    rw [tip_cv, ht']; push_cast; rfl
  obtain ⟨b1, b2⟩ := back_real hA hv h2.le
  set b := (coverStep r.W t₁ t' (r.W t')).re with hb
  have b3 : radialCoverInv r.W t₁ ((b + 2 * π : ℝ) : ℂ) = ((r.W 0 + 2 * π * (1 + q) : ℝ) : ℂ) := by
    have := Flo.deck hA t₁ b 1
    rw [show b + 2 * π = b + 2 * π * ((1 : ℤ) : ℝ) by simp, this, b2]; push_cast; ring
  have b4 : radialCoverInv r.W t₁ (r.W t₁) = ((r.W 0 + 2 * π * (1 + q) : ℝ) : ℂ) := by
    show radialCoverTip r.W t₁ = _
    rw [tip_cv, ht₁]; push_cast; rfl
  have b5 : b + 2 * π = r.W t₁ := by
    set x := (b + 2 * π - r.W t₁) / (2 * π) with hx
    have ex : em r.W t₁ x = ((r.W 0 + 2 * π * (1 + q) : ℝ) : ℂ) := by
      rw [em_val, show r.W t₁ + 2 * π * x = b + 2 * π by rw [hx]; field_simp; ring, b3]
    have e0 : em r.W t₁ ((0 : ℝ) : ℂ) = ((r.W 0 + 2 * π * (1 + q) : ℝ) : ℂ) := by rw [em_val, mul_zero, add_zero, b4]
    rcases lt_trichotomy x 0 with h4 | h4 | h4
    · exact (one_acc h hB h1 ht₁ hm h3 ht0 h4 ex e0).elim
    · rw [hx, div_eq_zero_iff] at h4
      rcases h4 with h4 | h4 <;> linarith
    · exact (one_acc h hB h1 ht₁ hm h3 ht0 h4 e0 ex).elim
  -- so the path comes back
  refine hR t₁ (none_free hA h1.le hN.2.1 ht₁) (fun s hs => ?_) ?_ (t' - t₁) (tsub_pos_of_lt h2) ?_
  · obtain ⟨c, -, h5, h6⟩ := gap_left hA hB (σ := s) fun u hu => hm u (hu.trans_lt hs)
    exact ⟨c, h6 c ⟨le_rfl, h5⟩⟩
  · refine gap_close hG h1 hN.2.1 ht₁ (fun u hu n e => ?_) hI hg
    rcases hB.copy le_rfl hq.2 e with h7 | ⟨h7, -⟩
    · exact hu.1.ne' (h3 u hu.2.le (by rw [e, h7]; simp))
    · exact hm u hu.2 (by rw [e, h7]; push_cast; ring)
  · have hA' : AllGen (shiftW r.W t₁) := N28_1Fin.allGen_shift hA t₁
    rw [← radialCoverTip_exp hA'.cont (hA'.gen0 _), tip_step t₁ t' h2.le, b1, show b = r.W t₁ - 2 * π by linarith, ← N23_1Fin.cis_eq_exp]
    have := Flo.cis_turn (r.W t₁) (-1)
    rwa [show r.W t₁ + 2 * π * ((-1 : ℤ) : ℝ) = r.W t₁ - 2 * π by push_cast; ring] at this

end IGBlueprint.Lib.N72_7Fin.Kfb
