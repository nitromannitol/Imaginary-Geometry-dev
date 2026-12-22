import IGBlueprint.Lib.N34_4SlotStop
import IGBlueprint.Lib.N27_4_RecordEnd

/-!
# Node 34.4: the held cut and the word at the landing of a slot

The observed arc of the first line is used only up to a time beyond the landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

/-- Returns close to a contact land on the receiver at times close to the contact. -/
theorem near_receiver_lt {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ}
    {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ} (h : PocketCut σ Q P f a b X φ s₁ t₀)
    {s u m : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo t₀ 1) (he : a s = b u) (hsm : s < m) :
    ∀ᶠ r in 𝓝[<] (φ u), (Q.η r).im = 0 → ∃ v ∈ Ioo (0 : ℝ) 1, v < m ∧ P (Q.η r) = f (a v) := by
  obtain ⟨hs', hx⟩ := h.at_contact hs hu he
  obtain ⟨l, hsl, hls⟩ := exists_between hs'.1
  obtain ⟨d, hsd, hd⟩ := exists_between (lt_min hs'.2 hsm)
  have hd1 : d < 1 := hd.trans_le (min_le_left _ _)
  have hdm : d < m := hd.trans_le (min_le_right _ _)
  have hld : l ≤ d := (hls.trans hsd).le
  have hsub : Icc l d ⊆ Ioo s₁ 1 := fun _ hv => ⟨hsl.trans_le hv.1, hv.2.trans_lt hd1⟩
  have hl' := h.X_mono (hsub (left_mem_Icc.2 hld)) hs' hls
  have hd' := h.X_mono hs' (hsub (right_mem_Icc.2 hld)) hsd
  change σ * X l < σ * X s at hl'
  change σ * X s < σ * X d at hd'
  rw [hx] at hl' hd'
  have hc : Continuous (fun r => σ * (Q.η r).re) :=
    continuous_const.mul (Complex.continuous_re.comp (N2_5.continuous_eta_of_generated h.gen))
  have ht : Tendsto (fun r => σ * (Q.η r).re) (𝓝[<] (φ u)) (𝓝 (σ * (Q.η (φ u)).re)) :=
    hc.continuousAt.continuousWithinAt
  filter_upwards [ht (Ioo_mem_nhds hl' hd')] with r hr
  intro hi
  obtain ⟨v, hv, hvx⟩ := intermediate_value_Icc hld
    (show ContinuousOn (fun v => σ * X v) (Icc l d) from continuousOn_const.mul (h.X_cont.mono hsub))
    (show σ * (Q.η r).re ∈ Icc (σ * X l) (σ * X d) from ⟨hr.1.le, hr.2.le⟩)
  have hn : σ ≠ 0 := by rcases h.sign with hσ | hσ <;> rw [hσ] <;> norm_num
  have hxr : X v = (Q.η r).re := mul_left_cancel₀ hn hvx
  have hvr : (X v : ℂ) = Q.η r := Complex.ext (by simp [hxr]) (by simp [hi])
  exact ⟨v, ⟨h.s_nonneg.trans_lt (hsub hv).1, (hsub hv).2⟩, hv.2.trans_lt hdm,
    by rw [h.X_eq v (hsub hv), hvr]⟩

/-- The held cut when the incoming curve avoids the receiver only up to a time beyond the
landing. -/
theorem heldCut_lt {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ}
    {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ} (h : PocketCut σ Q P f a b X φ s₁ t₀)
    {K S : Set ℂ} (hbank : ∀ x : ℝ, 1 < σ * x → P x ∈ S) (hK : IsCompact K) (hKH : K ⊆ H)
    (hpast : ∀ u ∈ Ioc (0 : ℝ) t₀, b u ∉ K) {s₀ t₁ m : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Ioo t₀ 1) (hsm : s₀ < m) (hland : a s₀ = b t₁) (hmem : b t₁ ∈ K)
    (hgap : ∃ t ∈ Ico t₀ t₁, ∀ u ∈ Ioo t t₁, ∀ v ∈ Ioo (0 : ℝ) 1, v < m → a v ≠ b u) :
    HeldCut σ Q P f K S a b X φ s₀ t₀ t₁ := by
  have hs := h.s_mem hs₀ ht₁ hland
  have hsub : Ico s₀ 1 ⊆ Ioo s₁ 1 := fun u hu => ⟨hs.1.trans_le hu.1, hu.2⟩
  refine
    { sign := h.sign, gen := h.gen, cont := h.cont, zero := h.zero, life := h.life
      simple := h.simple, hits := h.hits, P_cont := h.P_cont, P_open := h.P_open, P_inj := h.P_inj
      P_off := ?_, P_bank := hbank, P_real := h.P_real, P_proper := h.P_proper, K_cpt := hK
      K_sub := hKH, f_cont := h.f_cont, f_inj := h.f_inj, s_mem := hs₀, a_H := h.a_H
      a_cont := h.a_cont, X_cont := h.X_cont.mono hsub, X_mono := h.X_mono.mono hsub
      X_eq := fun u hu => h.X_eq u (hsub hu), t_mem := ⟨h.t_mem.1, ht₁.1, ht₁.2⟩, b_H := h.b_H
      b_cont := h.b_cont, φ_mono := h.φ_mono, φ_cont := h.φ_cont, φ_zero := h.φ_zero
      φ_eq := h.φ_eq, b_past := h.b_past, land := hland, land_mem := hmem
      land_real := h.im_eq_zero hs₀ ht₁ hland, land_gap := ?_ }
  · rintro x hx ⟨y, hy, he⟩
    obtain ⟨u, hu, rfl⟩ := h.P_past x hx y (hKH hy) he.symm
    exact hpast u hu hy
  · obtain ⟨t, ht, hfree⟩ := hgap
    have ht1 : t₁ ∈ Ico t₀ 1 := ⟨ht₁.1.le, ht₁.2⟩
    have htI : t ∈ Ico t₀ 1 := ⟨ht.1, ht.2.trans ht₁.2⟩
    obtain ⟨l, hl, hclose⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (h.φ_pos ht₁)).1
      (near_receiver_lt h hs₀ ht₁ hland hsm)
    refine ⟨max (φ t) l, max_lt (h.φ_mono htI ht1 ht.2) hl, fun r hr him => ?_⟩
    obtain ⟨hsr, hlr⟩ := max_lt_iff.mp hr.1
    have hnear : ∃ v ∈ Ioo (0 : ℝ) 1, v < m ∧ P (Q.η r) = f (a v) := hclose ⟨hlr, hr.2⟩ him
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc ht.2.le
      (h.φ_cont.mono fun u hu => ⟨ht.1.trans hu.1, hu.2.trans_lt ht₁.2⟩) ⟨hsr.le, hr.2.le⟩
    have hu1 : t < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact lt_irrefl _ hsr)
    have hu2 : u < t₁ := lt_of_le_of_ne hu.2 (by rintro rfl; exact lt_irrefl _ hr.2)
    obtain ⟨v, hv, hvm, hev⟩ := hnear
    have hu' : u ∈ Ioo t₀ 1 := ⟨ht.1.trans_lt hu1, hu2.trans ht₁.2⟩
    exact hfree u ⟨hu1, hu2⟩ v hv hvm (h.f_inj (h.a_H v hv)
      (h.b_H u ⟨h.t_mem.1.trans_lt hu'.1, hu'.2⟩) (hev.symm.trans (h.φ_eq u hu').symm))

/-- The held cut of a slot: the landing is in the box, the incoming curve avoids the box up to the
cut and the observed receiver from a time before the landing on. -/
theorem slot_held {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ}
    {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ} (h : PocketCut σ Q P f a b X φ s₁ t₀)
    {M S : Set ℂ} (hbank : ∀ x : ℝ, 1 < σ * x → P x ∈ S) (hM : IsCompact M) (hMH : M ⊆ H)
    (hpast : ∀ u ∈ Ioc (0 : ℝ) t₀, b u ∉ M) {s₀ t₁ m q : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (h0t : 0 < t₁) (ht₁ : t₁ < 1) (hsm : s₀ < m) (hq : q < t₁) (hland : a s₀ = b t₁)
    (hmem : b t₁ ∈ M) (hgap : ∀ u ∈ Ico q t₁, b u ∉ a '' Icc 0 m) :
    HeldCut σ Q P f M S a b X φ s₀ t₀ t₁ := by
  have ht₀ : t₀ < t₁ := by
    by_contra hle
    exact hpast _ ⟨h0t, not_lt.1 hle⟩ hmem
  refine heldCut_lt h hbank hM hMH hpast hs₀ ⟨ht₀, ht₁⟩ hsm hland hmem
    ⟨max t₀ q, ⟨le_max_left _ _, max_lt ht₀ hq⟩, fun u hu v hv hvm he => ?_⟩
  exact hgap u ⟨((le_max_right _ _).trans_lt hu.1).le, hu.2⟩ ⟨v, ⟨hv.1.le, hvm.le⟩, he⟩

/-- At the landing of a held cut the stage records the landing and rewords to the origin. -/
theorem slot_landing {k d : ℝ} {e : Side} {Q : Stage} {B : ℝ≥0 → ℝ} {P f : ℂ → ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {K S : Set ℂ} {s₀ t₀ t₁ : ℝ}
    (hH : HeldCut e.opp.sign Q P f K S a b X φ s₀ t₀ t₁)
    (hQ : IsIntegratedSLEPath k (Word.one e.opp e.opp.sign (d / lam k - 2)).xL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).xR
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρR Q.W
      (fun i => Q.toDrive.left (Word.one e.opp e.opp.sign (d / lam k - 2)) i)
      (fun i => Q.toDrive.right (Word.one e.opp e.opp.sign (d / lam k - 2)) i) B Q.life) :
    Q.landingEnd (Word.one e.opp e.opp.sign (d / lam k - 2)) e.opp (d / lam k - 2) (φ t₁) ∧
    Q.reword (Word.one e.opp e.opp.sign (d / lam k - 2)) (φ t₁) =
      Word.one e.opp 0 (d / lam k - 2) := by
  have hτlife : (φ t₁ : ℝ≥0∞) < Q.life := by rw [hH.life]; exact ENNReal.coe_lt_top
  obtain ⟨s, hrec⟩ := hH.simple.2.1 (φ t₁) hH.τ_pos hτlife hH.land_real
  have htip : 1 < e.opp.sign * (Q.η (φ t₁)).re := hH.tip_gt
  have hs : s = e.opp := by
    have h1 : 0 < s.sign * (Q.η (φ t₁)).re := hrec.2.1
    revert h1 htip
    cases s <;> cases e <;> simp [Side.sign, Side.opp] <;> intros <;> linarith
  rw [hs] at hrec
  have hσ : e.opp.sign * e.opp.sign = 1 := N6_6.sign_mul_self e.opp
  have habs : |e.opp.sign| = 1 := by cases e <;> simp [Side.sign, Side.opp]
  have hre : 1 ≤ |(Q.η (φ t₁)).re| := by
    have h1 : |e.opp.sign * (Q.η (φ t₁)).re| = |(Q.η (φ t₁)).re| := by rw [abs_mul, habs, one_mul]
    rw [← h1]
    exact (htip.trans_le (le_abs_self _)).le
  refine ⟨⟨hτlife, hrec, ?_, N27_4.word_one_cum_abs hre, hH.land_gap⟩, ?_⟩
  · intro hm
    rcases N27_4.word_one_mem_marks.1 hm with h0 | h0
    · rw [h0, mul_zero] at htip; linarith
    · rw [h0, hσ] at htip; exact lt_irrefl _ htip
  · exact N27_4.reword_word_one_shifted_eq_origin (k := k) hH.gen hQ hτlife hrec
      (by rw [hσ]; exact htip.le)

end IGBlueprint.Lib.N34_4
