import IGBlueprint.Lib.N10_6FinDet

/-!
# Node 10.6, part A: a path without a balanced scale

`Good W b ε H L t`: at time `t` the width `G` of the images of `±b` lies in `(H, L)` and both gaps
to the driver exceed `ε G`. If this never happens, one of the two gaps stays below `ε G` from the
last time `G = H` to the first time `G = L` (`split`), and then the noise is at least `3 √(κ t)`
in absolute value, with a constant sign, at every time from `H^2` on in this window, and at least
a multiple of `L` at its end (`path_bad`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6Fin

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- The image of `b`. -/
def Pb (W : ℝ → ℝ) (b t : ℝ) : ℝ := rightImg W b t

/-- Minus the image of `-b`. -/
def Qb (W : ℝ → ℝ) (b t : ℝ) : ℝ := rightImg (fun s => -W s) b t

/-- The width of the two extreme images. -/
def Gb (W : ℝ → ℝ) (b t : ℝ) : ℝ := Pb W b t + Qb W b t

/-- A balanced scale between `H` and `L`. -/
def Good (W : ℝ → ℝ) (b ε H L t : ℝ) : Prop :=
  H < Gb W b t ∧ Gb W b t < L ∧ ε * Gb W b t < Pb W b t - W t ∧ ε * Gb W b t < Qb W b t + W t

variable {W : ℝ → ℝ} {b ε H L : ℝ}

theorem contG (hW : Continuous W) (b : ℝ) : ContinuousOn (Gb W b) (Ici 0) :=
  (continuousOn_rightImg hW b).add (continuousOn_rightImg hW.neg b)

theorem monoG (hW : Continuous W) (b : ℝ) : MonotoneOn (Gb W b) (Ici 0) := fun _ hs _ _ hst =>
  add_le_add (rightImg_mono_time hW b hs hst) (rightImg_mono_time hW.neg b hs hst)

theorem Gb_zero (hW : Continuous W) (h0 : W 0 = 0) (hb : 0 ≤ b) : Gb W b 0 = 2 * b := by
  unfold Gb Pb Qb
  rw [rightImg_zero hW h0 hb, rightImg_zero (w := fun s => -W s) hW.neg (by simp [h0]) hb]
  ring

theorem Gb_ge (hW : Continuous W) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) : 4 * Real.sqrt t ≤ Gb W b t :=
  rightImg_add_rightImg_neg_ge hW b b ht

/-- **One gap stays small over the whole range of widths** if no scale is balanced. -/
theorem split (hW : Continuous W) (h0 : W 0 = 0) (hb : 0 < b) (hH : 2 * b < H) (hL : H < L)
    (hε : ε < 1 / 2) (hno : ∀ t, 0 < t → ¬ Good W b ε H L t) :
    ∃ s₀ T : ℝ, 0 < s₀ ∧ 16 * s₀ ≤ H ^ 2 ∧ s₀ ≤ T ∧ Gb W b s₀ = H ∧ Gb W b T = L ∧
      ((∀ u ∈ Icc s₀ T, Pb W b u - W u ≤ ε * Gb W b u) ∨
        ∀ u ∈ Icc s₀ T, Qb W b u + W u ≤ ε * Gb W b u) := by
  have hc := contG hW b
  have hm := monoG hW b
  have hG0 := Gb_zero hW h0 hb.le
  have hH0 : 0 < H := by linarith
  set T₁ : ℝ := (L / 4) ^ 2 with hT₁
  have hT₁0 : 0 ≤ T₁ := sq_nonneg _
  have hGT₁ : L ≤ Gb W b T₁ := by
    have := Gb_ge hW b hT₁0
    rw [hT₁, Real.sqrt_sq (by linarith)] at this
    linarith
  have hcI : ContinuousOn (Gb W b) (Icc 0 T₁) := hc.mono fun x hx => hx.1
  obtain ⟨s₀, hs₀, hs₀m⟩ := (isCompact_Icc.of_isClosed_subset
    (hcI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left).exists_isGreatest
    (s := Icc 0 T₁ ∩ Gb W b ⁻¹' Iic H) ⟨0, ⟨le_rfl, hT₁0⟩, by
      show Gb W b 0 ≤ H; rw [hG0]; exact hH.le⟩
  obtain ⟨T, hT, hTm⟩ := (isCompact_Icc.of_isClosed_subset
    (hcI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left).exists_isLeast
    (s := Icc 0 T₁ ∩ Gb W b ⁻¹' Ici L) ⟨T₁, ⟨hT₁0, le_rfl⟩, hGT₁⟩
  have hs₀H : Gb W b s₀ ≤ H := hs₀.2
  have hTL : L ≤ Gb W b T := hT.2
  have hlt : s₀ < T := by
    by_contra h
    have := hm (show (0 : ℝ) ≤ T from hT.1.1) (show (0 : ℝ) ≤ s₀ from hs₀.1.1) (not_lt.1 h)
    linarith
  have hcs : ContinuousOn (Gb W b) (Icc s₀ T) := hc.mono fun x hx => hs₀.1.1.trans hx.1
  have e1 : Gb W b s₀ = H := by
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hlt.le hcs ⟨hs₀H, by linarith⟩
    have : u ≤ s₀ := hs₀m ⟨⟨hs₀.1.1.trans hu.1, hu.2.trans hT.1.2⟩, hue.le⟩
    rw [← le_antisymm this hu.1, hue]
  have e2 : Gb W b T = L := by
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hlt.le hcs ⟨by linarith, hTL⟩
    have : T ≤ u := hTm ⟨⟨hs₀.1.1.trans hu.1, hu.2.trans hT.1.2⟩, hue.ge⟩
    rw [le_antisymm this hu.2, hue]
  have hs0 : 0 < s₀ := by
    rcases hs₀.1.1.eq_or_lt with h | h
    · rw [← h, hG0] at e1; linarith
    · exact h
  refine ⟨s₀, T, hs0, ?_, hlt.le, e1, e2, ?_⟩
  · have h1 := Gb_ge hW b hs0.le
    rw [e1] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt hs0.le] at h2
    linarith
  -- connectedness
  have hPc : ContinuousOn (fun u => Pb W b u - W u - ε * Gb W b u) (Icc s₀ T) :=
    (((continuousOn_rightImg hW b).mono fun x hx => hs₀.1.1.trans hx.1).sub hW.continuousOn).sub
      (continuousOn_const.mul hcs)
  have hQc : ContinuousOn (fun u => Qb W b u + W u - ε * Gb W b u) (Icc s₀ T) :=
    (((continuousOn_rightImg hW.neg b).mono fun x hx => hs₀.1.1.trans hx.1).add
      hW.continuousOn).sub (continuousOn_const.mul hcs)
  set F₁ := Icc s₀ T ∩ (fun u => Pb W b u - W u - ε * Gb W b u) ⁻¹' Iic 0 with hF₁
  set F₂ := Icc s₀ T ∩ (fun u => Qb W b u + W u - ε * Gb W b u) ⁻¹' Iic 0 with hF₂
  have hF₁c : IsClosed F₁ := hPc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hF₂c : IsClosed F₂ := hQc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcov : Ioo s₀ T ⊆ F₁ ∪ F₂ := by
    intro u hu
    have hu0 : 0 < u := hs0.trans hu.1
    have huI : u ∈ Icc s₀ T := Ioo_subset_Icc_self hu
    have huT : u ≤ T₁ := hu.2.le.trans hT.1.2
    have h1 : H < Gb W b u := by
      by_contra h
      exact absurd (hs₀m ⟨⟨hu0.le, huT⟩, not_lt.1 h⟩) (not_le.2 hu.1)
    have h2 : Gb W b u < L := by
      by_contra h
      exact absurd (hTm ⟨⟨hu0.le, huT⟩, not_lt.1 h⟩) (not_le.2 hu.2)
    by_contra hcon
    rw [mem_union, not_or] at hcon
    refine hno u hu0 ⟨h1, h2, ?_, ?_⟩
    · by_contra h
      exact hcon.1 ⟨huI, by show _ ≤ (0 : ℝ); linarith⟩
    · by_contra h
      exact hcon.2 ⟨huI, by show _ ≤ (0 : ℝ); linarith⟩
  have hdisj : ¬ (Ioo s₀ T ∩ (F₁ ∩ F₂)).Nonempty := by
    rintro ⟨u, hu, ⟨-, h1⟩, ⟨-, h2⟩⟩
    have h1' : Pb W b u - W u - ε * Gb W b u ≤ 0 := h1
    have h2' : Qb W b u + W u - ε * Gb W b u ≤ 0 := h2
    have h3 : Gb W b s₀ ≤ Gb W b u :=
      hm (show (0 : ℝ) ≤ s₀ from hs0.le) (show (0 : ℝ) ≤ u from hs0.le.trans hu.1.le) hu.1.le
    have h4 : Pb W b u + Qb W b u = Gb W b u := rfl
    nlinarith
  have hpre := isPreconnected_closed_iff.1 (isPreconnected_Ioo (a := s₀) (b := T)) F₁ F₂ hF₁c hF₂c hcov
  have hcl : ∀ F : Set ℝ, IsClosed F → Ioo s₀ T ⊆ F → Icc s₀ T ⊆ F := fun F hF h => by
    have := hF.closure_subset_iff.2 h
    rwa [closure_Ioo hlt.ne] at this
  by_cases hn : (Ioo s₀ T ∩ F₂).Nonempty
  · right
    have h1 : ¬ (Ioo s₀ T ∩ F₁).Nonempty := fun h => hdisj (hpre h hn)
    have h2 := hcl F₂ hF₂c fun u hu => (hcov hu).resolve_left fun h => h1 ⟨u, hu, h⟩
    intro u hu
    have : Qb W b u + W u - ε * Gb W b u ≤ 0 := (h2 hu).2
    linarith
  · left
    have h2 := hcl F₁ hF₁c fun u hu => (hcov hu).resolve_right fun h => hn ⟨u, hu, h⟩
    intro u hu
    have : Pb W b u - W u - ε * Gb W b u ≤ 0 := (h2 hu).2
    linarith

/-- The noise in a window on which one gap is small. -/
theorem side_bad {P Q : ℝ → ℝ} (hP : IsImg W P) (hQ : IsImg (fun s => -W s) Q) {β : ℝ → ℝ}
    {l r A c D s₀ T : ℝ} (hr : -2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hε2 : ε * (8 * (1 + |l|)) ≤ 1 + r / 2) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hD : 1 + r / 2 + |l| + A ≤ D) (hε3 : Real.sqrt ε * (c + D) ≤ (1 + r / 2) / 2)
    (hH : 0 < H) (hs : 0 < s₀) (hsH : 16 * s₀ ≤ H ^ 2) (hst : s₀ ≤ T)
    (hP0 : 0 ≤ P s₀) (hQ0 : 0 ≤ Q s₀) (hG : P s₀ + Q s₀ = H) (hGT : P T + Q T = L)
    (h : ∀ u ∈ Icc s₀ T, P u - W u ≤ ε * (P u + Q u))
    (hβ : ∀ t, 0 ≤ t → |β t - (W t + r / 2 * P t - l / 2 * Q t)| ≤ A * H) :
    (∀ t, H ^ 2 ≤ t → t ≤ T → c * Real.sqrt t ≤ β t) ∧ (1 + r / 2) / 2 * L - D * H ≤ β T := by
  have hp : 0 < 1 + r / 2 := by linarith
  have key : ∀ t ∈ Icc s₀ T, (1 + r / 2) / 2 * (P t + Q t) - D * H ≤ β t := fun t ht => by
    have h1 := noise_ge hP hQ (l := l) hr hε hε1 hε2 hs ht.1 hP0 hQ0 (by rw [hG]; exact hH)
      (fun u hu => h u ⟨hu.1, hu.2.trans ht.2⟩) (hβ t (hs.le.trans ht.1))
    rw [hG] at h1
    have : (1 + r / 2 + |l| + A) * H ≤ D * H := mul_le_mul_of_nonneg_right hD hH.le
    linarith
  refine ⟨fun t ht1 ht2 => ?_, by have := key T ⟨hst, le_rfl⟩; rwa [hGT] at this⟩
  have hst' : s₀ ≤ t := by nlinarith [sq_nonneg H]
  have ht0 : 0 < t := hs.trans_le hst'
  have h1 := time_le hP hQ hε hs hst' (by rw [hG]; exact hH)
    (fun u hu => h u ⟨hu.1, hu.2.trans ht2⟩)
  have hG0 : 0 ≤ P t + Q t := by
    have := width_mono hP hQ hs.le hst'
    linarith
  -- `√t ≤ √ε G`
  have h2 : Real.sqrt t ≤ Real.sqrt ε * (P t + Q t) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hε.le]
    linarith
  have hHt : H ≤ Real.sqrt t := Real.le_sqrt_of_sq_le ht1
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have h3 : (c + D) * Real.sqrt t ≤ (1 + r / 2) / 2 * (P t + Q t) := by
    have hcD : 0 ≤ c + D := by linarith [abs_nonneg l]
    calc (c + D) * Real.sqrt t ≤ (c + D) * (Real.sqrt ε * (P t + Q t)) :=
          mul_le_mul_of_nonneg_left h2 hcD
      _ = Real.sqrt ε * (c + D) * (P t + Q t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε3 hG0
  have hD0 : 0 ≤ D := by linarith [abs_nonneg l]
  have h4 : D * H ≤ D * Real.sqrt t := mul_le_mul_of_nonneg_left hHt hD0
  have := key t ⟨hst', ht2⟩
  linarith

/-- **The noise of a path without a balanced scale.** -/
theorem path_bad (hW : Continuous W) (h0 : W 0 = 0) (hb : 0 < b) (hH : 2 * b < H) (hL : H < L)
    {β : ℝ → ℝ} {l r A c D p : ℝ} (hl : -2 < l) (hr : -2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hp : p ≤ 1 + r / 2) (hp' : p ≤ 1 + l / 2) (hε2 : ε * (8 * (1 + |l| + |r|)) ≤ p)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hD : 2 + |l| + |r| + A ≤ D)
    (hε3 : Real.sqrt ε * (c + D) ≤ p / 2)
    (hβ : ∀ t, 0 ≤ t → |β t - (W t + r / 2 * Pb W b t - l / 2 * Qb W b t)| ≤ A * H)
    (hno : ∀ t, 0 < t → ¬ Good W b ε H L t) :
    ∃ T : ℝ, 0 ≤ T ∧
      (((∀ t, H ^ 2 ≤ t → t ≤ T → c * Real.sqrt t ≤ β t) ∧ p / 2 * L - D * H ≤ β T) ∨
        ((∀ t, H ^ 2 ≤ t → t ≤ T → c * Real.sqrt t ≤ -β t) ∧ p / 2 * L - D * H ≤ -β T)) := by
  obtain ⟨s₀, T, hs, hsH, hst, e1, e2, h⟩ := split hW h0 hb hH hL (by linarith) hno
  have hH0 : 0 < H := by linarith
  have hL0 : 0 < L := hH0.trans hL
  have hP : IsImg W (Pb W b) := isImg_rightImg hW b
  have hQ : IsImg (fun s => -W s) (Qb W b) := isImg_rightImg (W := fun s => -W s) hW.neg b
  have hPz : Pb W b 0 = b := rightImg_zero hW h0 hb.le
  have hQz : Qb W b 0 = b := rightImg_zero (w := fun s => -W s) hW.neg (by simp [h0]) hb.le
  have hP0 : 0 ≤ Pb W b s₀ := by
    have := hP.mono (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show s₀ ∈ Ici 0 from hs.le) hs.le
    rw [hPz] at this
    exact hb.le.trans this
  have hQ0 : 0 ≤ Qb W b s₀ := by
    have := hQ.mono (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show s₀ ∈ Ici 0 from hs.le) hs.le
    rw [hQz] at this
    exact hb.le.trans this
  refine ⟨T, hs.le.trans hst, ?_⟩
  have hla := abs_nonneg l
  have hra := abs_nonneg r
  rcases h with h | h
  · left
    have h1 := side_bad (H := H) (L := L) hP hQ (β := β) (l := l) (r := r) (A := A) (c := c) (D := D)
      hr hε hε1 (by nlinarith) hc hA (by linarith [le_abs_self r]) (by linarith) hH0 hs hsH hst hP0
      hQ0 e1 e2 h hβ
    exact ⟨h1.1, le_trans (by nlinarith) h1.2⟩
  · right
    have hnn : (fun s => -(fun s => -W s) s) = W := by funext s; simp
    have h1 := side_bad (W := fun s => -W s) (P := Qb W b) (Q := Pb W b) (H := H) (L := L)
      hQ (by rw [hnn]; exact hP) (β := fun t => -β t) (l := r) (r := l) (A := A) (c := c) (D := D)
      hl hε hε1 (by nlinarith) hc hA (by linarith [le_abs_self l]) (by linarith) hH0 hs hsH hst hQ0
      hP0 (by rw [add_comm]; exact e1) (by rw [add_comm]; exact e2)
      (fun u hu => by
        have := h u hu
        rw [sub_neg_eq_add, add_comm (Qb W b u) (Pb W b u)]
        exact this)
      (fun t ht => by
        have := hβ t ht
        rw [← abs_neg] at this
        convert this using 2
        ring)
    exact ⟨h1.1, le_trans (by nlinarith) h1.2⟩

end IGBlueprint.Lib.N10_6Fin
