import IGBlueprint.Lib.N51_2FinTgt

/-!
# Node 51.2: the gap in the chart of a target

`Coord χ`: a translation or the exchange `z ↦ -1/z`.  In the chart of a boundary target the points of an arc around the target are the
points of two rays (`gap_of`).
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob)

/-- A translation or the exchange. -/
def Coord (χ : SphereMap) : Prop := (∃ a : ℝ, χ = translate (a : ℂ)) ∨ χ = exchange

theorem Coord.mob {χ : SphereMap} (h : Coord χ) : Mob χ := by
  rcases h with ⟨a, rfl⟩ | rfl
  · exact N16_1Fin.mob_translate a
  · exact N16_1Fin.mob_exchange

theorem translate_real (a y : ℝ) : translate (a : ℂ) (realPt y) = realPt (y + a) := by
  unfold realPt
  rw [N16_1Fin.translate_pt]
  push_cast
  rfl

theorem chart_form {χ : SphereMap} (hχ : Coord χ) {x₀ : ℝ} (hx : x₀ ≠ 0) : ∃ p c s₀ : ℝ, 0 < c ∧ χ (realPt x₀) = realPt p ∧
    ∀ s, s ≠ s₀ → χ (targetMap x₀ (realPt s)) = realPt (p - c / (s - s₀)) := by
  rcases hχ with ⟨a, rfl⟩ | rfl
  · refine ⟨x₀ + a, x₀ ^ 2, -x₀, by positivity, translate_real _ _, fun s hs => ?_⟩
    rw [target_real hs, translate_real]
    congr 1
    have h1 : s - -x₀ ≠ 0 := sub_ne_zero.2 hs
    have h2 : x₀ + s ≠ 0 := fun h => h1 (by linarith)
    field_simp
    ring
  · refine ⟨-x₀⁻¹, 1, 0, one_pos, DefectA03.exchange_realPt hx, fun s hs => ?_⟩
    by_cases h : s = -x₀
    · rw [h, target_neg]
      have h1 : exchange pole = pt 0 := by
        have : exchange (pt 0) = pole := by simp [exchange, invert, dilation, atInfinity, pt, pole]
        rw [← this, N3_2.exchange_exchange]
      rw [h1]
      have h2 : -x₀⁻¹ - 1 / (-x₀ - 0) = 0 := by rw [sub_zero, div_neg, one_div]; ring
      rw [h2]
      simp [realPt]
    · rw [target_real h]
      have h2 : x₀ + s ≠ 0 := fun h' => h (by linarith)
      rw [DefectA03.exchange_realPt (div_ne_zero (mul_ne_zero hx hs) h2)]
      congr 1
      rw [sub_zero]
      field_simp
      ring

theorem gap_of {χ : SphereMap} (hχ : Coord χ) {l u r p x₀ : ℝ} (hl : -r ≤ l) (hu : u ≤ r) (hp : p ∈ Ioo l u) (hx : x₀ ≠ 0)
    (hxp : χ (realPt x₀) = realPt p) (h0 : χ (pt 0) ∉ realPt '' Ioo l u) :
    ∃ d₁ d₂, Gap (χ ∘ targetMap x₀) d₁ d₂ r p ∧ (∀ m, χ (targetMap x₀ (realPt m)) ∉ realPt '' Ioo l u → -d₁ ≤ m ∧ m ≤ d₂) ∧
      (∀ s, ∀ y ∈ Ioc p u, χ (targetMap x₀ (realPt s)) = realPt y → s ≤ -d₁) ∧
      ∀ s, ∀ y ∈ Ico l p, χ (targetMap x₀ (realPt s)) = realPt y → d₂ ≤ s := by
  obtain ⟨p', c, s₀, hc, h1, h2⟩ := chart_form hχ hx
  obtain rfl : p = p' := Complex.ofReal_injective (OnePoint.coe_injective (hxp.symm.trans h1))
  have hm := hχ.mob.comp (N33_1FinBd.mob_target hx)
  have hup : 0 < u - p := by linarith [hp.2]
  have hlp : 0 < p - l := by linarith [hp.1]
  have cu : 0 < c / (u - p) := div_pos hc hup
  have cl : 0 < c / (p - l) := div_pos hc hlp
  have key1 : ∀ s, s ≤ s₀ - c / (u - p) → p < p - c / (s - s₀) ∧ p - c / (s - s₀) ≤ u := fun s hs => by
    have h3 : 0 < s₀ - s := by linarith
    have h4 : p - c / (s - s₀) = p + c / (s₀ - s) := by
      rw [show s - s₀ = -(s₀ - s) by ring, div_neg]; ring
    rw [h4]
    refine ⟨by linarith [div_pos hc h3], ?_⟩
    have h5 : c / (s₀ - s) ≤ u - p := by
      rw [div_le_iff₀ h3]
      have := (div_le_iff₀ hup).1 (by linarith : c / (u - p) ≤ s₀ - s)
      linarith
    linarith
  have key1' : ∀ s, s < s₀ - c / (u - p) → p - c / (s - s₀) < u := fun s hs => by
    have h3 : 0 < s₀ - s := by linarith
    have h4 : p - c / (s - s₀) = p + c / (s₀ - s) := by
      rw [show s - s₀ = -(s₀ - s) by ring, div_neg]; ring
    have h5 : c / (s₀ - s) < u - p := by
      rw [div_lt_iff₀ h3]
      have := (div_lt_iff₀ hup).1 (by linarith : c / (u - p) < s₀ - s)
      linarith
    linarith
  have key2 : ∀ s, s₀ + c / (p - l) ≤ s → l ≤ p - c / (s - s₀) ∧ p - c / (s - s₀) < p := fun s hs => by
    have h3 : 0 < s - s₀ := by linarith
    refine ⟨?_, by linarith [div_pos hc h3]⟩
    have h5 : c / (s - s₀) ≤ p - l := by
      rw [div_le_iff₀ h3]
      have := (div_le_iff₀ hlp).1 (by linarith : c / (p - l) ≤ s - s₀)
      linarith
    linarith
  have key2' : ∀ s, s₀ + c / (p - l) < s → l < p - c / (s - s₀) := fun s hs => by
    have h3 : 0 < s - s₀ := by linarith
    have h5 : c / (s - s₀) < p - l := by
      rw [div_lt_iff₀ h3]
      have := (div_lt_iff₀ hlp).1 (by linarith : c / (p - l) < s - s₀)
      linarith
    linarith
  have hC : ∀ m, χ (targetMap x₀ (realPt m)) ∉ realPt '' Ioo l u → -(-(s₀ - c / (u - p))) ≤ m ∧ m ≤ s₀ + c / (p - l) := fun m hmm => by
    rw [neg_neg]
    constructor
    · by_contra hn
      have h3 := not_le.1 hn
      have h4 := key1 m h3.le
      exact hmm ⟨_, ⟨by linarith [hp.1], key1' m h3⟩, (h2 m (by intro h; linarith)).symm⟩
    · by_contra hn
      have h3 := not_le.1 hn
      have h4 := key2 m h3.le
      exact hmm ⟨_, ⟨key2' m h3, by linarith [hp.2]⟩, (h2 m (by intro h; linarith)).symm⟩
  have h00 := hC 0 (by
    rw [target_real (by simpa using hx)]
    simpa [realPt] using h0)
  refine ⟨-(s₀ - c / (u - p)), s₀ + c / (p - l), ⟨hm, by linarith [h00.1], h00.2, ⟨by linarith [hp.1], by linarith [hp.2]⟩, hxp,
    fun s hs => ?_, fun s hs => ?_⟩, hC, fun s y hy h => ?_, fun s y hy h => ?_⟩
  · rw [neg_neg] at hs
    have h3 := key1 s hs
    exact ⟨_, h3.1, h3.2.trans hu, h2 s (by intro h; linarith)⟩
  · have h3 := key2 s hs
    exact ⟨_, hl.trans h3.1, h3.2, h2 s (by intro h; linarith)⟩
  · rw [neg_neg]
    have hyp : 0 < y - p := by linarith [hy.1]
    have h3 := h2 (s₀ - c / (y - p)) (by have := div_pos hc hyp; intro h; linarith)
    have h4 : p - c / (s₀ - c / (y - p) - s₀) = y := by
      rw [show s₀ - c / (y - p) - s₀ = -(c / (y - p)) by ring]
      field_simp; ring
    rw [h4] at h3
    have h5 : s = s₀ - c / (y - p) := Complex.ofReal_injective (OnePoint.coe_injective (hm.bij.1 (h.trans h3.symm)))
    have h6 : c / (u - p) ≤ c / (y - p) := div_le_div_of_nonneg_left hc.le hyp (by linarith [hy.2])
    linarith
  · have hyp : 0 < p - y := by linarith [hy.2]
    have h3 := h2 (s₀ + c / (p - y)) (by have := div_pos hc hyp; intro h; linarith)
    have h4 : p - c / (s₀ + c / (p - y) - s₀) = y := by
      rw [show s₀ + c / (p - y) - s₀ = c / (p - y) by ring]
      field_simp; ring
    rw [h4] at h3
    have h5 : s = s₀ + c / (p - y) := Complex.ofReal_injective (OnePoint.coe_injective (hm.bij.1 (h.trans h3.symm)))
    have h6 : c / (p - l) ≤ c / (p - y) := div_le_div_of_nonneg_left hc.le hyp (by linarith [hy.1])
    linarith

end IGBlueprint.Lib.N51_2Fin
