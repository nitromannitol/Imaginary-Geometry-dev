import IGBlueprint.Lib.N14_1FinTrcCorSep
import IGBlueprint.Lib.N14_1FinTrcInnDom

/-!
# From a point of the strip to a side of the box

`PBox φ g a τ₁ τ₂`: a box in the logarithmic coordinate, on the piece of the curve between `τ₁` and `τ₂`.

* **`reach`**: every point of small level which is not on the curve and not in the box is joined, off the curve and off the box, to
  one of the two sides of the box (above or below the axis), at any chosen place `(t, ± 3)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcCor
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcInn

/-- The part of the frame which is not entered. -/
def Rct : Set ℂ := {z | z.re ∈ Icc (-(15 / 4) : ℝ) (19 / 4) ∧ |z.im| ≤ 3}

/-- The boundary of this part. -/
def Bdr : Set ℂ := {z ∈ Rct | z.re = -(15 / 4) ∨ z.re = 19 / 4 ∨ |z.im| = 3}

theorem rct_ins : Rct ⊆ ins := fun z hz => by
  have := abs_le.1 hz.2
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [this.1], by linarith [this.2]⟩

theorem rct_compact : IsCompact Rct := by
  have e : Rct = Icc (-(15 / 4) : ℝ) (19 / 4) ×ℂ Icc (-3 : ℝ) 3 := by
    ext z; exact and_congr Iff.rfl abs_le
  rw [e]; exact isCompact_Icc.reProdIm isCompact_Icc

/-- A box in the plane on a piece of the curve. -/
structure PBox (φ : ℂ → ℂ) (g : ℝ → ℂ) (a τ₁ τ₂ : ℝ) : Prop where
  cont : ContinuousOn φ ins
  inj : InjOn φ ins
  lev : ∀ z ∈ Rct, |(φ z).re| < 7 * a / 8
  axis : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Rct, φ z = g s → z.im = 0 ∧ s ∈ Icc τ₁ τ₂ ∧ (z.re = -(15 / 4) → s = τ₁) ∧ (z.re = 19 / 4 → s = τ₂)
  onto : ∀ s ∈ Icc τ₁ τ₂, ∃ z ∈ Rct, z.im = 0 ∧ φ z = g s
  full : ∀ z ∈ Rct, z.im = 0 → ∃ s ∈ Icc (0 : ℝ) 1, φ z = g s

variable {g : ℝ → ℂ} {a τ₁ τ₂ : ℝ} {φ : ℂ → ℂ}

theorem PBox.closed (P : PBox φ g a τ₁ τ₂) : IsCompact (φ '' Rct) := rct_compact.image_of_continuousOn (P.cont.mono rct_ins)

/-- A point of the boundary, off the axis, is joined along the boundary to `(t, ± 3)`. -/
theorem bdr_arc {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : z ∈ Bdr) (h0 : 0 < σ * z.im) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 4) :
    ∃ A, JArc A z ⟨t, 3 * σ⟩ ∧ A ⊆ {w ∈ Bdr | 0 < σ * w.im} := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have habs : ∀ y : ℝ, 0 < σ * y → |y| = σ * y := fun y hy => by rw [← abs_of_pos hy, abs_mul, hσa, one_mul]
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  have him : ∀ (x : ℝ) (_ : x ∈ Icc (-(15 / 4) : ℝ) (19 / 4)), ∀ y : ℝ, 0 < σ * y → σ * y ≤ 3 →
      (x = -(15 / 4) ∨ x = 19 / 4 ∨ σ * y = 3) → (⟨x, y⟩ : ℂ) ∈ {w ∈ Bdr | 0 < σ * w.im} := fun x hx y h1 h2 h3 => by
    have h4 := habs y h1
    exact ⟨⟨⟨hx, by show |y| ≤ 3; rw [h4]; exact h2⟩, by
      show x = _ ∨ x = _ ∨ |y| = 3; rw [h4]; exact h3⟩, h1⟩
  have hy := habs z.im h0
  have hzy : σ * z.im ≤ 3 := hy ▸ hz2
  -- the vertical piece and the horizontal piece
  have s1 : ∀ w ∈ segment ℝ z ⟨z.re, 3 * σ⟩, w.re = z.re ∧ σ * z.im ≤ σ * w.im ∧ σ * w.im ≤ 3 := by
    rintro w ⟨p, q, hp, hq, hpq, rfl⟩
    have e1 : (p • z + q • (⟨z.re, 3 * σ⟩ : ℂ)).re = p * z.re + q * z.re := by simp
    have e2 : (p • z + q • (⟨z.re, 3 * σ⟩ : ℂ)).im = p * z.im + q * (3 * σ) := by simp
    have e3 : σ * (p * z.im + q * (3 * σ)) = p * (σ * z.im) + q * 3 := by linear_combination 3 * q * hσ2
    have e4 : q = 1 - p := by linarith
    rw [e1, e2, e3, e4]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  have s2 : ∀ w ∈ segment ℝ (⟨z.re, 3 * σ⟩ : ℂ) ⟨t, 3 * σ⟩, σ * w.im = 3 ∧ w.re ∈ Icc (-(15 / 4) : ℝ) (19 / 4) := by
    rintro w ⟨p, q, hp, hq, hpq, rfl⟩
    have e1 : (p • (⟨z.re, 3 * σ⟩ : ℂ) + q • (⟨t, 3 * σ⟩ : ℂ)).re = p * z.re + q * t := by simp
    have e2 : (p • (⟨z.re, 3 * σ⟩ : ℂ) + q • (⟨t, 3 * σ⟩ : ℂ)).im = p * (3 * σ) + q * (3 * σ) := by simp
    have e4 : q = 1 - p := by linarith
    rw [e1, e2, e4]
    refine ⟨by linear_combination 3 * hσ2, ?_⟩
    exact (convex_Icc _ _) hz1 (show t ∈ Icc (-(15 / 4) : ℝ) (19 / 4) from ⟨by linarith [ht.1], by linarith [ht.2]⟩) hp (by linarith) (by ring)
  by_cases h3 : |z.im| = 3
  · -- on the side `im = 3 σ`
    have e : z = ⟨z.re, 3 * σ⟩ := Complex.ext rfl (by
      show z.im = 3 * σ
      have : σ * z.im = 3 := by rw [← hy, h3]
      linear_combination σ * this - z.im * hσ2)
    refine ⟨segment ℝ z ⟨t, 3 * σ⟩, jarc_seg _ _, fun w hw => ?_⟩
    rw [e] at hw
    obtain ⟨h4, h5⟩ := s2 w hw
    exact him w.re h5 w.im (by rw [h4]; norm_num) h4.le (Or.inr (Or.inr h4))
  · have h4 : z.re = -(15 / 4) ∨ z.re = 19 / 4 := by tauto
    refine ⟨_, (jarc_seg z ⟨z.re, 3 * σ⟩).union (jarc_seg _ ⟨t, 3 * σ⟩) ?_, ?_⟩
    · rintro w ⟨h5, h6⟩
      refine Complex.ext (s1 w h5).1 ?_
      show w.im = 3 * σ
      have := (s2 w h6).1
      linear_combination σ * this - w.im * hσ2
    · rintro w (h5 | h5)
      · obtain ⟨h6, h7, h8⟩ := s1 w h5
        exact him w.re (h6 ▸ hz1) w.im (h0.trans_le h7) h8 (h6 ▸ h4.imp_right Or.inl)
      · obtain ⟨h6, h7⟩ := s2 w h5
        exact him w.re h7 w.im (by rw [h6]; norm_num) h6.le (Or.inr (Or.inr h6))

/-- **From a point of small level to a side of the box.** -/
theorem reach (h : Path0 g a τ₁ τ₂) (P : PBox φ g a τ₁ τ₂) {y : ℂ} (hy : |y.re| < 7 * a / 8) (hyg : y ∉ g '' Icc 0 1) (hyR : y ∉ φ '' Rct) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ Icc (-3 : ℝ) 4, ∃ A, JArc A y (φ ⟨t, 3 * σ⟩) ∧ A ⊆ Free g a ∧
      A ∩ φ '' Rct ⊆ φ '' {w ∈ Bdr | 0 < σ * w.im} := by
  have ha := h.pos
  have a1 : τ₁ ≤ 1 := h.t1.le.trans h.t2
  have a2 : 0 ≤ τ₂ := h.t0.trans h.t1.le
  have hyB : y ∉ Bad g a τ₁ τ₂ := by
    rintro (h1 | ⟨s, hs, e⟩ | ⟨s, hs, e⟩)
    · have h1 : 17 * a / 16 ≤ |y.re| := h1
      linarith
    · exact hyg ⟨s, ⟨hs.1, hs.2.trans a1⟩, e⟩
    · exact hyg ⟨s, ⟨a2.trans hs.1, hs.2⟩, e⟩
  -- a point of the axis which is not bad
  let m := g ((τ₁ + τ₂) / 2)
  have hmI : (τ₁ + τ₂) / 2 ∈ Icc τ₁ τ₂ := ⟨by linarith [h.t1], by linarith [h.t1]⟩
  have hm01 : (τ₁ + τ₂) / 2 ∈ Icc (0 : ℝ) 1 := ⟨h.t0.trans hmI.1, hmI.2.trans h.t2⟩
  have hmB : m ∉ Bad g a τ₁ τ₂ := by
    rintro (h1 | ⟨s, hs, e⟩ | ⟨s, hs, e⟩)
    · have h1 : 17 * a / 16 ≤ |m.re| := h1
      have := h.mid _ hmI; linarith
    · have := h.inj ⟨hs.1, hs.2.trans a1⟩ hm01 e; linarith [hs.2, h.t1]
    · have := h.inj ⟨a2.trans hs.1, hs.2⟩ hm01 e; linarith [hs.1, h.t1]
  have hn := h.nonsep hy (h.mid _ hmI) hyB hmB
  obtain ⟨A₀, hA₀, hJ₀⟩ := arc_join h.bad_closed.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hyB) hn
  obtain ⟨z₀, hz₀, -, ez₀⟩ := P.onto _ hmI
  obtain ⟨q, ⟨z, hz, rfl⟩, A, hA, hJ, hAK⟩ := hJ₀.first P.closed.isClosed ⟨z₀, hz₀, ez₀⟩
  have hAB : ∀ w ∈ A, w ∉ Bad g a τ₁ τ₂ := fun w hw => connectedComponentIn_subset _ _ (hA₀ (hA hw))
  have hyz : y ≠ φ z := fun e => hyR ⟨z, hz, e.symm⟩
  -- the point is on the boundary
  have hzb : z ∈ Bdr := by
    refine ⟨hz, ?_⟩
    by_contra hn
    push Not at hn
    let O : Set ℂ := {w | (-(15 / 4) < w.re ∧ w.re < 19 / 4) ∧ |w.im| < 3}
    have hO : IsOpen O := ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
    have hOR : O ⊆ Rct := fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩
    have hzO : z ∈ O := ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm hn.1), lt_of_le_of_ne hz.1.2 hn.2.1⟩, lt_of_le_of_ne hz.2 hn.2.2⟩
    have h1 : IsOpen (φ '' O) := open_image hO (P.cont.mono (hOR.trans rct_ins)) (P.inj.mono (hOR.trans rct_ins))
    obtain ⟨p, hp, hp1, hp2⟩ := mem_closure_iff.1 (hJ.acc hyz) _ h1 ⟨z, hzO, rfl⟩
    exact hp2 (hAK ⟨hp1, image_mono hOR hp⟩)
  -- and off the axis
  have hz0 : z.im ≠ 0 := fun h0 => by
    have h1 : z.re = -(15 / 4) ∨ z.re = 19 / 4 := by
      rcases hzb.2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · rw [h0, abs_zero] at h2; norm_num at h2
    refine hAB _ hJ.right ?_
    -- the two ends of the axis are bad
    by_cases hg : ∃ s ∈ Icc (0 : ℝ) 1, φ z = g s
    · obtain ⟨s, hs, e⟩ := hg
      obtain ⟨-, -, h3, h4⟩ := P.axis s hs z hz e
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inl ⟨τ₁, ⟨h.t0, le_rfl⟩, by rw [← h3 h1, e]⟩)
      · exact Or.inr (Or.inr ⟨τ₂, ⟨le_rfl, h.t2⟩, by rw [← h4 h1, e]⟩)
    · exact absurd (P.full z hz h0) hg
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * z.im := by
    rcases lt_or_gt_of_ne hz0 with h1 | h1
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine ⟨σ, hσ, fun t ht => ?_⟩
  obtain ⟨B, hB, hBs⟩ := bdr_arc hσ hzb hσz ht
  have hBR : B ⊆ Rct := fun w hw => (hBs hw).1.1
  have hJB := hB.image (P.cont.mono (hBR.trans rct_ins)) (P.inj.mono (hBR.trans rct_ins))
  have hBg : ∀ w ∈ B, φ w ∉ g '' Icc 0 1 := by
    rintro w hw ⟨s, hs, e⟩
    have h1 := (hBs hw).2
    rw [(P.axis s hs w (hBR hw) e.symm).1, mul_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨_, hJ.union hJB fun p hp => hAK ⟨hp.1, image_mono hBR hp.2⟩, ?_, ?_⟩
  · rintro p (hp | ⟨w, hw, rfl⟩)
    · refine ⟨not_le.1 fun h1 => hAB p hp (Or.inl h1), ?_⟩
      rintro ⟨s, hs, rfl⟩
      rcases le_total s τ₁ with h1 | h1
      · exact hAB _ hp (Or.inr (Or.inl ⟨s, ⟨hs.1, h1⟩, rfl⟩))
      rcases le_total τ₂ s with h2 | h2
      · exact hAB _ hp (Or.inr (Or.inr ⟨s, ⟨h2, hs.2⟩, rfl⟩))
      obtain ⟨w, hw, hw0, e⟩ := P.onto s ⟨h1, h2⟩
      have h3 : g s = φ z := hAK ⟨hp, w, hw, e⟩
      exact hz0 (P.axis s hs z hz h3.symm).1
    · exact ⟨(P.lev w (hBR hw)).trans (by linarith), hBg w hw⟩
  · rintro p ⟨hp | ⟨w, hw, rfl⟩, hpR⟩
    · rw [hAK ⟨hp, hpR⟩]; exact ⟨z, ⟨hzb, hσz⟩, rfl⟩
    · exact ⟨w, hBs hw, rfl⟩

end IGBlueprint.Lib.N14_1FinTrcCor
