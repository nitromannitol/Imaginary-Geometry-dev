import IGBlueprint.Lib.N11_4Regions

/-!
# Node 11.4: the values on the line, from the image of the fit domain

The change of charts sends a boundary point `y` of the fit domain to a boundary point on the same
side of the line, because the image lies on the flank of that side and off the other one. Both chords
then read the whole weight of the side there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

/-- A boundary point of the half plane is `0`, infinity or a point of one of the two rays. -/
theorem boundary_cases {q : Sph} (hq : q ∈ closure half) (hqh : q ∉ half) :
    q = pt 0 ∨ q = pole ∨ ∃ s : Side, ∃ y ∈ s.ray, q = realPt y := by
  induction q using OnePoint.rec with
  | infty => exact Or.inr (Or.inl rfl)
  | coe w =>
    change pt w ∈ closure half at hq
    change pt w ∉ half at hqh
    change pt w = pt 0 ∨ pt w = pole ∨ ∃ s : Side, ∃ y ∈ s.ray, pt w = realPt y
    have h0 : w.im = 0 :=
      le_antisymm (not_lt.1 fun h => hqh (mem_image_of_mem pt h))
        (im_nonneg_of_mem_closure_half hq)
    have e : pt w = realPt w.re := by
      show pt w = pt (w.re : ℂ)
      exact congrArg pt (Complex.ext rfl (by rw [ofReal_im, h0]))
    rcases lt_trichotomy w.re 0 with h | h | h
    · refine Or.inr (Or.inr ⟨.left, w.re, ?_, e⟩)
      show 0 < Side.left.sign * w.re
      simp only [Side.sign]
      linarith
    · left
      rw [e, h]
      rfl
    · refine Or.inr (Or.inr ⟨.right, w.re, ?_, e⟩)
      show 0 < Side.right.sign * w.re
      simp only [Side.sign]
      linarith

/-- The point of the line to which a change of charts sends `y`, when the image says which side. -/
theorem line_point {n : ℕ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hd : d.good) (hc : Changes d Q φ) {T : Set Sph} {F : Side → Set Sph} (hDT : d.region ⊆ Tᶜ)
    (hbanks : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∈ F s) {s : Side} {y : ℝ}
    (hq : realPt y ∈ fitDom Q) (hT : Q.d.f (realPt y) ∈ T) (hF : Q.d.f (realPt y) ∉ F s.opp)
    (hf0 : Q.d.f (realPt y) ≠ d.f (pt 0)) (hfp : Q.d.f (realPt y) ≠ d.f pole) :
    ∃ x ∈ s.ray, φ (realPt y) = realPt x ∧ d.f (realPt x) = Q.d.f (realPt y) := by
  have he : d.f (φ (realPt y)) = Q.d.f (realPt y) := hc.agree hq
  have hout : φ (realPt y) ∉ half := fun h =>
    hDT (hd.2.1.1.2.2.1.mapsTo h) (he.symm ▸ hT)
  rcases boundary_cases (hc.maps hq) hout with h | h | ⟨s', x, hx, h⟩
  · exact absurd (h ▸ he).symm hf0
  · exact absurd (h ▸ he).symm hfp
  · have hfx : d.f (realPt x) = Q.d.f (realPt y) := h ▸ he
    have hs : s' = s := by
      have h2 := hbanks s' x hx
      rw [hfx] at h2
      cases s <;> cases s' <;> first | rfl | exact absurd h2 hF
    exact ⟨x, hs ▸ hx, h, hfx⟩

/-- The values on the line, when each point of the line in the fit domain has its partner. -/
theorem lineValues_of_key {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hQ : Partition.validW Q N B δ) (h0 : φ (pt 0) = pt 0)
    (hpole : pole ∈ closure Q.common → φ pole = pole) {W : Set Sph}
    (hclean : ∀ u ∈ d.w.marks, u ≠ 0 → d.f (realPt u) ∉ W)
    (key : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q → Q.d.f (realPt y) ∈ W ∧
      ∃ x ∈ s.ray, φ (realPt y) = realPt x ∧ d.f (realPt x) = Q.d.f (realPt y) ∧
        d.w.cum s |x| = Q.d.w.cum s |y|) :
    LineValues d Q φ := by
  have reading : ∀ q ∈ fitDom Q, q ∉ half → (q = pole → φ pole = pole) →
      d.sameReading Q.d (φ q) q := by
    intro q hq hqh hp
    rcases boundary_cases (fitDom_subset_closure hQ hq) hqh with h | h | ⟨s, y, hy, h⟩
    · exact Or.inr (Or.inl ⟨h ▸ h0, h⟩)
    · exact Or.inl ⟨h ▸ hp h, h⟩
    · rw [h] at hq ⊢
      obtain ⟨-, x, hx, e, -, hr⟩ := key s y hy hq
      exact Or.inr (Or.inr ⟨s, x, hx, y, hy, e, rfl, hr⟩)
  have rails : ∀ i, ∀ z ∈ withRails \ rect, Q.gate i z ∈ fitDom Q ∧
      ∃ s : Side, ∃ y ∈ s.ray, Q.gate i z = realPt y := by
    intro i z hz
    obtain ⟨s, y, hy, e, -⟩ := (hQ.2.2.1 i).2.2.2.1 z hz
    exact ⟨Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz.1⟩), s, y, hy, e⟩
  refine ⟨fun i z hz => ?_, fun w hw hwh => ?_, fun i z hz => ?_⟩
  · obtain ⟨hq, s, y, hy, e⟩ := rails i z hz
    rw [e] at hq ⊢
    obtain ⟨hW, x, hx, ex, hfx, -⟩ := key s y hy hq
    refine ⟨s, x, hx, ex, fun hm => ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      change 0 < s.sign * 0 at hx
      rw [mul_zero] at hx
      exact lt_irrefl _ hx
    exact hclean x hm hx0 (hfx ▸ hW)
  · exact reading w (Or.inl hw) hwh fun h => hpole (h ▸ hw)
  · obtain ⟨hq, s, y, hy, e⟩ := rails i z hz
    have hne : Q.gate i z ≠ pole := e ▸ OnePoint.coe_ne_infty _
    refine reading _ hq ?_ fun h => absurd h hne
    rw [e]
    rintro ⟨v, hv, e'⟩
    obtain rfl := OnePoint.coe_injective e'
    exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hv)

/-- **The values on the line** of a change of charts, from the position of the image of the fit
domain. `F s` is the flank on the side `s` of the chord, `T` the set cut out of its region and `W`
the window in which the chord reads the whole weight of a side. -/
theorem lineValues_of_image {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hQ : Partition.validW Q N B δ) (hd : d.good) (hc : Changes d Q φ)
    (h0 : φ (pt 0) = pt 0) (hpole : pole ∈ closure Q.common → φ pole = pole)
    {T W : Set Sph} {F : Side → Set Sph} (r : Side → ℝ) (hDT : d.region ⊆ Tᶜ)
    (hclean : ∀ u ∈ d.w.marks, u ≠ 0 → d.f (realPt u) ∉ W)
    (hread : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∈ W → d.w.cum s |u| = r s)
    (hQread : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q → Q.d.w.cum s |y| = r s)
    (hbanks : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∈ F s)
    (himg : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
      Q.d.f (realPt y) ∈ T ∧ Q.d.f (realPt y) ∈ W ∧ Q.d.f (realPt y) ∉ F s.opp ∧
        Q.d.f (realPt y) ≠ d.f (pt 0) ∧ Q.d.f (realPt y) ≠ d.f pole) :
    LineValues d Q φ := by
  refine lineValues_of_key hQ h0 hpole hclean fun s y hy hq => ?_
  obtain ⟨hT, hW, hF, hf0, hfp⟩ := himg s y hy hq
  obtain ⟨x, hx, e, hfx⟩ := line_point hd hc hDT hbanks hq hT hF hf0 hfp
  exact ⟨hW, x, hx, e, hfx, by rw [hread s x hx (hfx ▸ hW), hQread s y hy hq]⟩

end Lib.N11_4F
end IGBlueprint
