import MoT.S12GB
import MoT.S12GC

/-!
# 12-G: geometry of a forced chord and of its components

One phrase of the plan is repaired: "the closures of the components leave exactly the contact set
uncovered on the ray" is not literally true, since the closed real intervals contain their ends, which
are contacts. True, and stated here (`ChordGeom.cover`): the *open* real intervals do so.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

namespace MoT.S12G

/-- **12-G.** `0 < k < 4`, `l, r > -2`, `c` a chord of the half-plane from `0` to `∞` with weight `l`
on the left and `r` on the right. Almost surely `c` has all properties listed in `ChordGeom`; and each
given real point other than `0` is almost surely not on `c`. -/
theorem chord_geometry {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) :
    (∀ᵐ c ∂adjLaw k l r, ChordGeom k (fun s => s.select l r) c) ∧
      ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂adjLaw k l r, realPt x ∉ c.trace := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hw := N7_1.legal_adj hl hr
  refine ⟨?_, fun x hx => N14_2.ordinary_polar ho hw hx⟩
  have hone : ∀ᵐ c ∂adjLaw k l r, ∀ s : Side, avoid k ≤ s.select l r →
      Disjoint c.trace s.physicalRay := by
    have h (s : Side) : ∀ᵐ c ∂adjLaw k l r, avoid k ≤ s.select l r →
        Disjoint c.trace s.physicalRay := by
      by_cases hs : avoid k ≤ s.select l r
      · exact (ae_miss hk hl hr s hs).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => (hs h).elim
    filter_upwards [h .left, h .right] with c h1 h2 s
    cases s
    exacts [h1, h2]
  have hmany : ∀ᵐ c ∂adjLaw k l r, ∀ s : Side, s.select l r < avoid k →
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace) ∧
        ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace := by
    have h (s : Side) : ∀ᵐ c ∂adjLaw k l r, s.select l r < avoid k →
        (∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace) ∧
          ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace := by
      by_cases hs : s.select l r < avoid k
      · filter_upwards [ae_near hk hl hr s hs, ae_far hk hl hr s hs] with c h1 h2 _
        exact ⟨h1, h2⟩
      · exact ae_of_all _ fun _ h => (hs h).elim
    filter_upwards [h .left, h .right] with c h1 h2 s
    cases s
    exacts [h1, h2]
  filter_upwards [N4_5I.C3a k _ ho (N5_2.ready_of_legal hw) hw, N14_2.ordinary_null ho hw,
    hone, hmany] with c hG h0 h1 h2
  have hc : N5_3Fin.Good c := ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1⟩
  exact
    { simple := hc.1
      chord := hc.2
      null := h0
      order := order_contacts hc
      pocket := fun A hA => N4_5H.all_pocket hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 hA
      shape := fun p hp => pocket_shape hc hp
      same := fun p q hp hq h => same_pocket hc hp hq h
      apart := fun p q hp hq hs hne => apart_pockets hc hp hq hs hne
      cover := cover_ray hG
      one := fun s hs => ⟨h1 s hs, side_total hG hc (h1 s hs)⟩
      many := fun s hs => by
        obtain ⟨hn, hf⟩ := h2 s hs
        obtain ⟨ha, hb⟩ := side_many hG hc h0 hn hf
        exact ⟨ha, hb, hn, hf⟩
      small := fun δ hδ => small_comps hG hc hδ }

end MoT.S12G
