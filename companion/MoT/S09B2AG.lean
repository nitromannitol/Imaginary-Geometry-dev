import MoT.S08G
import MoT.S06O4B

/-!
# Piece 9b2a, part G: the strip chart of the slit plane whose cut is the inward time zero

`chart_data`: 8g at `v = 0`, translated so that the larger wall coordinate of the current tip is `0`. One Borel function `G` of the marked driver up to the
reverse time zero and of the point of the strip gives the chart in the current disk; the physical chart is a strip chart of the slit plane; its left parts
are bounded; the end `+∞` is the free end of Lemma 6.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2A

open Anc6 (rightStrip)
open Anc7 Anc8 S08G

theorem pts_S : points quantumStrip = S := rfl

/-- `FreeEnd` speaks only of the values on the strip. -/
theorem freeEnd_congr {D : Anc6.Frame} {F G : ℂ → ℂ} {U V : ℂ} (h : Anc6.FreeEnd D F U V) (e : EqOn G F (points quantumStrip)) :
    Anc6.FreeEnd D G U V := by
  have hs : points rightStrip ⊆ points quantumStrip := S06O4.right_sub
  obtain ⟨ε, hε, g, h1, h2, h3, h4⟩ := h.analytic
  refine ⟨⟨h.conf.diff.congr e, h.conf.inj.congr e.symm, fun z hz => ?_⟩, h.tip, h.force, h.ne, fun hD => ?_, fun x hx y hy => ?_, ?_,
    ⟨ε, hε, g, h1, h2, h3, fun z hz hz' => (e hz).trans (h4 z hz hz')⟩⟩
  · rw [e hz]; exact h.conf.maps hz
  · rw [e.image_eq]; exact h.zero hD
  · obtain ⟨ζ, k1, k2, k3, k4⟩ := h.sides x hx y hy
    exact ⟨ζ, k1, k2, k3, k4.congr' (eventually_nhdsWithin_of_forall fun z hz => (e hz).symm)⟩
  · obtain ⟨δ, k1, k2⟩ := h.near
    exact ⟨δ, k1, by rw [(e.mono hs).image_eq]; exact k2⟩

/-- A strip chart of the slit plane stays one after a horizontal translation. -/
theorem slit_translate {a : PlaneRay} {ψ : ℂ → ℂ} (h : SlitChart a ψ) (m : ℝ) : SlitChart a fun z => ψ (z + m) := by
  have hm : MapsTo (fun z : ℂ => z + m) S S := fun z hz => (add_mem_S m).2 hz
  have hb : BijOn (fun z : ℂ => z + m) S S := by
    refine ⟨hm, fun x _ y _ hxy => by simpa using hxy, fun z hz => ⟨z + ((-m : ℝ) : ℂ), (add_mem_S (-m)).2 hz, by push_cast; ring⟩⟩
  refine ⟨h.diff.comp (by fun_prop) hm, h.bij.comp hb, h.neg.comp ?_, h.pos.comp ?_⟩
  · refine tendsto_endNeg.2 ⟨?_, eventually_of_mem mem_endNeg fun z hz => hm hz⟩
    simpa using tendsto_atBot_add_const_right _ m tendsto_re_neg
  · refine tendsto_endPos.2 ⟨?_, eventually_of_mem mem_endPos fun z hz => hm hz⟩
    simpa using tendsto_atTop_add_const_right _ m tendsto_re_pos

/-- **8g at time zero**, in the form in which 9b2a uses it. -/
theorem chart_data {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : k / 2 ≤ w) :
    ∃ G : PlaneRay × ℂ → ℂ, Measurable[(drivenBy 0).prod (borel ℂ)] G ∧ ∀ᵐ a ∂wpLaw k (w - 2) 0, ∃ ψ, SlitChart a ψ ∧
      (∀ c : ℝ, Bornology.IsBounded (ψ '' {z ∈ S | z.re ≤ c})) ∧ (∀ z ∈ S, rayChart a 0 (G (a, z)) = ψ z) ∧
      Anc6.FreeEnd .disk (fun z => G (a, z)) (rayTip a 0) (rayForce a 0) := by
  obtain ⟨h1, h2⟩ := noncolliding hk0 hk hw
  obtain ⟨G, hG, h3⟩ := h2 0
  rw [neg_zero] at hG
  refine ⟨G, hG, ?_⟩
  filter_upwards [h1, h3] with a ⟨⟨ψ, hψ⟩, h4⟩ h5
  obtain ⟨hb, ⟨x₁, x₂, hW⟩, h6⟩ := h4 ψ hψ
  obtain ⟨F, hF⟩ := (h6 x₁ x₂ hW).2 0
  have e := h5 ψ x₁ x₂ F hψ hW hF
  refine ⟨fun z => ψ (z + (max (x₁ 0) (x₂ 0) : ℝ)), slit_translate hψ _, fun c => ?_, fun z hz => ?_, ?_⟩
  · refine (hb (c + max (x₁ 0) (x₂ 0))).subset ?_
    rintro _ ⟨z, ⟨hz, hc⟩, rfl⟩
    exact ⟨_, ⟨(add_mem_S _).2 hz, by simpa using hc⟩, rfl⟩
  · rw [← e z hz]
    have := (hF.reads _ ((add_mem_S (max (x₁ 0) (x₂ 0))).2 hz)).2
    rwa [neg_zero] at this
  · have := hF.free
    rw [neg_zero] at this
    exact freeEnd_congr this fun z hz => (e z (pts_S ▸ hz)).symm

end MoT.S09B2A
