import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_3BoundsDefs
import IGBlueprint.Lib.N27_3_CrossOutcome
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N27_3_GateUpper
import IGBlueprint.Lib.N27_3_FinishShore
import IGBlueprint.Lib.N27_4_Actual

/-! The links of the bounds half of node 27.3: the strict gap bounds from the
countable list of shore readers, and the gate outcomes from the strict bounds. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

variable {k : ℝ}

theorem strictBounds_of (hk : flowing k)
    (hshore : ∀ g : GatePair, g.valid k → ∃ L : Set Shore, L.Countable ∧
      ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
        weightAt k g e ≤ crit k → ∃ p ∈ L, ReadsBank k g h e t p) :
    Typical k (fun g => {h | BoundedGap k g h}) := by
  intro g hg
  obtain ⟨L,hL,ha⟩ := hshore g hg
  letI : Countable L := hL.to_subtype
  have hall := (ae_all_iff (μ := g.steps.law) (ι := ↥L)).2 (fun p : L =>
    (finishShore hk g hg p.val .left).and (finishShore hk g hg p.val .right))
  filter_upwards [ha, hall, gateUpper hk g hg] with h hA hF hU
  intro e T s t hor
  refine ⟨?_, hU e T s t hor⟩
  change crit k < weightAt k g e
  by_contra! hm
  obtain ⟨p,hp,hread⟩ := hA e T s t hor hm
  have hf := hF ⟨p,hp⟩
  obtain ⟨f,hj,hs,hn⟩ := (show ∃ f : HField,
      restrictField p.W f = p.J (p.R h,h) ∧ (p.R h,f) ∈ p.S ∧
      (weightAt k g e ≤ crit k → ∀ y : ℝ, p.side.sign * p.x < p.side.sign * y →
        realPt y ∉ (graphPath k (p.word (weightAt k g e)) f).trace) from by
    cases e
    · exact hf.1 t hread
    · exact hf.2 t hread)
  obtain ⟨_,_,_,_,⟨y,hy,hl⟩,hc⟩ := hread
  exact hn hm y hy (closedLanding _ hor.2.2.1.1 hl (hc f hs hj))

theorem gates (hk : flowing k) (hb : Typical k (fun g => {h | BoundedGap k g h})) :
    Typical k (fun g => {h | BoundedGap k g h ∧ Outcomes k g h}) := by
  intro g hg
  have h4 : ∀ᵐ h ∂g.steps.law, ∀ e : Side, g.ordered k e →
      (g.first k h).gateOrder (g.second k h) k e (g.height k) (fun _ => ∅) := by
    have h1 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e →
        (g.first k h).gateOrder (g.second k h) k e (g.height k) (fun _ => ∅) := by
      intro e
      by_cases he : g.ordered k e
      · exact ((N27_4.n27_4_actual k e g hk he).2 (fun _ => ∅) (fun _ => isClosed_empty)).mono
          fun _ h _ => h
      · exact ae_of_all _ fun _ h => (he h).elim
    filter_upwards [h1 .left, h1 .right] with h hl hr e
    cases e
    exacts [hl, hr]
  filter_upwards [hb g hg, h4, ae_cross_outcome hk g hg, ae_match_outcome hk g hg]
    with h hbd ho hc hm
  refine ⟨hbd, fun e T s t hor => ⟨fun hD => ?_, fun hD => hm e T s t hor hD, fun hD => ?_⟩⟩
  · have hlam : 0 < lam k := by
      show 0 < Real.pi / Real.sqrt k
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
    have hlow := (hbd e T s t hor).1
    refine hc e T s t hor hD ?_
    have : k / 2 - 2 < e.sign * g.height k / lam k := by
      unfold crit at hlow
      linarith
    rw [lt_div_iff₀ hlam] at this
    linarith
  · exact ho e ⟨hg, hor.1, hD⟩



end IGBlueprint.Lib.N27_3

