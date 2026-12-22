import IGBlueprint.Lib.N27_4_JointData
import IGBlueprint.Lib.N27_4_JointTips
import IGBlueprint.Lib.N27_4_SlotBoundary

/-! Boundary data of the joint chart at both tips (Node 27.4, card 192). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem joint_boundary {a b : Stage} (ha : InnerStage a) (hb : InnerStage b)
    {u v : ℚ} (hs : ActiveCapSep a b u v) {x y : ℝ} (hxy : x < y)
    (hp : Pasted a.path b.path .right) (hq : Pasted b.path a.path .left)
    (hz : pt (b.η (v : ℝ).toNNReal) ∉ a.path.trace) :
    let s := (u : ℝ).toNNReal
    let t := (v : ℝ).toNNReal
    let f := jointF x y a b s t
    let α := jointAngle x y a b s t
    jointLo a b s t < jointHi a b s t ∧ SlotBoundary a s x f α ∧ SlotBoundary b t y f α := by
  intro s t f α
  obtain ⟨hga, hWa, h0a, hla, hsa, hha, hia⟩ := id ha
  obtain ⟨hgb, hWb, h0b, hlb, hsb, hhb, hib⟩ := id hb
  obtain ⟨l, r, wL, wR, ψ, hlr, hψc, hψb, hψi, hψl, hψr, δ, hδ, ⟨τL, eL, cL, zL⟩, aL,
    ⟨τR, eR, cR, zR⟩, aR⟩ := twoSlit_order_and_zero_winding_of_pasted hxy hga hWa h0a hla hsa hha hia
      hgb hWb h0b hlb hsb hhb hib hp hq hs hz
  have hψb' : BijOn ψ H (H \ fillH (jointSet a b s t)) := hψb
  have hψi' : ∀ w ∈ H, ConformalImage.mapOut (fillH (jointSet a b s t)) (ψ w) = w := hψi
  obtain ⟨-, t1, t2, -⟩ := joint_tips ha hb hs
  have hlo : l = jointLo a b s t := link_tip hψc hψb'.mapsTo hψi' hψl t1
  have hhi : r = jointHi a b s t := link_tip hψc hψb'.mapsTo hψi' hψr t2
  subst hlo
  subst hhi
  have hc : 0 < jointScale x y a b s t := div_pos (sub_pos.2 hlr) (sub_pos.2 hxy)
  have hhull : IsHPHull (fillH (jointSet a b s t)) :=
    (jointSet_data (Ω := Unit) (a := fun _ => a) (b := fun _ => b) measurable_const measurable_const
      (fun _ => ha) (fun _ => hb) s t).2.2.2 ()
  obtain ⟨j1, -, j3, -⟩ := joint_map_spec hhull hc
    (jointLo a b s t - jointScale x y a b s t * x)
  have hmap : MapsTo f H (H \ fillH (jointSet a b s t)) := j3.mapsTo
  have hfψ : ∀ z ∈ H, f z = ψ (((jointScale x y a b s t : ℝ) : ℂ) * z +
      ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)) :=
    link_chart hψb' hψi' hmap j1
  have hcx : jointScale x y a b s t * x + (jointLo a b s t - jointScale x y a b s t * x) =
      jointLo a b s t := by ring
  have hcy : jointScale x y a b s t * y + (jointLo a b s t - jointScale x y a b s t * x) =
      jointHi a b s t := by
    have h1 : jointScale x y a b s t * (y - x) = jointHi a b s t - jointLo a b s t :=
      div_mul_cancel₀ _ (sub_pos.2 hxy).ne'
    linarith
  have ia : a.track s ⊆ jointSet a b s t := fun z hz => Or.inl hz
  have ib : b.track t ⊆ jointSet a b s t := fun z hz => Or.inr hz
  have sL : SlotBoundary a s x f
      (fun z => -(Restart.canonDerivLog (fillH (jointSet a b s t)) (f z)).im) :=
    slot_boundary ha (Real.toNNReal_pos.2 hs.1) (w := wL) (τ := τL)
      (fun z hz => ⟨(hmap hz).1, fun hm => (hmap hz).2 (fillH_mono ia hm)⟩)
      (link_tendsto hc hψc hfψ hcx hψl) hδ
      (fun z hz => (eL hz).trans (congrArg
        (fun p => ConformalImage.mapOut (fillH (a.track s)) p - (wL : ℂ)) (hfψ z hz).symm))
      cL zL
      (fun t' ht' => (aL t' ht').congr' (eventually_mem_nhdsWithin.mono fun z hz => congrArg
        (fun p => (Restart.canonDerivLog (fillH (a.track s)) p).im -
          (Restart.canonDerivLog (fillH (jointSet a b s t)) p).im) (hfψ z hz).symm))
  have sR : SlotBoundary b t y f
      (fun z => -(Restart.canonDerivLog (fillH (jointSet a b s t)) (f z)).im) :=
    slot_boundary hb (Real.toNNReal_pos.2 hs.2.1) (w := wR) (τ := τR)
      (fun z hz => ⟨(hmap hz).1, fun hm => (hmap hz).2 (fillH_mono ib hm)⟩)
      (link_tendsto hc hψc hfψ hcy hψr) hδ
      (fun z hz => (eR hz).trans (congrArg
        (fun p => ConformalImage.mapOut (fillH (b.track t)) p - (wR : ℂ)) (hfψ z hz).symm))
      cR zR
      (fun t' ht' => (aR t' ht').congr' (eventually_mem_nhdsWithin.mono fun z hz => congrArg
        (fun p => (Restart.canonDerivLog (fillH (b.track t)) p).im -
          (Restart.canonDerivLog (fillH (jointSet a b s t)) p).im) (hfψ z hz).symm))
  exact ⟨hlr, sL, sR⟩

end IGBlueprint.Lib.N27_4
