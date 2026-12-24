import IGBlueprint.Lib.N79_1FedSrpArc
import IGBlueprint.Lib.N79_1FedStyFre
import IGBlueprint.Lib.N79_1FedRepEnd

/-!
# `follows_edge` of node 79.1, the stay at a repeated contact: the assembly

`stayHold_of : TurnAfter → RawSide → TurnSide → PathSide → StayRepeatHold`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1PosSta (edgeWord)
open IGBlueprint.Lib.N79_1Edge (rot rot_simple)
open IGBlueprint.Lib.N79_1Pos (subarc_eq)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf ae_lineIn edgeLine_rot)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x : ℝ}

/-- The finite part of a curve which does not go through `∞`. -/
theorem finite_image {C : Curve} (hC : ∀ s ∈ Icc (0:ℝ) 1, C.run s = pt (value (C.run s))) :
    C.finiteTrace = (fun s => value (C.run s)) '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨s, hs, e⟩
    exact ⟨s, hs, by show value (C.run s) = z; rw [e]; rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, hC s hs⟩

theorem value_cont {C : Curve} (hC : ∀ s ∈ Icc (0:ℝ) 1, C.run s = pt (value (C.run s))) : ContinuousOn (fun s => value (C.run s)) (Icc 0 1) :=
  OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2
    ((N17_2Window.continuous_run C).continuousOn.congr fun s hs => (hC s hs).symm)

theorem value_inj {C : Curve} (hs : C.Simple) (hC : ∀ s ∈ Icc (0:ℝ) 1, C.run s = pt (value (C.run s))) : InjOn (fun s => value (C.run s)) (Icc 0 1) :=
  fun s h1 s' h2 e => hs h1 h2 (by rw [hC s h1, hC s' h2]; exact congrArg pt e)

/-- The line of the edge is a simple curve in the closed right half-plane. -/
theorem edge_closed {c ε y : ℝ} {h : Fld I.window} (H : InHalf c ε y (lineIn p I false c ε y (I.edgeField p h c ε))) :
    (I.edgeLine p false c ε y h).Simple ∧ ∀ s ∈ Icc (0:ℝ) 1, (I.edgeLine p false c ε y h).run s = pt (value ((I.edgeLine p false c ε y h).run s)) ∧
      0 ≤ (value ((I.edgeLine p false c ε y h).run s)).re := by
  rw [edgeLine_rot H]
  refine ⟨rot_simple H.simple, fun s hs => ?_⟩
  set C := lineIn p I false c ε y (I.edgeField p h c ε) with hC
  obtain ⟨φ, -, hφ, -, -, hr⟩ := N79_1Edge.exists_rot_clock H.simple
  obtain ⟨u, hu⟩ := hφ ⟨s, hs⟩
  have h1 := hr u
  have hux : ((φ u : unitInterval) : ℝ) = s := congrArg Subtype.val hu
  rw [hux] at h1
  have hm : C.run u ∈ C.trace := ⟨u, u.2, rfl⟩
  obtain ⟨z, e, hz⟩ := N79_1Clo.half_mem (H.half hm) (N79_1Clo.half_ne (H.near hm))
  rw [h1, e, N79_1Edge.rot_pt]
  refine ⟨rfl, ?_⟩
  show 0 ≤ (-Complex.I * z).re
  simpa using hz

/-- **The stay at a repeated contact**, before which all contacts are good, from the four parts. -/
theorem stayHold_of (h1 : TurnAfter) (h2 : RawSide) (h3 : TurnSide) (h4 : PathSide) : StayRepeatHold := by
  intro p I hp hI hs ht x hx L hL
  have hline : ∀ᵐ w ∂L (refWord p I), ∀ c ε y : ℚ, OkT p I (mid I x) c ε y →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
        InHalf c ε y (lineIn p I false c ε y (I.edgeField p h c ε)) := by
    simp only [ae_all_iff]
    intro c ε y hO
    have hW : (edgeWord p I false c ε y).ready := hO.ready
    exact edge_transfer_ref hp hI hs ht hx hL hO.pos hO.small hO.lt (P := fun k => InHalf c ε y (lineIn p I false c ε y k)) (ae_lineIn hp hO.near hW)
  filter_upwards [h1 p I hp hI hs ht x hx L hL, h2 p I hp hI hs ht x hx L hL, h3 p I hp hI hs ht x hx L hL, h4 p I hp hI hs ht x hx L hL, hline]
    with w k1 k2 k3 k4 k5 A hA h hh c ε y hO a t ha hat ht1 hb hf hpast hd hsub
  obtain ⟨hEs, hEv⟩ := edge_closed (k5 c ε y hO h hh)
  set E := I.edgeLine p false c ε y h with hE
  obtain ⟨q, τ, hq, hqτ, hτ, e⟩ := subarc_eq hA.1 ha.le hat ht1.le hsub
  have hEt : E.run τ = A.run t := by
    have h5 := congrArg Curve.finish e
    rwa [N31_6.finish_part, N31_6.finish_part] at h5
  have hR : AtRepeat p I x h A c ε y a t τ := ⟨hO, ha, hat, ht1, hb, hf, hpast, hd, hsub, ⟨hq.trans_lt hqτ, hτ⟩, hEt⟩
  obtain ⟨hτ1, r₁, hr₁, δ₁, hδ₁, g1⟩ := k2 A hA h hh c ε y a t τ hR (k1 A hA h hh c ε y a t τ hR)
  obtain ⟨r₂, hr₂, δ₂, hδ₂, g2⟩ := k4 A hA h hh c ε y a t τ hR (k3 A hA h hh c ε y a t τ hR)
  -- the two curves in the plane
  have hAp : ∀ s ∈ Icc (0:ℝ) 1, A.run s = pt (value (A.run s)) := fun s hs => line_pt hA hs
  have hEp : ∀ s ∈ Icc (0:ℝ) 1, E.run s = pt (value (E.run s)) := fun s hs => (hEv s hs).1
  rw [finite_image hEp] at g1
  rw [finite_image hAp] at g2
  have hAE : ∀ u ∈ Icc a t, value (A.run u) ∈ (fun s => value (E.run s)) '' Icc 0 1 := fun u hu => by
    have h6 : E.run '' Icc q τ = A.run '' Icc a t := by
      rw [← N15_1.trace_part E hq hqτ.le hτ, ← N15_1.trace_part A ha.le hat.le ht1.le, e]
    obtain ⟨σ, hσ, e2⟩ : A.run u ∈ E.run '' Icc q τ := h6 ▸ ⟨u, hu, rfl⟩
    exact ⟨σ, ⟨hq.trans hσ.1, hσ.2.trans hτ⟩, congrArg value e2⟩
  obtain ⟨w0, hw0, e0⟩ := hb
  have h0 : (value (A.run t)).re = 0 := by rw [← e0]; exact hw0
  obtain ⟨δ, hδ, h7⟩ := rest_in (A := fun s => value (A.run s)) (E := fun s => value (E.run s)) (value_cont hAp) (value_inj hA.1 hAp) (value_cont hEp)
    (value_inj hEs hEp) ha hat ht1 ⟨hq.trans_lt hqτ, hτ1⟩ (congrArg value hEt) h0 (fun s hs => (hEv s hs).2) hAE ⟨r₁, hr₁, δ₁, hδ₁, g1⟩ ⟨r₂, hr₂, δ₂, hδ₂, g2⟩
  refine goes_of_in hA.1 hEs ha.le hat ht1 hq hqτ hτ1 e ⟨min δ (1 - τ), lt_min hδ (by linarith), fun σ hσ => ?_⟩
  have h8 := (min_le_left δ (1 - τ))
  have h9 := (min_le_right δ (1 - τ))
  obtain ⟨u, hu, e3⟩ := h7 σ ⟨hσ.1, by linarith [hσ.2]⟩
  refine ⟨u, hu, ?_⟩
  rw [hAp u hu, hEp σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩]
  exact congrArg pt e3

/-- The exact text of `StayRepeatStep` is stronger than what is used. -/
theorem stayHold_of_repeat (h : StayRepeatStep) : StayRepeatHold := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [h p I hp hI hs ht x hx L hL] with w k A hA h hh c ε y hO a t ha hat ht1 hb hf _ hd hsub
  exact k A hA h hh c ε y hO a t ha hat ht1 ⟨hb, hf⟩ hd hsub

end IGBlueprint.Lib.N79_1Fed
