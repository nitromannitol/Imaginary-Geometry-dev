import IGBlueprint.Lib.N60_3FinDefs
import IGBlueprint.Lib.N60_1FinPlc
import IGBlueprint.Lib.N42_1FinGeo
import IGBlueprint.Lib.N47_2FinBanPre

/-!
# Node 60.3: the half-plane near a point off the slit

`near_half`: a point of the closed half-plane has small neighbourhoods whose part in the open half-plane is connected. `near_image`: near an
image off the slit, the open half-plane is in the image of the chart of the slit. `base_free`: the chord does not touch the base of a pocket
beside the band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.N47_2Fin (gaps side_free)
open IGBlueprint.Lib.N60_1Fin (band half_im open_image)

theorem half_open : IsOpen (half : Set Sph) := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H

theorem near_half {q : Sph} (hq : q ∈ closure half) {O : Set Sph} (hO : IsOpen O) (hqO : q ∈ O) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ V ⊆ O ∧ IsPreconnected (V ∩ half) := by
  have key : ∀ (z : ℂ) (O : Set Sph), IsOpen O → pt z ∈ O → ∃ δ > 0, pt '' ball z δ ⊆ O ∧ IsPreconnected (pt '' ball z δ ∩ half) := by
    intro z O hO hz
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage OnePoint.continuous_coe) z hz
    refine ⟨δ, hδ, image_subset_iff.2 hb, ?_⟩
    have : pt '' ball z δ ∩ half = pt '' (ball z δ ∩ H) := (image_inter OnePoint.coe_injective).symm
    rw [this]
    exact (((convex_ball z δ).inter (convex_halfSpace_im_gt 0)).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
  by_cases hp : q = pole
  · subst hp
    have hT := N47_2Fin.turn_exchange
    have hee := N3_2.exchange_exchange
    have h1 : (pt 0 : Sph) ∈ exchange ⁻¹' O := by show exchange (pt 0) ∈ O; rw [← N59_2Fin.exchange_pole, hee]; exact hqO
    obtain ⟨δ, hδ, hb, hc⟩ := key 0 _ (hO.preimage hT.cont) h1
    have hE : ∀ A : Set Sph, exchange ⁻¹' A = exchange '' A := fun A => by
      ext w; exact ⟨fun h => ⟨_, h, hee w⟩, by rintro ⟨v, hv, rfl⟩; show exchange (exchange v) ∈ A; rwa [hee]⟩
    refine ⟨exchange ⁻¹' (pt '' ball 0 δ), (OnePoint.isOpenMap_coe _ isOpen_ball).preimage hT.cont, ?_, ?_, ?_⟩
    · show exchange pole ∈ (pt '' ball 0 δ : Set Sph); rw [N59_2Fin.exchange_pole]; exact ⟨0, mem_ball_self hδ, rfl⟩
    · intro w hw; have := hb hw; show w ∈ O; rw [← hee w]; exact this
    · have : exchange ⁻¹' (pt '' ball 0 δ) ∩ half = exchange '' (pt '' ball 0 δ ∩ half) := by
        rw [hE, image_inter hT.inj, hT.image]
      rw [this]; exact hc.image _ hT.cont.continuousOn
  · obtain ⟨z, rfl⟩ : ∃ z, q = pt z := by
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hp
      | coe z => exact ⟨z, rfl⟩
    obtain ⟨δ, hδ, hb, hc⟩ := key z O hO hqO
    exact ⟨_, OnePoint.isOpenMap_coe _ isOpen_ball, ⟨z, mem_ball_self hδ, rfl⟩, hb, hc⟩

theorem near_image {φ : SphereMap} {q : Curve} (hg : N42_1Fin.Geo φ q) (hol : DifferentiableOn ℂ (localCoord φ) H) {ζ : Sph}
    (hζ : ζ ∈ closure half) (hn : φ ζ ∉ q.trace) : ∃ V, IsOpen V ∧ φ ζ ∈ V ∧ V ∩ half ⊆ φ '' half := by
  obtain ⟨V, hV, hζV, hVq, hc⟩ := near_half (hg.maps hζ) (N9_8.isClosed_trace q).isOpen_compl hn
  refine ⟨V, hV, hζV, ?_⟩
  have hio : IsOpen (φ '' half) := open_image hg.inj (fun z hz => (hg.up hz).1) hol
  have himg : IsClosed (φ '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hg.cont).isClosed
  obtain ⟨w, hwV, hw⟩ : (V ∩ φ '' half).Nonempty :=
    mem_closure_iff.1 ((hg.cont ζ hζ).mono subset_closure |>.mem_closure_image hζ) V hV hζV
  have hwh : w ∈ half := by obtain ⟨v, hv, rfl⟩ := hw; exact (hg.up hv).1
  refine hc.subset_of_closure_inter_subset hio ⟨w, ⟨hwV, hwh⟩, hw⟩ ?_
  rintro v ⟨hv, hvV, hvh⟩
  obtain ⟨ξ, hξ, rfl⟩ := himg.closure_subset_iff.2 (image_mono subset_closure) hv
  rcases N5_2Fin.closure_half_cases' hξ with h | rfl | ⟨x, rfl⟩
  · exact mem_image_of_mem _ h
  · rw [hg.inf] at hvh; exact absurd hvh N17_2Comp.pole_not_mem_half
  · by_cases hx : x = 0
    · refine absurd ?_ (hVq hvV)
      rw [hx, N7_3Fin.realPt_zero, hg.tip]; exact N9_8.run_mem_trace q 1
    · obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
        rcases N4_5H.ray_cases .left hx with h | h; exacts [⟨_, h⟩, ⟨_, h⟩]
      rcases hg.bd s x hs with h | ⟨y, -, h⟩
      · exact absurd h (hVq hvV)
      · rw [h] at hvh; exact absurd hvh (N4_5B.realPt_mem_frontier y).2

theorem near_turn {φ g : SphereMap} (hT : N47_2Fin.Turn g) {p : Sph} (h : ∃ V, IsOpen V ∧ p ∈ V ∧ V ∩ half ⊆ φ '' half) :
    ∃ V, IsOpen V ∧ g p ∈ V ∧ V ∩ half ⊆ (g ∘ φ) '' half := by
  obtain ⟨V, hV, hp, hs⟩ := h
  refine ⟨(g '' Vᶜ)ᶜ, (hV.isClosed_compl.isCompact.image hT.cont).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨v, hv, e⟩; exact hv (hT.inj e ▸ hp)
  · rintro w ⟨hw, hwh⟩
    obtain ⟨v, hv, rfl⟩ := hT.image.ge hwh
    have hvV : v ∈ V := by_contra fun h => hw ⟨v, h, rfl⟩
    obtain ⟨ξ, hξ, rfl⟩ := hs ⟨hvV, hv⟩
    exact ⟨ξ, hξ, rfl⟩

theorem seen_of_off {φ : SphereMap} {q : Curve} {ζ : Sph} (hζ : ζ ∈ closure half) (hn : φ ζ ∉ q.trace) : ζ ∈ N42_1Fin.Seen φ q := by
  rcases N5_2Fin.closure_half_cases' hζ with h | rfl | ⟨x, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl rfl)
  · by_cases hx : x = 0
    · exact Or.inr (Or.inr (Or.inl (by rw [hx, N7_3Fin.realPt_zero])))
    · rcases N4_5H.ray_cases .left hx with h | h
      exacts [Or.inr (Or.inr (Or.inr ⟨_, x, h, rfl, hn⟩)), Or.inr (Or.inr (Or.inr ⟨_, x, h, rfl, hn⟩))]

/-- The chord does not touch the base of a pocket beside the band. -/
theorem base_free {Z : BankPair} {Y : Curve} (hZ : frontierOrder (Z .left) (Z .right) Y) {s : Side} {p : Pocket} (hp : p.ofChord (Z s))
    (hs : p.side = s) {ζ : Sph} (hζ : ζ ∈ p.base) : ζ ∉ Y.trace := by
  intro hY
  obtain ⟨b, hb, rfl⟩ := hp.2.2.2.2.2.1 hζ
  have hbZ : realPt b ∉ (Z s).trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hζ
  have hbc : realPt b ∉ (Z .left).trace ∩ (Z .right).trace := fun h => hbZ (by cases s; exacts [h.1, h.2])
  obtain ⟨C, ⟨hC, hcl, -⟩, -⟩ := hZ.2.2.2.2.2.2.2.2.2.2.2.2 _ ⟨hY, hbc⟩
  have hc : IsClosed (Z s).finiteTrace := N47_2Fin.closed_fin _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hc.isOpen_compl (b : ℂ) hbZ
  have hdis : ball (b : ℂ) δ ∩ (Z s).finiteTrace = ∅ := by
    rw [← disjoint_iff_inter_eq_empty]; exact disjoint_left.2 fun w hw h1 => hball hw h1
  obtain ⟨w, hw, hwC⟩ := mem_closure_iff.1 hcl (pt '' ball (b : ℂ) δ) (OnePoint.isOpenMap_coe _ isOpen_ball) ⟨b, mem_ball_self hδ, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hw
  have hzh : z ∈ QuantumZipper.H := by
    obtain ⟨v, hv, e⟩ := (N47_2Fin.gap_sub hC).1 hwC; rwa [← OnePoint.coe_injective e]
  refine side_free hZ (z := z) ?_ (Or.inl (mem_biUnion (x := C) hC hwC))
  subst hs
  cases h : p.side with
  | left =>
    rw [h] at hb hbZ hdis
    have hb' : b < 0 := by have : 0 < Side.left.sign * b := hb; simp [Side.sign] at this; exact this
    exact Or.inr (GW4BarrierSelf.mem_leftSideOf_of_near hb' hbZ hdis ⟨hz, hzh⟩)
  | right =>
    rw [h] at hb hbZ hdis
    have hb' : 0 < b := by have : 0 < Side.right.sign * b := hb; simpa [Side.sign] using this
    exact Or.inl (GW4BarrierSelf.mem_rightSideOf_of_near hb' hbZ hdis ⟨hz, hzh⟩)

end IGBlueprint.Lib.N60_3Fin
