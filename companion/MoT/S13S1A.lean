import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N47_2FinBanGap
import IGBlueprint.Lib.N47_2FinWalDet
import IGBlueprint.Lib.N77_3FinChart
import MoT.S13C0A
import MoT.SrfCut

/-!
# 13.S1, part A: a conformal embedding carries pieces to pieces

`Push`: a map `Φ` from the closure of an open part `O` of the half-plane into the closed half-plane, a homeomorphism onto its image, conformal on
`O`, which carries the walls `B` (as far as they run in the closure of `O`) onto arcs of the walls `B'`, with a change of clock `κ`.
`Push.piece`: then a piece `p` between the walls `B` with domain in `O` goes to a piece between the walls `B'`.
It is used twice: with the chart of a larger piece, and with its inverse.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib

namespace MoT.S13S1

/-- The boundary of a piece lies on its walls. -/
theorem frontier_piece {K : Region} {A : Side → Curve} {p : Piece} (hp : IsPiece K A p) :
    frontier p.U ⊆ (A .left).trace ∪ (A .right).trace := by
  intro z hz
  obtain ⟨⟨hF, hF0, hF1⟩, h0, h1, h2, -⟩ := hp.2 .left
  have hop : IsOpen p.U := hF.1.2.1.1
  rw [hop.frontier_eq] at hz
  obtain ⟨q, hq, h | ⟨t, rfl⟩⟩ := N77_3Fin.over_real hF hz
  · refine Or.inl ⟨p.b .left, ⟨h0.trans h1.le, h2⟩, ?_⟩
    rw [← hF1, ← h, hq]
  · have side : ∀ σ : Side, ∀ x > 0, t = σ.sign * x → z ∈ (A σ).trace := fun σ x hx e => by
      obtain ⟨-, a0, -, a1, -, -, him, hr⟩ := hp.2 σ
      have hu : p.u σ x ∈ Ioo (p.a σ) (p.b σ) := him ▸ mem_image_of_mem _ hx
      exact ⟨p.u σ x, ⟨a0.trans hu.1.le, hu.2.le.trans a1⟩, by rw [← hr x hx, ← e, hq]⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inl (side .left (-t) (by linarith) (by simp [Side.sign]))
    · refine Or.inl ⟨p.a .left, ⟨h0, h1.le.trans h2⟩, ?_⟩
      rw [← hF0, ← hq]; simp [realPt]
    · exact Or.inr (side .right t ht (by simp [Side.sign]))

theorem region_comp {K T U : Region} (hU : IsRegion U) (hK : U ⊆ K) (hd : Disjoint U T) (hf : frontier U ⊆ T) :
    IsComp (K \ T) U := by
  obtain ⟨z, hz, e⟩ := N30_1DiskFiber.isComp_compl_of_frontier_subset hU hd hf
  have hzU : z ∈ U := e ▸ mem_connectedComponentIn hz
  refine ⟨z, ⟨hK hzU, hz⟩, Subset.antisymm ?_ ?_⟩
  · exact hU.2.isPreconnected.subset_connectedComponentIn hzU fun w hw => ⟨hK hw, disjoint_left.1 hd hw⟩
  · conv_rhs => rw [e]
    exact connectedComponentIn_mono _ fun w hw => hw.2

theorem region_half : IsRegion half := N1_2.isRegion_half

/-- See the head of the file. -/
structure Push (Φ : SphereMap) (O : Region) (B B' : Side → Curve) (lo hi : Side → ℝ) (κ : Side → ℝ → ℝ) : Prop where
  sub : O ⊆ half
  cont : ContinuousOn Φ (closure O)
  inj : InjOn Φ (closure O)
  maps : MapsTo Φ O half
  opens : ∀ S ⊆ O, IsOpen S → IsOpen (Φ '' S)
  diff : DifferentiableOn ℂ (localCoord Φ) (pt ⁻¹' O)
  only : ∀ σ, ∀ t ∈ Icc (0 : ℝ) 1, (B σ).run t ∈ closure O → t ∈ Icc (lo σ) (hi σ)
  clock : ∀ σ, Continuous (κ σ)
  mono : ∀ σ, StrictMonoOn (κ σ) (Icc (lo σ) (hi σ))
  into : ∀ σ, MapsTo (κ σ) (Icc (lo σ) (hi σ)) (Icc 0 1)
  run : ∀ σ, ∀ t ∈ Icc (lo σ) (hi σ), Φ ((B σ).run t) = (B' σ).run (κ σ t)
  back : ∀ σ, ∀ t ∈ Icc (0 : ℝ) 1, (B' σ).run t ∈ Φ '' O →
    ∃ r ∈ Icc (0 : ℝ) 1, (B σ).run r ∈ closure O ∧ Φ ((B σ).run r) = (B' σ).run t

namespace Push

variable {Φ : SphereMap} {O : Region} {B B' : Side → Curve} {lo hi : Side → ℝ} {κ : Side → ℝ → ℝ} {p : Piece}

/-- The image of a piece. -/
def image (Φ : SphereMap) (κ : Side → ℝ → ℝ) (p : Piece) : Piece :=
  ⟨Φ '' p.U, Φ ∘ p.F, fun σ => κ σ (p.a σ), fun σ => κ σ (p.b σ), fun σ x => κ σ (p.u σ x)⟩

theorem chart_closure {F : SphereMap} {U : Region} {x y : Sph} (h : ChordChart F U x y) {z : Sph} (hz : z ∈ closure half) :
    F z ∈ closure U :=
  closure_mono h.1.1.2.2.1.mapsTo.image_subset (h.1.2.image_closure (mem_image_of_mem F hz))

/-- The times of a piece in `O` lie in the interval of its wall. -/
theorem times (h : Push Φ O B B' lo hi κ) {K : Region} (hp : IsPiece K B p) (hU : p.U ⊆ O) (σ : Side) :
    p.a σ ∈ Icc (lo σ) (hi σ) ∧ p.b σ ∈ Icc (lo σ) (hi σ) := by
  obtain ⟨hc, a0, a1, a2, -⟩ := hp.2 σ
  have hcl := closure_mono hU
  refine ⟨h.only σ _ ⟨a0, a1.le.trans a2⟩ ?_, h.only σ _ ⟨a0.trans a1.le, a2⟩ ?_⟩
  · rw [← hc.2.1]; exact hcl (chart_closure hc N6_6.pt_zero_mem_closure_half)
  · rw [← hc.2.2]; exact hcl (chart_closure hc N4_5.pole_mem_closure_half)

theorem piece (h : Push Φ O B B' lo hi κ) (hp : IsPiece half B p) (hU : p.U ⊆ O) : IsPiece half B' (image Φ κ p) := by
  have hcl := closure_mono hU
  have hreg : IsRegion p.U := (hp.2 .left).1.1.1.2.1
  have hcU : ContinuousOn Φ (closure p.U) := h.cont.mono hcl
  have hR : IsRegion (Φ '' p.U) := ⟨h.opens _ hU hreg.1, hreg.2.image Φ (hcU.mono subset_closure)⟩
  have hh : Φ '' p.U ⊆ half := (image_mono hU).trans h.maps.image_subset
  refine ⟨region_comp hR hh ?_ ?_, fun σ => ⟨⟨⟨⟨region_half, hR, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · -- the image does not meet the walls
    have hn : ∀ σ, ∀ z ∈ p.U, z ∉ (B σ).trace := fun σ z hz hz' => by
      obtain ⟨w, -, e⟩ := hp.1
      have := (connectedComponentIn_subset _ _ (e ▸ hz)).2
      cases σ
      exacts [this (Or.inl hz'), this (Or.inr hz')]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hw
    have key : ∀ σ, Φ z ∉ (B' σ).trace := by
      rintro σ ⟨t, ht, e⟩
      obtain ⟨r, hr, hr1, hr2⟩ := h.back σ t ht (e ▸ mem_image_of_mem _ (hU hz))
      exact hn σ z hz ⟨r, hr, h.inj hr1 (subset_closure (hU hz)) (hr2.trans e)⟩
    exact hw.elim (key _) (key _)
  · intro z hz
    replace hz : z ∈ frontier (Φ '' p.U) := hz
    rw [hR.1.frontier_eq] at hz
    have hc : closure (Φ '' p.U) ⊆ Φ '' closure p.U :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hcU).isClosed
    obtain ⟨w, hw, rfl⟩ := hc hz.1
    have hw' : w ∉ p.U := fun h' => hz.2 (mem_image_of_mem _ h')
    have key : ∀ σ, w ∈ (B σ).trace → Φ w ∈ (B' σ).trace := by
      rintro σ ⟨t, ht, rfl⟩
      have ht' := h.only σ t ht (hcl hw)
      exact ⟨κ σ t, h.into σ ht', (h.run σ t ht').symm⟩
    exact (frontier_piece hp (by rw [hreg.1.frontier_eq]; exact ⟨hw, hw'⟩)).imp (key _) (key _)
  · exact (h.inj.mono (hU.trans subset_closure)).bijOn_image.comp (hp.2 σ).1.1.1.2.2.1
  · exact (hcU.mono subset_closure).comp (hp.2 σ).1.1.1.2.2.2.1 (hp.2 σ).1.1.1.2.2.1.mapsTo
  · intro z hz _
    have hpU : pole ∉ p.U := fun h' => N17_2Comp.pole_not_mem_half (h.sub (hU h'))
    obtain ⟨l1, d1, b1⟩ := S13C0.chart_fin (hp.2 σ).1 hpU
    have hzH : z ∈ H := S13C0.pt_mem.1 hz
    have hopO : IsOpen (pt ⁻¹' p.U) := hreg.1.preimage OnePoint.continuous_coe
    have h1 := ((h.diff.mono (preimage_mono hU)).comp d1 b1.mapsTo).differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hzH)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with w hw
    show value (Φ (p.F (pt w))) = value (Φ (pt (localCoord p.F w)))
    rw [← l1 w hw]
  · exact hcU.comp (hp.2 σ).1.1.2 fun z hz => chart_closure (hp.2 σ).1 hz
  · show Φ (p.F (pt 0)) = _
    rw [(hp.2 σ).1.2.1]; exact h.run σ _ (h.times hp hU σ).1
  · show Φ (p.F pole) = _
    rw [(hp.2 σ).1.2.2]; exact h.run σ _ (h.times hp hU σ).2
  · obtain ⟨ha, hb⟩ := h.times hp hU σ
    obtain ⟨-, a0, a1, a2, uc, um, ui, ur⟩ := hp.2 σ
    have hI : Icc (p.a σ) (p.b σ) ⊆ Icc (lo σ) (hi σ) := Icc_subset_Icc ha.1 hb.2
    have hu : ∀ x ∈ Ioi (0 : ℝ), p.u σ x ∈ Icc (lo σ) (hi σ) := fun x hx =>
      hI (Ioo_subset_Icc_self (ui ▸ mem_image_of_mem _ hx))
    refine ⟨(h.into σ ha).1, h.mono σ ha hb a1, (h.into σ hb).2, (h.clock σ).comp_continuousOn uc,
      fun x hx y hy hxy => h.mono σ (hu x hx) (hu y hy) (um hx hy hxy), ?_, fun x hx => ?_⟩
    · show (fun x => κ σ (p.u σ x)) '' Ioi 0 = _
      rw [show (fun x => κ σ (p.u σ x)) = κ σ ∘ p.u σ from rfl, image_comp, ui]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨h.mono σ ha (hI (Ioo_subset_Icc_self ht)) ht.1, h.mono σ (hI (Ioo_subset_Icc_self ht)) hb ht.2⟩
      · exact intermediate_value_Ioo a1.le (h.clock σ).continuousOn
    · show Φ (p.F _) = _
      rw [ur x hx]; exact h.run σ _ (hu x hx)

end Push

end MoT.S13S1
