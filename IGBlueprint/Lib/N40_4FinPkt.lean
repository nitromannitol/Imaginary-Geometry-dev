import IGBlueprint.Lib.N48_1FinPocket
import IGBlueprint.Lib.N40_4FinPrt

/-!
# Node 40.4: a component of the gap between two rays is a right pocket of the crossing of the upper ray

`pocket_over`: in a lens `l` of the lower ray `a`, the component of the gap between `a` and `c` at a point of the lens is the
image of a pocket on the right side of the crossing of `c`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N48_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident

variable {p : Seed} {θ ψ : ℝ} {a c : PlaneRay} {l : Lens}

/-- A point of the closed chart on the second line is a point of the crossing. -/
theorem of_line (hP : Pair p θ ψ a c) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {z : ℂ} {u : ℝ} (hz : z ∈ closure H \ {0}) (h : c.tipLog u = l.liftMap z) : pt z ∈ (l.transit p ψ c.sequence).trace := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  have hu : u ∈ timesIn l c := ⟨z, hz, h.symm⟩
  obtain ⟨v, hv, he⟩ := T.ex_time hu
  have h1 := T.pos_eq hv
  obtain ⟨h2, h3⟩ := Trip.pos_spec hu
  rw [he] at h1
  have h4 : posIn l c u = z := T.ok.inj h2 hz (h3.trans h)
  refine ⟨v, Ioo_subset_Icc_self hv, ?_⟩
  have h5 : (l.traversal (sheets p ψ c.sequence 0).packedLine).run v ≠ pole := fun h6 => by
    refine h2.2 ?_
    rw [h1, Function.comp_apply, h6]; rfl
  show (l.traversal (sheets p ψ c.sequence 0).packedLine).run v = pt z
  rw [← h4, h1, Function.comp_apply, N4_5.pt_value' h5]

/-- A point of the crossing is on the second line. -/
theorem to_line (hP : Pair p θ ψ a c) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {z : ℂ} (hz : z ≠ 0) (h : pt z ∈ (l.transit p ψ c.sequence).trace) : ∃ u, c.tipLog u = l.liftMap z := by
  have hG := crossing_good hP hl
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  obtain ⟨t, ht, he⟩ := h
  have h0 : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h1 => ?_⟩
    · have h2 : (l.transit p ψ c.sequence).run 0 = pt 0 := hG.2.1
      rw [h0, he] at h2
      exact hz (OnePoint.coe_injective h2)
    · have h2 : (l.transit p ψ c.sequence).run 1 = pole := hG.2.2.1
      rw [← h1, he] at h2
      exact absurd h2 (OnePoint.coe_ne_infty _)
  refine ⟨lt (χ t), ?_⟩
  have h1 := T.trav.lift t h0
  rw [Function.comp_apply, show (l.traversal (sheets p ψ c.sequence 0).packedLine).run t = pt z from he, T.pos] at h1
  exact h1.symm

/-- Off the third line, a connected set which meets the lower side is in it. -/
theorem down_of_mem {f : ℝ → ℂ} (hf : ProperLine f) {V : Set ℂ} (hV : IsPreconnected V) (hd : ∀ z ∈ V, z ∉ range f) {z₀ : ℂ}
    (h0 : z₀ ∈ V) (h1 : z₀ ∈ downSet f) : V ⊆ downSet f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides'
  exact hV.subset_right_of_subset_union hU hD hdis (fun z hz => by rw [hcov]; exact hd z hz) ⟨z₀, h0, h1⟩

theorem connected_image_inv (hL : LiftOK l) {W : Set ℂ} (hW : IsPreconnected W) (hWl : W ⊆ points l.dom) :
    IsPreconnected {ζ | ζ ∈ H ∧ l.liftMap ζ ∈ W} := by
  have hb : BijOn l.liftMap H (points l.dom) := ⟨hL.maps, hL.inj.mono H_sub, hL.surj⟩
  obtain ⟨hid, hib⟩ := InteractingSLE.isConformalBijection_invFunOn N29_8Plane.isOpen_Hp ⟨hL.diff, hb⟩
  have h1 := hW.image _ (hid.continuousOn.mono hWl)
  convert h1 using 1
  ext ζ
  constructor
  · rintro ⟨h2, h3⟩; exact ⟨_, h3, hb.injOn.leftInvOn_invFunOn h2⟩
  · rintro ⟨w, hw, rfl⟩
    have h2 := hb.surjOn (hWl hw)
    exact ⟨Function.invFunOn_mem h2, by rw [Function.invFunOn_eq h2]; exact hw⟩

/-- **A component of the gap is a right pocket of the crossing of the upper ray.** -/
theorem pocket_over (hP : Pair p θ ψ a c) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {z₀ : ℂ} (hz : z₀ ∈ Gap a.tipLog c.tipLog) (hin : z₀ ∈ points l.dom) :
    ∃ v : Pocket, v.ofChord (l.transit p ψ c.sequence) ∧ v.side = .right ∧
      l.liftMap '' points v.dom = connectedComponentIn (Gap a.tipLog c.tipLog) z₀ := by
  have hA := hP.old.line
  have hC := hP.new.line
  obtain ⟨hL, τ, σ, M⟩ := exists_cellmap hP.old p θ hl
  have hG := crossing_good hP hl
  obtain ⟨ζ₀, hζ, rfl⟩ := hL.surj hin
  have hdom : points l.dom ⊆ Gap a.tipLog (deck 1 ∘ a.tipLog) := by
    obtain ⟨x, -, hU⟩ := hl.2.1
    rw [hU, ← gap_sheets hP.old p θ]; exact connectedComponentIn_subset _ _
  -- the pocket at the point
  have hn : pt ζ₀ ∉ (l.transit p ψ c.sequence).trace := fun h => by
    obtain ⟨u, hu⟩ := to_line hP hl (H_sub hζ).2 h
    exact (range_notMem_sides hC u).2 (hu ▸ hz.2)
  obtain ⟨v, hv, hvm⟩ := N5_3Fin.exists_pocket_at hG ⟨N4_5.pt_mem_half hζ, hn⟩
  have hv0 : ζ₀ ∈ points v.dom := by
    obtain ⟨w, hw, he⟩ := hvm; rwa [← OnePoint.coe_injective he]
  have hsub := N9_8.dom_subset hv
  have hcomp : points v.dom = connectedComponentIn (H \ (l.transit p ψ c.sequence).finiteTrace) ζ₀ := by
    obtain ⟨w, -, hw⟩ := hv.2.2.2.1
    rw [hw] at hv0 ⊢
    exact connectedComponentIn_eq hv0
  -- the image is in the gap
  have hVc : IsPreconnected (l.liftMap '' points v.dom) := by
    rw [hcomp]
    exact isPreconnected_connectedComponentIn.image _
      (hL.cont.mono ((connectedComponentIn_subset _ _).trans fun z hz => H_sub hz.1))
  have hVd : l.liftMap '' points v.dom ⊆ downSet c.tipLog := by
    refine down_of_mem hC hVc ?_ (mem_image_of_mem _ hv0) hz.2
    rintro _ ⟨ζ, hm, rfl⟩ ⟨u, hu⟩
    exact (hsub hm).2 (of_line hP hl (H_sub (hsub hm).1) hu)
  have hVg : l.liftMap '' points v.dom ⊆ Gap a.tipLog c.tipLog := fun z hz' => by
    refine ⟨?_, hVd hz'⟩
    obtain ⟨ζ, hm, rfl⟩ := hz'
    exact (hdom (hL.maps (hsub hm).1)).1
  refine ⟨v, hv, ?_, (hVc.subset_connectedComponentIn (mem_image_of_mem _ hv0) hVg).antisymm ?_⟩
  · -- the side
    rcases hs : v.side with _ | _
    swap
    · rfl
    exfalso
    have hray : (-1 : ℝ) ∈ v.side.ray := hs ▸ mem_ray.2.2 (by norm_num)
    have hy : v.atReal (-1) < 0 := mem_ray.2.1 (hs ▸ (N5_3Fin.coord_base hv hray).2.2)
    have hb := N5_3Fin.base_coord hv hray
    have hcl : ((v.atReal (-1) : ℝ) : ℂ) ∈ closure (points v.dom) := by
      have h1 := N6_6Region.base_closure hv hb
      have h2 : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
      rw [h2.closure_eq_preimage_closure_image]; exact h1
    have hcl' : l.liftMap ((v.atReal (-1) : ℝ) : ℂ) ∈ closure (l.liftMap '' points v.dom) :=
      ((hL.cont _ (real_mem hy.ne)).mono fun z hz => H_sub (hsub hz).1).mem_closure_image hcl
    have e1 := M.wall.left _ hy
    have n1 := (mem_closure_downSet hC).1 (closure_mono hVd hcl')
    have n2 : l.liftMap ((v.atReal (-1) : ℝ) : ℂ) ∉ downSet c.tipLog := by
      rw [e1]; exact hP.below.2.up (N29_7Fin.properLine_deck hP.old) _
    obtain ⟨u, hu⟩ := mem_range_of_notMem hC n1 n2
    exact disjoint_left.1 hv.2.2.2.2.2.2.1 hb (of_line hP hl (real_mem hy.ne) hu)
  · -- the component is in the image
    have hWl : connectedComponentIn (Gap a.tipLog c.tipLog) (l.liftMap ζ₀) ⊆ points l.dom := by
      obtain ⟨x, -, hU⟩ := hl.2.1
      have h1 : points l.dom = connectedComponentIn (Gap a.tipLog (deck 1 ∘ a.tipLog)) (l.liftMap ζ₀) := by
        rw [gap_sheets hP.old p θ] at hU
        rw [hU] at hin ⊢
        exact connectedComponentIn_eq hin
      rw [h1]
      exact connectedComponentIn_mono _ (show Gap a.tipLog c.tipLog ⊆ _ from fun _ h => ⟨h.1, hP.below.2.1 h.2⟩)
    have h1 := connected_image_inv hL isPreconnected_connectedComponentIn hWl
    have h2 := h1.subset_connectedComponentIn (F := H \ (l.transit p ψ c.sequence).finiteTrace)
      (show ζ₀ ∈ {ζ | ζ ∈ H ∧ l.liftMap ζ ∈ connectedComponentIn (Gap a.tipLog c.tipLog) (l.liftMap ζ₀)} from
        ⟨hζ, mem_connectedComponentIn hz⟩) fun ζ hζ' => ⟨hζ'.1, fun h => by
        obtain ⟨u, hu⟩ := to_line hP hl (H_sub hζ'.1).2 h
        exact (range_notMem_sides hC u).2 (hu ▸ (connectedComponentIn_subset _ _ hζ'.2).2)⟩
    intro w hw
    obtain ⟨ζ, hζ', rfl⟩ := hL.surj (hWl hw)
    exact ⟨ζ, by rw [hcomp]; exact h2 ⟨hζ', hw⟩, rfl⟩

end IGBlueprint.Lib.N40_4Fin
