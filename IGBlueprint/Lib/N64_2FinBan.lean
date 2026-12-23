import IGBlueprint.Lib.N64_2FinTyp
import IGBlueprint.Lib.N47_2FinBan

/-!
# Node 64.2: the band of the frame

`no_isle`: a component of the outside of the band in the half-plane has a real boundary point off the band. **`bandStep : BandStep`**: the band of
the two walks in the disc (`band_pre`, `pre_map`, `ordered_of`, `fill_of` of 47.2, for the identity in place of the chart of a slit).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw InteractingSLE.Theorem14

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField}

local notation "QH" => QuantumZipper.H

/-- **No island** outside a closed band in the half-plane. -/
theorem no_isle {Z : BankPair} {Y : Curve} {V : Set Sph} (h : frontierOrder (Z .left) (Z .right) Y)
    (hVo : IsOpen V) (hVh : V ⊆ half) (hVn : V.Nonempty) (hVB : Disjoint V ((⋃ C ∈ gaps Z, C.U) ∪ Z.rim))
    (hVc : closure V ⊆ V ∪ ((⋃ C ∈ gaps Z, C.U) ∪ Z.rim)) : False := by
  set F := (⋃ C ∈ gaps Z, C.U) ∪ Z.rim with hF
  have hw := walls h
  have hfr : ∀ {x}, x ∈ frontier V → x ∈ F := fun {x} hx => by
    rw [hVo.frontier_eq] at hx; exact (hVc hx.1).resolve_left hx.2
  obtain ⟨_, hv⟩ := hVn
  obtain ⟨z₀, hz₀, rfl⟩ := hVh hv
  have hz₀F : pt z₀ ∉ F := fun h1 => disjoint_left.1 hVB hv h1
  have main : ∀ (c : Curve) (x : ℝ), realPt x ∉ Z.rim → z₀ ∈ QH \ c.finiteTrace →
      (x : ℂ) ∈ closure (connectedComponentIn (QH \ c.finiteTrace) z₀) →
      (∀ w ∈ connectedComponentIn (QH \ c.finiteTrace) z₀, pt w ∉ F) → False := by
    intro c x hx hzc hxc hWF
    set W := connectedComponentIn (QH \ c.finiteTrace) z₀ with hW
    have hWp : IsPreconnected (pt '' W) := isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
    have hWV : pt '' W ⊆ V := N14_1.subset_of_frontier hWp hVo (by
      rintro _ ⟨v, hv, rfl⟩ hf; exact hWF v hv (hfr hf)) ⟨pt z₀, mem_image_of_mem _ (mem_connectedComponentIn hzc), hv⟩
    have h1 : realPt x ∈ closure V := closure_mono hWV (mem_closure_pt.2 hxc)
    rcases hVc h1 with h2 | h2 | h2
    · exact N7_3Fin.realPt_not_half x (hVh h2)
    · obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 h2
      exact N7_3Fin.realPt_not_half x ((gap_sub hC).1 h3)
    · exact hx h2
  rcases beside h hz₀ (fun h1 => hz₀F (Or.inl h1)) fun h1 => hz₀F (Or.inr h1) with hs | hs
  · obtain ⟨h1, x, hx, hxR, hxc⟩ := id hs
    exact main (Z .right) x (fun h2 => h2.elim (hw.pos x hx hxR) hxR) h1 hxc fun w hw' => side_free h (Or.inl (comp_right hs hw'))
  · obtain ⟨h1, x, hx, hxR, hxc⟩ := id hs
    exact main (Z .left) x (fun h2 => h2.elim hxR (hw.neg x hx hxR)) h1 hxc fun w hw' => side_free h (Or.inr (comp_left hs hw'))

/-! ### The chart of the disc -/

theorem out_strip : StripChart (roundOut Complex.I) disc (roundOut Complex.I (pt 0)) (roundOut Complex.I pole) := by
  have h1 := N15_7Fin.chart_exchange (strip_roundIn I_mem)
  have e1 : roundOut Complex.I (pt 0) = roundIn Complex.I pole := congrArg _ N59_2Fin.exchange_zero
  have e2 : roundOut Complex.I pole = roundIn Complex.I (pt 0) := congrArg _ N59_2Fin.exchange_pole
  rw [e1, e2]
  exact h1

namespace Typ

variable (h : Typ K w e g)
include h

/-- The chord from the pole to the tip. -/
theorem crd_chord : halfChord (crd K w e g) := by
  obtain ⟨a, h3, h4⟩ := h.tri.nice
  rw [← h4]; exact h3.halfChord

theorem ord : frontierOrder ((TargetFrame.mk K w e g).walks .left) ((TargetFrame.mk K w e g).walks .right) ((crd K w e g).map exchange) :=
  h.tri.order

theorem back : ((crd K w e g).map exchange).start = pole ∧ ((crd K w e g).map exchange).finish = pt 0 := by
  obtain ⟨σ, hσ⟩ := exists_seen (c := crd K w e g) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
  exact ⟨by rw [hσ.start, h.crd_chord.1, N59_2Fin.exchange_zero], by rw [hσ.finish, h.crd_chord.2.1, N59_2Fin.exchange_pole]⟩

theorem pre : Pre (TargetFrame.mk K w e g).walks (gaps (TargetFrame.mk K w e g).walks) ((crd K w e g).map exchange) :=
  band_pre h.ord h.back.1 h.back.2

theorem closed_half : (TargetFrame.mk K w e g).walks.closed ⊆ closure half := by
  rw [closed_eq h.pre]
  exact union_subset (iUnion₂_subset fun C hC => (gap_sub hC).1.trans subset_closure) (union_subset h.tri.hL.2.2 h.tri.hR.2.2)

theorem emb : Emb (roundOut Complex.I) (TargetFrame.mk K w e g).walks (gaps (TargetFrame.mk K w e g).walks) := by
  refine ⟨out_strip.1.1.2.mono h.closed_half, out_strip.2.mono h.closed_half, fun C hC h1 => N17_2Comp.pole_not_mem_half ((gap_sub hC).1 h1),
    fun C hC z hz => ?_⟩
  have h1 := (gap_sub hC).1 hz
  have h2 : roundOut Complex.I (pt z) ≠ pole := fun e1 => by
    have := out_strip.1.1.1.2.2.1.mapsTo h1
    rw [e1] at this
    exact pole_cdisc (subset_closure this)
  exact ⟨h2, out_strip.1.1.1.2.2.2.2 _ h1 h2⟩

/-- The path in the disc. -/
theorem y_eq : (TargetFrame.mk K w e g).Y = ((crd K w e g).map exchange).map (roundOut Complex.I) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [N17_2Chart.map_map hK hK h.crd_chord.2.2 N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange out_strip.1.1.2]
  show (graphPath K (wordAt K w e) _).map _ = _
  rw [h.path]
  refine N17_2Chart.map_congr h.crd_chord.2.2 fun x _ => ?_
  show roundIn _ x = roundIn _ (exchange (exchange x))
  rw [N3_2.exchange_exchange]

theorem x_map (he : e ∈ frontier half) (h0 : e ≠ pt 0) : (TargetFrame.mk K w e g).Y.map (TargetFrame.mk K w e g).toParent = X (TargetFrame.mk K w e g) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hD : IsCompact (closure disc) := isClosed_closure.isCompact
  have hs := strip_roundIn I_mem
  have hm : MapsTo (roundIn Complex.I) (closure half) (closure disc) := fun x hx => by
    rw [(N38_1Fin.frontier_strip hs).2.1]; exact mem_image_of_mem _ hx
  have e1 : (TargetFrame.mk K w e g).Y.map (TargetFrame.mk K w e g).toParent = (crd K w e g).map (TargetFrame.mk K w e g).f := by
    show ((graphPath K (wordAt K w e) _).map _).map _ = _
    rw [h.path, N17_2Chart.map_map hK hD h.crd_chord.2.2 hs.1.1.2 hm (par_cont he h0).continuousOn]
    refine N17_2Chart.map_congr h.crd_chord.2.2 fun x hx => ?_
    show TargetFrame.f _ (diskToHalf _ (roundIn _ x)) = _
    rw [(dth_roundIn I_mem hx).2]
  rw [e1, ← h.path]
  have hh : e ∉ half := by rw [N1_1.isOpen_half.frontier_eq] at he; exact he.2
  unfold X N36_2Fin.targetBranch
  by_cases hp : e = pole
  · rw [ite_eq_right h0, ite_eq_left hp]
    show (graphPath K (wordAt K w e) (if e = pole then g else _)).map (if e = pole then id else _) = _
    unfold wordAt
    rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, N1_1.map_id]
  · rw [ite_eq_right h0, ite_eq_right hp, ite_eq_right hh]
    show (graphPath K (wordAt K w e) (if e = pole then g else _)).map (if e = pole then id else _) = _
    unfold wordAt
    rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]; rfl

/-- **The band of a typical field.** -/
theorem banded (hK : narrow K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) : Banded (TargetFrame.mk K w e g) := by
  refine ⟨?_, h.x_map he h0⟩
  set d := TargetFrame.mk K w e g with hd
  have hpre := h.pre
  have hemb := h.emb
  have hpm : Pre d.Z ((fun C => C.image (roundOut Complex.I)) '' gaps d.walks) d.Y := h.y_eq ▸ pre_map hpre hemb
  have hF := closed_eq hpre
  have hcl : IsClosed d.walks.closed := hF ▸ band_closed h.ord
  have hcm : d.Z.closed = roundOut Complex.I '' d.walks.closed := closed_map hpre hemb
  have hAc : IsClosed d.Z.closed := hcm ▸ (hcl.isCompact.image_of_continuousOn hemb.cont).isClosed
  have hPcl : closure disc = roundOut Complex.I '' closure half := (N38_1Fin.frontier_strip out_strip).2.1
  have hAs : d.Z.closed ⊆ closure disc := by rw [hcm, hPcl]; exact image_mono h.closed_half
  have hAp : pole ∉ d.Z.closed := fun h1 => pole_cdisc (hAs h1)
  have hAn : IsConnected d.Z.closedᶜ := by
    suffices key : ∀ p ∉ d.Z.closed, p ∈ connectedComponentIn d.Z.closedᶜ pole by
      rw [show d.Z.closedᶜ = connectedComponentIn d.Z.closedᶜ pole from Subset.antisymm key (connectedComponentIn_subset _ _)]
      exact isConnected_connectedComponentIn_iff.2 hAp
    intro p hp
    by_contra hn
    set V := connectedComponentIn d.Z.closedᶜ p with hV
    have hpV : p ∈ V := mem_connectedComponentIn hp
    have hVo : IsOpen V := isOpen_comp hAc.isOpen_compl p
    have hVs : V ⊆ d.Z.closedᶜ := connectedComponentIn_subset _ _
    have hVd : V ⊆ closure disc := fun x hx => by
      by_contra h1
      have h2 := connectedComponentIn_mono pole (compl_subset_compl.2 hAs) (outside_conn h1)
      rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq hx] at hn
      exact hn hpV
    have hVd' : V ⊆ disc := fun x hx => by
      obtain ⟨z, hz⟩ : ∃ z, pt z = x := ⟨_, pt_value fun e => pole_cdisc (e ▸ hVd hx)⟩
      subst hz
      have h1 : pt ⁻¹' V ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 (mem_cdisc.1 (hVd hw))
      have h2 := interior_maximal h1 (hVo.preimage OnePoint.continuous_coe) hx
      rw [interior_closedBall _ one_ne_zero] at h2
      exact ⟨z, h2, rfl⟩
    have hPc := out_strip.1.1.2
    have hPi := out_strip.2
    have hPb := out_strip.1.1.1.2.2.1
    have hWo : IsOpen (half ∩ roundOut Complex.I ⁻¹' V) := (hPc.mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half hVo
    refine no_isle h.ord hWo inter_subset_left ?_ ?_ ?_
    · obtain ⟨x, hx, e1⟩ := hPb.surjOn (hVd' hpV)
      exact ⟨x, hx, by show roundOut _ x ∈ V; rw [e1]; exact hpV⟩
    · rw [← hF]
      exact disjoint_left.2 fun x h1 h2 => hVs h1.2 (hcm ▸ mem_image_of_mem _ h2)
    · intro x hx
      have hxc : x ∈ closure half := closure_mono inter_subset_left hx
      have h1 : roundOut Complex.I x ∈ closure V := closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hw.2)
        (((hPc x hxc).mono (inter_subset_left.trans subset_closure)).mem_closure_image hx)
      by_cases h2 : roundOut Complex.I x ∈ V
      · obtain ⟨y, hy, e1⟩ := hPb.surjOn (hVd' h2)
        obtain rfl : y = x := hPi (subset_closure hy) hxc e1
        exact Or.inl ⟨hy, h2⟩
      · have h3 : roundOut Complex.I x ∈ d.Z.closed := by
          by_contra h4
          obtain ⟨y, h5, h6⟩ := _root_.mem_closure_iff.1 h1 _ (isOpen_comp hAc.isOpen_compl _) (mem_connectedComponentIn h4)
          apply h2
          rw [hV, connectedComponentIn_eq h6, ← connectedComponentIn_eq h5]
          exact mem_connectedComponentIn h4
        rw [hcm] at h3
        obtain ⟨b, hb, e1⟩ := h3
        rw [← hF]
        exact Or.inr (hPi (h.closed_half hb) hxc e1 ▸ hb)
  exact ⟨ordered_of hpm hAc hAn, (fill_of hpm hAc hAn hAp).symm, hAs, fun h8 => absurd hK.2 (not_lt.2 h8)⟩

end Typ

/-- **The band of the frame.** -/
theorem bandStep : BandStep := fun K w e hK hw he h0 => (typ_ae hK hw he h0).mono fun _ h => h.banded hK he h0

end IGBlueprint.Lib.N64_2Fin
