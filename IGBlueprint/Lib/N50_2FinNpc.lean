import IGBlueprint.Lib.N50_2FinNwk
import IGBlueprint.Lib.N50_2FinDet
import IGBlueprint.Lib.N50_2FinLkg
import IGBlueprint.Lib.N57_2FinDet

/-!
# Node 50.2, `InnerStep`: the piece of the path in an inner cell

`cde_gap`: the disk of a code is a gap of the two sides of the closing chord. `inner_piece`: the piece of the lifted path in the image of the disk is the image
of the piece of the closing chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (gaps first_run run_mem)
open IGBlueprint.Lib.N47_2FinLaw (Cod Rel Btw cham_eq)
open IGBlueprint.Lib.N57_2Fin (exists_rest)

variable {d : Host} {F : SphereMap} {C T : Chamber} {Z : BankPair} {n : ℕ} {e : Cod}

theorem cde_gap (hf : Fct d.K (depth d) (field d)) (he : Cde d n e) : e.cham ∈ gaps (bnk d) := by
  have ho : frontierOrder (bnk d .left) (bnk d .right) ((closing d).map exchange) := hf.pre.band
  obtain ⟨V, hV, hn⟩ := he.1
  obtain ⟨A, ⟨hA, hU⟩, -⟩ := ho.2.2.2.2.2.2.1 V hV
  have h1 : pt (planeList n) ∈ A.U := by rw [hU]; exact ⟨_, hn, rfl⟩
  rw [cham_eq ho he.2 hA h1]; exact hA

theorem inner_sub (hF : Fra d F C) (he : Cde d n e) (e1 : T = e.cham.image (F ∘ exchange)) : T.U ⊆ C.U ∧ T.U.Nonempty := by
  rw [e1]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact hF.strip.1.1.1.2.2.1.mapsTo (exch_half ⟨_, he.2.up z hz, rfl⟩)
  · obtain ⟨z, hz, -⟩ := he.2.base
    exact ⟨_, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩

/-- The ends of the disk of a code are in the closed half-plane. -/
theorem cham_ends (he : Cde d n e) : e.cham.enter ∈ closure half ∧ e.cham.leave ∈ closure half := by
  have h0 : ∀ {w : Sph}, w ∈ closure half → e.sp w ∈ closure half := fun {w} hw => by
    have h1 : MapsTo e.sp half half := by
      rintro _ ⟨z, hz, rfl⟩
      rw [he.2.val z (subset_closure hz)]; exact ⟨_, he.2.up z hz, rfl⟩
    exact (h1.closure_of_continuousOn (N47_2FinLaw.sp_cont e)) hw
  exact ⟨h0 N1_1.pole_mem_closure_half, h0 (StrongMarkov.pt_mem_closure_half' le_rfl)⟩

/-- **The piece of the path in an inner cell.** -/
theorem inner_piece (hF : Fra d F C) (hC : Chd d F C) (hZ : BandEq d F C Z) (hf : Fct d.K (depth d) (field d)) (hcs : (closing d).trace ⊆ closure half)
    (hT : T ∈ Z.disks) (he : Cde d n e) (e1 : T = e.cham.image (F ∘ exchange)) :
    T.piece (pth d) = (e.cham.piece ((closing d).map exchange)).map (F ∘ exchange) := by
  have ho : frontierOrder (bnk d .left) (bnk d .right) ((closing d).map exchange) := hf.pre.band
  obtain ⟨-, -, -, -, ⟨hord, -⟩, -⟩ := hZ.bnd.shape
  set X := pth d with hX
  set c := closing d with hc
  obtain ⟨t1, t2, t3, -⟩ := (hord.2.2.2.2.2.1.1 T hT).2
  obtain ⟨g1, g2, g3, -⟩ := (ho.2.2.2.2.2.2.2.1.1 e.cham (cde_gap hf he)).2
  obtain ⟨hsub, x, hx⟩ := inner_sub hF he e1
  obtain ⟨m1, m2⟩ := cham_ends he
  -- the disk is in the common disk
  have hlast : T.last X ≤ C.last X := by
    rcases hZ.bnd.disks T hT with h | h
    · exact h.2
    · exact absurd (hsub hx) (disjoint_left.1 h.1 hx)
  have hl0 : C.last X ∈ Icc (0:ℝ) 1 := ⟨hC.pos.le, hC.last.le⟩
  have hfst : 0 ≤ T.first X := (N4_1.firstTime_mem X _).1
  obtain ⟨τ, hτ⟩ := exists_rest (c := X) ⟨T.last X, N4_1.firstTime_mem X _, fun e0 => by
    have h1 : X.run (T.last X) = T.leave := first_run t2
    have h2 : T.last X ≤ 0 := N4_1.firstTime_le ⟨le_rfl, zero_le_one⟩ (by rw [← e0, h1]; rfl)
    linarith⟩ (a := 0) (b := C.last X) ⟨le_rfl, zero_le_one⟩ hl0 hC.pos
  have hp : C.piece X = X.part 0 (C.last X) := by
    show X.part (C.first X) (C.last X) = _
    rw [hC.first]
  rw [← hp, hC.piece] at hτ
  have h1 : T.piece X = (c.map F).between T.enter T.leave :=
    (hτ.between t1 ⟨hfst, t3.le.trans hlast⟩ t2 ⟨hfst.trans t3.le, hlast⟩ t3.le).symm
  have hee : ∀ x, exchange (exchange x) = x := N3_2.exchange_exchange
  have hFc := hF.strip.1.1.2
  have hexc : MapsTo exchange (closure half) (closure half) := fun x hx => N48_4Fin.exch_closure hx
  have hxc : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hcx : (c.map exchange).trace ⊆ closure half := by
    rw [N7_1C.trace_map c N17_2Rev.continuous_exchange]
    rintro _ ⟨y, hy, rfl⟩; exact hexc (hcs hy)
  have hGc : ContinuousOn (F ∘ exchange) (closure half) := hFc.comp hxc hexc
  have hGi : InjOn (F ∘ exchange) (closure half) := fun x hx y hy e => by
    have := hF.strip.2 (hexc hx) (hexc hy) e
    rw [← hee x, this, hee]
  have h2 : c.map F = (c.map exchange).map (F ∘ exchange) := by
    rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hcs hxc hexc hGc]
    refine N17_2Chart.map_congr hcs fun x _ => ?_
    show F x = F (exchange (exchange x)); rw [hee]
  rw [h1, h2, e1]
  exact (N57_2Fin.between_map (hGc.mono hcx) g1 g2 (fun x hx e => hGi (hcx hx) m1 e) (fun x hx e => hGi (hcx hx) m2 e) g3.le).2.2.2

end IGBlueprint.Lib.N50_2Fin
