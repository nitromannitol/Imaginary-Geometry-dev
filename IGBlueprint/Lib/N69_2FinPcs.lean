import IGBlueprint.Lib.N69_2FinPrt
import IGBlueprint.Lib.N69_2FinOwn
import IGBlueprint.Lib.N69_2FinAsm

/-!
# Node 69.2: the split of the step `PieceStep`

`wlkV K a i`: the two extreme walks in the outward half-plane of the copy `i` (its own banks). `BankAt`: the chart of the copy takes them to the parts of the
banks `Z` between the source and the closing.

* `BankStep` (almost sure): `BankAt` for the lifted banks `geometricBanks`;
* `GapStep` (almost sure): then the lifted radial path runs in the disks of the copy as the chord of the copy.

**`pieceStep_of`**: `PieceStep` from the two steps and the order of the lifted band (66.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Pre gaps band_pre TriAt)
open IGBlueprint.Lib.N47_4Fin (EmbS pre_mapS)

variable {K : ℝ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ}

/-- The own banks of the copy `i`, in its outward half-plane. -/
def wlkV (K : ℝ) (a : Arrival) (i : ℕ) : BankPair := fun s => N47_2Fin.Wal.wk (dual K) (stp a i) s (ofV a i)

/-- The chord of the copy `i` in its outward half-plane, from the pole to `0`. -/
def outC (K : ℝ) (a : Arrival) (i : ℕ) : Curve := (chdV a i K).map exchange

/-- The chart of the copy `i`, from its outward half-plane. -/
def outF (a : Arrival) (i : ℕ) (Ψ : SphereMap) : SphereMap := chtV a i Ψ ∘ exchange

/-- **The own banks of the copy are parts of the banks `Z`.** -/
def BankAt (K : ℝ) (a : Arrival) (i : ℕ) (Ψ : SphereMap) (Z : BankPair) : Prop :=
  ∀ s, (Z s).precedes (chtV a i Ψ pole) (chtV a i Ψ (pt 0)) ∧ (wlkV K a i s).map (outF a i Ψ) = (Z s).between (chtV a i Ψ pole) (chtV a i Ψ (pt 0))

/-- **The path `X` runs in the disks of the copy as the chord of the copy.** -/
def GapAt (K : ℝ) (a : Arrival) (i : ℕ) (Ψ : SphereMap) (X : Curve) : Prop :=
  ∀ C ∈ gaps (wlkV K a i), (C.image (outF a i Ψ)).piece X = (C.piece (outC K a i)).map (outF a i Ψ)

/-- **The banks of the copies.** -/
def BankStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∀ l Ψ, StemGood u (low K w u g) (stm K w u g) l →
    Unfold u (low K w u g) (stm K w u g) l Ψ → ∀ i ≤ (low K w u g).index.natAbs, BankAt K (low K w u g) i Ψ (geometricBanks K w u g)

/-- **The disks of the copies.** -/
def GapStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∀ l Ψ, StemGood u (low K w u g) (stm K w u g) l →
    Unfold u (low K w u g) (stm K w u g) l Ψ → ∀ i ≤ (low K w u g).index.natAbs, BankAt K (low K w u g) i Ψ (geometricBanks K w u g) →
      GapAt K (low K w u g) i Ψ (fullLift K w u g)

/-! ### The band of a copy -/

theorem outF_strip (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) :
    StripChart (outF a i Ψ) (coverShift (shfV a i) '' (Ψ '' half)) (chtV a i Ψ pole) (chtV a i Ψ (pt 0)) := N15_7Fin.chart_exchange (cht_strip hg hU)

/-- The conditions of node 47.2 for the own banks and the chord. -/
theorem own_tri (hk : a.k = dual K) (h : TriAt K (stp a i) (ofV a i)) : N47_2Fin.Wal.Tri (wlkV K a i .left) (wlkV K a i .right) (chdV a i K) := by
  have e : chdV a i K = N47_2Fin.jointGraph ((K, (stp a i).innerWord K), signedIn (dual K) (ofV a i)) := by unfold chdV; rw [fldV_of, hk]; rfl
  rw [e]; exact h

/-- The own band of a copy. -/
theorem own_pre (h : N47_2Fin.Wal.Tri (wlkV K a i .left) (wlkV K a i .right) (chdV a i K)) : Pre (wlkV K a i) (gaps (wlkV K a i)) (outC K a i) ∧ (wlkV K a i).closed ⊆ closure half := by
  have ho : frontierOrder (wlkV K a i .left) (wlkV K a i .right) (outC K a i) := h.order
  obtain ⟨c, h1, h2⟩ := h.nice
  have h3 := h1.halfChord
  rw [h2] at h3
  have hc : ContinuousOn exchange (chdV a i K).trace := N17_2Rev.continuous_exchange.continuousOn
  obtain ⟨e1, e2, -⟩ := N59_2Fin.map_facts' (N4_1.isCompact_trace (chdV a i K)) subset_rfl hc
  have hp : Pre (wlkV K a i) (gaps (wlkV K a i)) (outC K a i) := band_pre ho
    (e1.trans ((congrArg exchange h3.1).trans N17_2Ends.exchange_pt_zero)) (e2.trans ((congrArg exchange h3.2.1).trans N17_2Ends.exchange_pole))
  refine ⟨hp, ?_⟩
  rw [N47_2Fin.closed_eq hp]
  refine union_subset (iUnion₂_subset fun C hC => (N47_2Fin.gap_sub hC).1.trans subset_closure) (union_subset h.hL.2.2 h.hR.2.2)

/-- **The chart carries the own band.** -/
theorem own_emb (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) (h : N47_2Fin.Wal.Tri (wlkV K a i .left) (wlkV K a i .right) (chdV a i K)) :
    EmbS (outF a i Ψ) (wlkV K a i) (gaps (wlkV K a i)) := by
  have hF := outF_strip hg hU
  obtain ⟨hp, hcl⟩ := own_pre h
  refine ⟨hF.1.1.2.mono hcl, hF.2.mono hcl, fun C hC f x y hf => ?_⟩
  have hsub := (N47_2Fin.gap_sub hC).1
  have hpole : pole ∉ C.U := fun h' => N17_2Comp.pole_not_mem_half (hsub h')
  refine N47_2Fin.strip_after hf hpole (hF.1.1.2.mono (closure_mono hsub)) (hF.2.mono (closure_mono hsub)) fun z hz => ?_
  have hz' : outF a i Ψ (pt z) ∈ half := region_sub hU (hF.1.1.1.2.2.1.mapsTo (hsub hz))
  have hne : outF a i Ψ (pt z) ≠ pole := fun e => N17_2Comp.pole_not_mem_half (e ▸ hz')
  exact ⟨hne, hF.1.1.1.2.2.2.2 z (hsub hz) hne⟩

/-- **One copy.** -/
theorem piece_at (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) (h : N47_2Fin.Wal.Tri (wlkV K a i .left) (wlkV K a i .right) (chdV a i K)) {Z : BankPair} {X : Curve} (hZ : Z.ordered X)
    (hB : BankAt K a i Ψ Z) (hG : GapAt K a i Ψ X) :
    X.precedes (chtV a i Ψ (pt 0)) (chtV a i Ψ pole) ∧ (chdV a i K).map (chtV a i Ψ) = X.between (chtV a i Ψ (pt 0)) (chtV a i Ψ pole) := by
  obtain ⟨hp, hcl⟩ := own_pre h
  have hE := own_emb hg hU h
  have hm := pre_mapS hp hE
  have hX : (outC K a i).trace ⊆ (wlkV K a i).closed := N47_2Fin.trace_closed hp
  obtain ⟨τ, hτ⟩ := N47_2Fin.exists_seen (hE.cont.mono hX) (hE.inj.mono hX)
  have h1 := band_part hZ hm (x := chtV a i Ψ pole) (y := chtV a i Ψ (pt 0)) (fun s => ⟨(hB s).1, (hB s).2⟩) (by
    rintro _ ⟨C, hC, rfl⟩
    rw [hG C hC]
    exact (hτ.between (by
      obtain ⟨-, h2, h3, h4, -⟩ := hp.tiled.1 C hC
      exact ⟨h2, h3, h4.le⟩)).symm)
  refine ⟨h1.1, ?_⟩
  rw [← h1.2]
  have hd : (chdV a i K).trace ⊆ closure half := by
    obtain ⟨c, h2, h3⟩ := h.nice
    have h4 := h2.halfChord
    rw [h3] at h4; exact h4.2.2
  have hF := outF_strip hg hU
  have e1 : ContinuousOn (outF a i Ψ) (exchange '' (chdV a i K).trace) := hF.1.1.2.mono (by
    rintro _ ⟨z, hz, rfl⟩; exact N17_2Raw.mapsTo_exchange (hd hz))
  show _ = ((chdV a i K).map exchange).map (outF a i Ψ)
  rw [N67_1Fin.map_map' N17_2Rev.continuous_exchange.continuousOn e1]
  congr 1
  funext z
  show _ = chtV a i Ψ (exchange (exchange z))
  rw [N3_2.exchange_exchange]

/-- **`PieceStep` from its two steps** and the order of the lifted band. -/
theorem pieceStep_of (hO : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
    ∀ᵐ g ∂w.field K, (geometricBanks K w u g).ordered (fullLift K w u g)) (hB : BankStep) (hG : GapStep) : PieceStep := by
  intro K w u hK hw hu
  filter_upwards [hO K w u hK hw hu, hB K w u hK hw hu, hG K w u hK hw hu, ownStep hK hw hu] with g g1 g2 g3 g4 hl l Ψ hS hU i hi
  have h1 := g2 hl l Ψ hS hU i hi
  exact piece_at (gap_ne hS.slit.mid) hU (own_tri rfl (g4 hS.hit i hi)) g1 h1 (g3 hl l Ψ hS hU i hi h1)

end IGBlueprint.Lib.N69_2Fin
