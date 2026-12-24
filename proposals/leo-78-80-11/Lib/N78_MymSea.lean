import IGBlueprint.Lib.N78_MymLen
import IGBlueprint.Lib.N78_MymTip
import IGBlueprint.Lib.N77_1FinLin
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N78_MscDat

/-!
# Node 78.1, `FitStep`: the two charts of a chamber into its lens

`Seat l σ U Z e₀`: `σ` is a chart of the half-plane onto a component `U` of the half-plane without the points which `l` sends to `Z`; only `0` goes to `e₀`, only
`pole` to the exit of `l`. `id_seat`: the identity, when `Z` misses the lens. `tip_seat`: the chart of the head of the chord, for the past `Z` of a point of the lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mym
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span)
open IGBlueprint.Lib.N77_5FinFst.Len (inv ChT)
open IGBlueprint.Lib.StrongMarkov (GoodSt segChart cl)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open SupercriticalConformalCovariance (IsConformalBijection)

attribute [-instance] IGBlueprint.curveTopology

/-- The past of the time `τ` on the line, for the chambers with a stub on it. -/
def past (second : Bool) (Q : Passage) (τ : ℝ) : Set ℂ := {p | second = false ∧ ∃ t ≤ τ, p = Q.pos t}

/-- A chart of the half-plane into the domain of the chart of a lens. -/
structure Seat (l : Lens) (σ : SphereMap) (U : Set Sph) (Z : Set ℂ) (e₀ : Sph) : Prop where
  conf : IsConformalBijection (localCoord σ) QuantumZipper.H (pt ⁻¹' U)
  val : ∀ z ∈ QuantumZipper.H, σ (pt z) = pt (localCoord σ z)
  sub : U ⊆ half
  isOpen : IsOpen U
  pre : IsPreconnected U
  clos : ∀ z ∈ QuantumZipper.H, pt z ∈ closure U → l.liftMap z ∉ Z → pt z ∈ U
  off : ∀ z ∈ QuantumZipper.H, pt z ∈ U → l.liftMap z ∉ Z
  cont : ContinuousOn σ (closure half)
  maps : MapsTo σ (closure half) (closure half)
  start : ∀ q ∈ closure half, l.chart (σ q) = e₀ → q = pt 0
  finish : ∀ q ∈ closure half, l.chart (σ q) = l.exit → q = pole

variable {l : Lens} {Z : Set ℂ}

theorem half_eq {U : Set Sph} (h : U ⊆ half) : U = pt '' (pt ⁻¹' U) :=
  (image_preimage_eq_of_subset fun x hx => by obtain ⟨z, -, e⟩ := h hx; exact ⟨z, e⟩).symm

/-- A chord chart onto a part of the half-plane. -/
theorem seat_of (hv : l.valid) {σ : SphereMap} {U : Set Sph} {x y e₀ : Sph} (hc : ChordChart σ U x y) (hs : U ⊆ half) (hp : IsPreconnected U)
    (h1 : ∀ z ∈ QuantumZipper.H, pt z ∈ closure U → l.liftMap z ∉ Z → pt z ∈ U) (h2 : ∀ z ∈ QuantumZipper.H, pt z ∈ U → l.liftMap z ∉ Z)
    {x₀ : Sph} (hx₀ : x₀ ∈ closure half) (e : l.chart x₀ = e₀) (h3 : ∀ q ∈ closure half, σ q = x₀ → q = pt 0)
    (h4 : ∀ q ∈ closure half, σ q = pole → q = pole) : Seat l σ U Z e₀ := by
  have hm : MapsTo σ (closure half) (closure half) := fun q hq => by
    have h5 := hc.1.2.image_closure (mem_image_of_mem _ hq)
    rw [hc.1.1.2.2.1.image_eq] at h5
    exact closure_mono hs h5
  have hc' := hc.1
  rw [half_eq hs] at hc'
  refine ⟨N43_5Fin.conf_of_ext hc', fun z hz => ?_, hs, hc.1.1.2.1.1, hp, h1, h2, hc.1.2, hm, fun q hq h => ?_, fun q hq h => ?_⟩
  · obtain ⟨w, -, ew⟩ := hs (hc.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
    show _ = pt (value (σ (pt z)))
    rw [← ew]; rfl
  · exact h3 q hq (hv.2.2.2.1.injOn (hm hq) hx₀ (h.trans e.symm))
  · exact h4 q hq (hv.2.2.2.1.injOn (hm hq) N4_5.pole_mem_closure_half h)

/-- **The identity**, when the past misses the lens. -/
theorem id_seat (hv : l.valid) (hL : LiftOK l) (h : Disjoint (points l.dom) Z) : Seat l id half Z l.entry := by
  have h0 : ∀ z ∈ QuantumZipper.H, l.liftMap z ∉ Z := fun z hz => disjoint_left.1 h (hL.maps hz)
  refine seat_of hv StrongMarkov.chordChart_id_c0 subset_rfl N1_2.isRegion_half.2.isPreconnected (fun z hz _ _ => ⟨z, hz, rfl⟩) (fun z hz _ => h0 z hz)
    (N10_7.mem_closure_half_pt (by simp)) rfl (fun q _ e => e) fun q _ e => e

variable {P Q : Passage} {s' t' y : ℝ} {χ : ℝ → ℝ} {a : Stage} {t : ℝ≥0}

/-- **The chart of the head**, for the past of a point of the lens. -/
theorem tip_seat (hv : l.valid) (hb : Q.line) (S : Span l Q s' t') (hx : l.crosses Q.packedLine) (C : ChT a.path l Q s' t' χ) (ha : a ∈ GoodSt) (ht : 0 < t)
    (hy : y ∈ Icc s' t') (hy0 : y ∈ Ioo (0:ℝ) 1) (e : cl a t = χ y) :
    ∃ U, Seat l (segChart (a.segment t)) U (past false Q (lt y)) (packed (Q.pos (lt y))) ∧
      ∀ u ∈ Ioo y t', Q.pos (lt u) ∈ points l.dom → ∃ z ∈ QuantumZipper.H, pt z ∈ U ∧ l.liftMap z = Q.pos (lt u) := by
  obtain ⟨U, hU, hc, hr⟩ := tip_facts ha C.simple ht
  have hU0 : U ⊆ half \ (a.segment t).trace := by obtain ⟨x, -, e⟩ := hU; rw [e]; exact connectedComponentIn_subset _ _
  have hs : U ⊆ half := fun x hx => (hU0 hx).1
  have hsub : ∀ u ∈ Icc s' t', u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨S.s0.1.trans hu.1, hu.2.trans S.t1.2⟩
  have hroom : ∀ u ∈ Icc s' t', pt (lineArc Q.pos u) ∈ closure l.room := fun u hu => N77_5Second.span_room hb S hx hu
  have key : ∀ z ∈ QuantumZipper.H, (pt z ∈ (a.segment t).trace ↔ l.liftMap z ∈ past false Q (lt y)) := fun z hz => by
    have hzc : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
    rw [StrongMarkov.segment_eq_part ha.1 ha.2.1, e, N15_1.trace_part _ le_rfl (C.mem y hy).1 (C.mem y hy).2]
    constructor
    · rintro ⟨v, hv', ev⟩
      obtain ⟨u, hu, rfl⟩ := C.surj v ⟨hv'.1, hv'.2.trans (C.mem y hy).2⟩
      have huy : u ≤ y := (C.mono.le_iff_le hu hy).1 hv'.2
      rw [C.run u hu] at ev
      have h1 := (N77_5FinFst.Len.inv_spec hv (hroom u hu)).2
      rw [ev, E3.Msc.valid_packed hv hz] at h1
      have hu0 : 0 < u := (hsub u hu).1.lt_of_ne fun h0 => by
        rw [← h0, N29_5Fin.lineArc_zero] at h1
        exact N34_3.packed_ne_pt _ (s := -1) (by norm_num) (by simpa using h1)
      have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨hu0, huy.trans_lt hy0.2⟩
      rw [N77_5Second.arc_mid hu1] at h1
      refine ⟨rfl, lt u, N29_5Fin.lt_strictMono.monotoneOn hu1 hy0 huy, ?_⟩
      rw [← N29_5.unpack_packed (l.liftMap z), h1, N29_5.unpack_packed]
    · rintro ⟨-, w, hw, ew⟩
      obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt w
      have huy : u ≤ y := (N29_5Fin.lt_strictMono.le_iff_le hu hy0).1 hw
      have h1 : l.chart (pt z) = pt (lineArc Q.pos u) := by rw [E3.Msc.valid_packed hv hz, ew, N77_5Second.arc_mid hu]
      have h2 : u ∈ Icc s' t' := N77_5Second.mem_span hb S hx (Ioo_subset_Icc_self hu) (h1 ▸ hv.2.2.2.1.mapsTo hzc)
      refine ⟨χ u, ⟨(C.mem u h2).1, C.mono.monotoneOn h2 hy huy⟩, ?_⟩
      rw [C.run u h2, ← h1, N77_5FinFst.Len.inv_left hv hzc]
  have hrun : pt (a.η t) = inv l (pt (lineArc Q.pos y)) := by rw [← N78_Mxh.run_cl ha, e, C.run y hy]
  have hsp := N77_5FinFst.Len.inv_spec hv (hroom y hy)
  refine ⟨U, seat_of hv hc hs (by obtain ⟨x, -, e⟩ := hU; rw [e]; exact isPreconnected_connectedComponentIn)
    (fun z hz h1 h2 => N78_Mwc.comp_closed hU h1 ⟨⟨z, hz, rfl⟩, fun h => h2 ((key z hz).1 h)⟩) (fun z hz h1 h2 => (hU0 h1).2 ((key z hz).2 h2))
    (x₀ := pt (a.η t)) (by rw [hrun]; exact hsp.1) (by rw [hrun, hsp.2, N77_5Second.arc_mid hy0]) (fun q hq h => seg_tip ha C.simple ht hq h)
    (fun q hq h => seg_pole ha ht hq h), fun u hu hd => ?_⟩
  have hu' : u ∈ Icc s' t' := ⟨hy.1.trans hu.1.le, hu.2.le⟩
  have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨hy0.1.trans hu.1, hu.2.trans_le S.t1.2⟩
  have h1 : inv l (pt (lineArc Q.pos u)) ∈ half := N77_5FinFst.Len.inv_room hv (by rw [N77_5Second.arc_mid hu1]; exact mem_image_of_mem _ hd)
  have h2 := hr (χ u) ⟨by rw [e]; exact C.mono hy hu' hu.1, (C.mem u hu').2⟩ (by rw [C.run u hu']; exact h1)
  rw [C.run u hu'] at h2
  obtain ⟨z, hz, ez⟩ := h1
  refine ⟨z, hz, by rw [ez]; exact h2, ?_⟩
  have h3 := E3.Msc.valid_packed hv hz
  rw [show pt z = _ from ez, (N77_5FinFst.Len.inv_spec hv (hroom u hu')).2, N77_5Second.arc_mid hu1] at h3
  rw [← N29_5.unpack_packed (l.liftMap z), ← h3, N29_5.unpack_packed]

end IGBlueprint.Lib.N78_Mym
