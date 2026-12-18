import IGBlueprint.Lib.N4_6FirstEdgePrefix
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_6ClearArc

/-! A receiving launch's stopped segment, mapped through the common physical
inverse, is the actual observed initial bank piece after the landing. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N4_6LaunchPrefix

open IGBlueprint IGBlueprint.Lib.N4_6FirstEdgePrefix IGBlueprint.Lib.N4_6ClearArc
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N4_5B

/-- A compact receiving cap stays within the closed ambient half-plane
under a valid launch. -/
theorem embed_closed_half {N : Nest} {L : Launch} (hL : L.valid N) :
    MapsTo L.embed (closure (onSphere N.outer.inside)) (closure half) :=
  image_subset_iff.1 (hL.2.2.1.image_closure.trans (closure_mono hL.2.2.2.2.1.image_subset))

/-- Mapping the exact receiving segment into physical coordinates gives
the bank piece of the mapped stopped curve, as long as the two maps agree
on the compact launch chart. -/
theorem physical_map_segment {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {N : Nest} (hN : N.valid) {L : Launch} (hL : L.valid N)
    {P Z : SphereMap}
    (hPc : ContinuousOn P (closure (onSphere N.outer.inside)))
    (hPm : MapsTo P (closure (onSphere N.outer.inside)) (closure (onSphere C.inside)))
    (hZc : ContinuousOn Z (closure half))
    (hEq : EqOn (Z ∘ L.embed) (A.f ∘ P) (closure (onSphere N.outer.inside)))
    {c : Curve} (hc : c.start = pt 0) (htrace : c.trace ⊆ closure half) :
    let d := c.through (L.embed '' N.inner.edge.trace)
    (d.map Z).trace ⊆ A.neighborhood C ∧
      (L.segment N c).map P = (d.map Z).map (InverseOn A.f (closure (onSphere C.inside))) := by
  let d := c.through (L.embed '' N.inner.edge.trace)
  let K := closure (onSphere N.outer.inside)
  let K₀ := closure (onSphere N.inner.inside)
  let J := L.embed '' K₀
  let B := A.neighborhood C
  let I := InverseOn L.embed K
  let F := InverseOn A.f (closure (onSphere C.inside))
  have hJ : IsCompact J := isCompact_F hN hL
  have hK : IsCompact K := isClosed_closure.isCompact
  have hB : IsCompact B := isClosed_closure.isCompact.image_of_continuousOn hA.2.1
  have hd : d.trace ⊆ J := segment_trace_subset hN hL hc htrace
  have hJhalf : J ⊆ closure half := (image_mono (closure_inner_subset hN)).trans
    (image_subset_iff.2 (embed_closed_half hL))
  have hIc : ContinuousOn I J := continuousOn_inverseOn hN hL
  have hI (z : Sph) (hz : z ∈ J) : I z ∈ K ∧ L.embed (I z) = z := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact Classical.epsilon_spec (show ∃ x ∈ K, L.embed x = L.embed w from ⟨w,closure_inner_subset hN hw,rfl⟩)
  have hZmap : MapsTo Z J B := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hz
    have hwK := closure_inner_subset hN hw
    refine ⟨P w,hPm hwK,?_⟩
    exact (hEq hwK).symm
  have hZtrace : (d.map Z).trace ⊆ B := by
    rw [IGBlueprint.Lib.N19_2.trace_map_eq (hd.trans hJhalf) hZc]
    exact image_subset_iff.2 fun z hz => hZmap (hd hz)
  have hFcomp : EqOn (P ∘ I) (F ∘ Z) J := by
    intro z hz
    obtain ⟨hIk,hIe⟩ := hI z hz
    have he := hEq hIk
    change Z (L.embed (I z)) = A.f (P (I z)) at he
    rw [hIe] at he
    change P (I z) = F (Z z)
    rw [he]
    exact (inverse_left hA (hPm hIk)).symm
  refine ⟨hZtrace,?_⟩
  change (d.map I).map P = (d.map Z).map F
  rw [map_map hJ hK hd hIc (fun _ hz => (hI _ hz).1) hPc,
    map_map hJ hB hd (hZc.mono hJhalf) hZmap (continuousOn_inverse hA),
    map_congr hd hFcomp]

/-- The physical piece represented by the receiving graph is an original
canonical part, and contains every zipped visit no later than the raw
first-edge cut. -/
theorem launch_segment_prefix {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {N : Nest} (hN : N.valid) {L : Launch} (hL : L.valid N)
    {P Z : SphereMap}
    (hPc : ContinuousOn P (closure (onSphere N.outer.inside)))
    (hPm : MapsTo P (closure (onSphere N.outer.inside)) (closure (onSphere C.inside)))
    (hZc : ContinuousOn Z (closure half))
    (hEq : EqOn (Z ∘ L.embed) (A.f ∘ P) (closure (onSphere N.outer.inside)))
    {p : RawCurve} (hp : ∀ u, p u ∈ closure half)
    (hstart : (Curve.ofRaw p).start = pt 0)
    {c : Curve} {u : ℝ} (hu : u ∈ unitInterval)
    (hfuture : (Curve.ofRaw p).map Z = c.part u 1)
    (hLz : 0 < Curve.clock (comp Z p hZc hp) 1)
    (hLc : 0 < Curve.clock (partP c u 1) 1) :
    ∃ α : unitInterval, (∀ q : unitInterval, q < α → p q ∉ L.embed '' N.inner.edge.trace) ∧
      (p α ∈ L.embed '' N.inner.edge.trace ∨ α = 1) ∧
      ∃ b ∈ Icc u 1, c.run '' Icc u b ⊆ A.neighborhood C ∧
        (L.segment N (Curve.ofRaw p)).map P = A.piece C c u b ∧
        ∀ q : unitInterval, q ≤ α → Z (p q) ∈ c.run '' Icc u b := by
  obtain ⟨α,hα,hαend,b,hb,hbe,hmem⟩ := first_edge_maps_to_part isClosed_closure.isCompact
    (isClosed_E hN hL) hZc hp hu hfuture hLz hLc
  have htrace : (Curve.ofRaw p).trace ⊆ closure half := by
    rw [IGBlueprint.Lib.N4_1.trace_ofRaw]
    exact range_subset_iff.2 hp
  have ⟨hZtrace,hphysical⟩ := physical_map_segment hA hN hL hPc hPm hZc hEq hstart htrace
  rw [hbe] at hZtrace hphysical
  rw [IGBlueprint.Lib.N15_1.trace_part c hu.1 hb.1 hb.2] at hZtrace
  refine ⟨α,hα,hαend,b,hb,hZtrace,hphysical,?_⟩
  intro q hq
  have h := hmem q hq
  rwa [IGBlueprint.Lib.N15_1.trace_part c hu.1 hb.1 hb.2] at h

end IGBlueprint.Lib.N4_6LaunchPrefix
