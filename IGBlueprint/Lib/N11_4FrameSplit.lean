import IGBlueprint.Lib.N11_4FrameRoot
import IGBlueprint.Lib.N11_4FitChart

/-!
# Node 11.4: the two gate geometries, split

`ArrivalGeometry` and `DepartureGeometry` from pieces in which the change of charts is no longer
asked for. A piece has two parts. The first speaks of the alternative chord and the gates, which see
the key alone. The second is about the chord: where its region is locally connected, that the chart
of the alternative chord stays in that region, and the values on the line of any change of charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

/-- What a change of charts from `Q` to the chart of `d` is already known to satisfy. -/
structure Changes {n : ℕ} (d : ChordData) (Q : Partition n) (φ : SphereMap) : Prop where
  agree : EqOn (d.f ∘ φ) Q.d.f (fitDom Q)
  cont : ContinuousOn φ (fitDom Q)
  inj : InjOn φ (fitDom Q)
  maps : MapsTo φ (fitDom Q) (closure half)
  boundary : ∀ w ∈ closure Q.common, w ∉ half → φ w ∉ half
  int : MapsTo φ (fitInt Q) half
  diff : ∀ z, pt z ∈ fitInt Q → DifferentiableAt ℂ (localCoord φ) z

/-- The values on the line: the clauses of `Fit` about rails and readings. -/
structure LineValues {n : ℕ} (d : ChordData) (Q : Partition n) (φ : SphereMap) : Prop where
  rail : ∀ i, ∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray,
    φ (Q.gate i z) = realPt x ∧ x ∉ d.w.marks
  reading : ∀ w ∈ closure Q.common, w ∉ half → d.sameReading Q.d (φ w) w
  railReading : ∀ i, ∀ z ∈ withRails \ rect,
    d.sameReading Q.d (φ (Q.gate i z)) (Q.gate i z)

/-- The regions of the two chords, as far as the change of charts needs them. -/
structure Regions {n : ℕ} (d : ChordData) (Q : Partition n) : Prop where
  near : ∀ q ∈ fitDom Q, ∀ᶠ z in 𝓝[half] q, Q.d.f z ∈ d.region
  inj : InjOn Q.d.f (fitDom Q)
  outside : ∀ w ∈ closure Q.common, w ∉ half → Q.d.f w ∉ d.region
  launch : LocalAt d.region d.launch

/-- The change of charts exists, with everything but the values on the line and the pole. -/
theorem exists_fit {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}
    (hQ : Partition.validW Q N B δ) (hd : d.good) (R : Regions d Q) (hl : Q.d.launch = d.launch) :
    ∃ φ : SphereMap, Changes d Q φ ∧ (LineValues d Q φ →
      ((pole ∈ closure Q.common ∧ φ pole = pole) ∨
        ∃ i, Q.inCap i pole ∧ (pull d Q φ).inCap i pole) → Fit d Q φ) := by
  obtain ⟨φ, he, hc, hi, hm, hdf, hb, hcl⟩ := exists_change hQ hd R.near R.inj R.outside
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h0 : φ (pt 0) = pt 0 :=
    change_fixes hd he hcl zero_mem_closure_half (Or.inl h0c) hl R.launch
  exact ⟨φ, ⟨he, hc, hi, hcl, hb, hm, hdf⟩, fun L hp =>
    ⟨he, hc, hi, hm, hdf, hb, h0, L.rail, L.reading, L.railReading, hp⟩⟩

/-- The regions of the two chords at an arrival. The path drawn so far is two-sided, so neither chart
is injective on its boundary. In place of that, a boundary point of the chord's chart which the
alternative chart also reaches is approached inside the alternative region; the change of charts is
then built in both directions. -/
structure SlitRegions {n : ℕ} (d : ChordData) (Q : Partition n) : Prop where
  near : ∀ q ∈ fitDom Q, ∀ᶠ z in 𝓝[half] q, Q.d.f z ∈ d.region
  back : ∀ q ∈ fitDom Q, ∀ p ∈ closure half, d.f p = Q.d.f q →
    ∀ᶠ z in 𝓝[half] p, d.f z ∈ Q.d.region
  outside : ∀ w ∈ closure Q.common, w ∉ half → Q.d.f w ∉ d.region
  launch : LocalAt d.region d.launch

theorem good_differentiable {d : ChordData} (hd : d.good) {U : Region} :
    ∀ z, pt z ∈ half ∩ d.f ⁻¹' U → DifferentiableAt ℂ (localCoord d.f) z := by
  intro z hz
  refine hd.2.1.1.2.2.2.2 z hz.1 fun h => ?_
  exact N17_2Comp.pole_not_mem_half (h ▸ hd.2.2 (hd.2.1.1.2.2.1.mapsTo hz.1))

/-- The change of charts of an arrival. -/
theorem exists_change_two {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}
    (hQ : Partition.validW Q N B δ) (hd : d.good) (R : SlitRegions d Q) :
    ∃ φ : SphereMap, EqOn (d.f ∘ φ) Q.d.f (fitDom Q) ∧ ContinuousOn φ (fitDom Q) ∧
      InjOn φ (fitDom Q) ∧ MapsTo φ (fitInt Q) half ∧
      (∀ z, pt z ∈ fitInt Q → DifferentiableAt ℂ (localCoord φ) z) ∧
      (∀ w ∈ closure Q.common, w ∉ half → φ w ∉ half) ∧
      MapsTo φ (fitDom Q) (closure half) := by
  have ha : Q.d.good := hQ.1
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hEc : fitDom Q ⊆ closure half := fitDom_subset_closure hQ
  obtain ⟨φ, hc, he, hm, hmS, hdf⟩ := chart_change hd.2.1 hd.2.2
    (ha.2.1.2 : ContinuousOn Q.d.f (closure half)) (good_differentiable ha) hEc R.near
  have he' : EqOn (d.f ∘ φ) Q.d.f (fitDom Q) := he.mono subset_union_left
  have hback : ∀ p ∈ φ '' fitDom Q, ∀ᶠ z in 𝓝[half] p, d.f z ∈ Q.d.region := by
    rintro _ ⟨q, hq, rfl⟩
    exact R.back q hq _ (hmS hq) (he' hq)
  obtain ⟨ψ, hc', he'', hm', -, -⟩ := chart_change ha.2.1 ha.2.2
    (hd.2.1.2 : ContinuousOn d.f (closure half)) (good_differentiable hd)
    (show φ '' fitDom Q ⊆ closure half from hmS.image_subset) hback
  have hint : fitInt Q ⊆ half ∩ Q.d.f ⁻¹' d.region := by
    intro q hq
    have hqh := fitInt_subset_half hQ hq
    refine ⟨hqh, ?_⟩
    have h := R.near q (fitInt_subset_fitDom Q hq)
    rw [hhalf.nhdsWithin_eq hqh] at h
    exact h.self_of_nhds
  have hleft : ∀ q ∈ fitDom Q, ψ (φ q) = q := by
    intro q hq
    set V : Set Sph := half ∩ Q.d.f ⁻¹' d.region with hV
    have hid : ∀ z ∈ V, φ z ∈ half ∩ d.f ⁻¹' Q.d.region ∧ ψ (φ z) = z := by
      intro z hz
      have h1 : d.f (φ z) = Q.d.f z := he (Or.inr hz)
      have h2 : φ z ∈ half ∩ d.f ⁻¹' Q.d.region := by
        refine ⟨hm hz, ?_⟩
        show d.f (φ z) ∈ Q.d.region
        rw [h1]
        exact ha.2.1.1.2.2.1.mapsTo hz.1
      refine ⟨h2, ha.2.1.1.2.2.1.injOn (hm' h2) hz.1 ?_⟩
      exact (he'' (Or.inr h2)).trans h1
    have hne : (𝓝[V] q).NeBot := by
      have : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hq)
      refine this.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
      filter_upwards [R.near q hq, self_mem_nhdsWithin] with z hz hzh using ⟨hzh, hz⟩
    have t1 : Tendsto φ (𝓝[V] q) (𝓝[φ '' fitDom Q ∪ (half ∩ d.f ⁻¹' Q.d.region)] (φ q)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hc q (Or.inl hq)).mono subset_union_right,
        eventually_nhdsWithin_of_forall fun z hz => Or.inr (hid z hz).1⟩
    have t2 : Tendsto (fun z => ψ (φ z)) (𝓝[V] q) (𝓝 (ψ (φ q))) :=
      (hc' (φ q) (Or.inl (mem_image_of_mem _ hq))).tendsto.comp t1
    have t3 : Tendsto (fun z => ψ (φ z)) (𝓝[V] q) (𝓝 q) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
        (eventually_nhdsWithin_of_forall fun z hz => (hid z hz).2.symm)
    exact tendsto_nhds_unique t2 t3
  refine ⟨φ, he', hc.mono subset_union_left, ?_, hm.mono_left hint,
    fun z hz => hdf z (hint hz), ?_, hmS⟩
  · intro x hx y hy h
    rw [← hleft x hx, ← hleft y hy, h]
  · intro w hw hwh h
    have hwd : w ∈ fitDom Q := Or.inl hw
    refine R.outside w hw hwh ?_
    rw [← he' hwd]
    exact hd.2.1.1.2.2.1.mapsTo h

theorem exists_fit_two {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}
    (hQ : Partition.validW Q N B δ) (hd : d.good) (R : SlitRegions d Q)
    (hl : Q.d.launch = d.launch) :
    ∃ φ : SphereMap, Changes d Q φ ∧ (LineValues d Q φ →
      ((pole ∈ closure Q.common ∧ φ pole = pole) ∨
        ∃ i, Q.inCap i pole ∧ (pull d Q φ).inCap i pole) → Fit d Q φ) := by
  obtain ⟨φ, he, hc, hi, hm, hdf, hb, hcl⟩ := exists_change_two hQ hd R
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h0 : φ (pt 0) = pt 0 :=
    change_fixes hd he hcl zero_mem_closure_half (Or.inl h0c) hl R.launch
  exact ⟨φ, ⟨he, hc, hi, hcl, hb, hm, hdf⟩, fun L hp =>
    ⟨he, hc, hi, hm, hdf, hb, h0, L.rail, L.reading, L.railReading, hp⟩⟩

/-- **The pieces of the arrival geometry.** -/
def ArrivalPieces : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 2 → Gate),
        Measurable alt ∧
        ∀ x : ArrChord, x.OK J κ r N₀ B₀ →
          let k := x.key J κ
          let Q := altPart alt core gate k
          -- the alternative chord and the gates
          (Partition.validW Q N B δ ∧
            (alt k).goal = (J.box κ).F.point ∧
            (∀ u ∈ closure half, (alt k).f u = (J.box κ).F.point → u = pole) ∧
            (alt k).w.legal ∧ (alt k).w.atMostOne ∧
            (∀ s, (alt k).w.cum s 0 = 0 ∧ (alt k).w.total s = r s) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              (J.box κ).X.longer.room (alt k) r δ) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          -- the chord
          (alt k).launch = (x.zoomed J κ).launch ∧
          SlitRegions (x.zoomed J κ) Q ∧
          LocalAt (x.zoomed J κ).region (x.zoomed J κ).goal ∧
          pole ∈ closure Q.common ∧
          ∀ φ : SphereMap, Changes (x.zoomed J κ) Q φ →
            LineValues (x.zoomed J κ) Q φ ∧
              (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.arrivalArc

theorem arrivalGeometry_of_pieces (h : ArrivalPieces) : ArrivalGeometry := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, fun x ok => ?_⟩
  obtain ⟨⟨hQ, hgoal, hpt, hleg, hone, hw, hroom, hlev⟩, hl, R, hg, hpc, hφ⟩ := hx x ok
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  have hzg : (x.zoomed J κ).goal = (J.box κ).F.point := by
    rw [hpoint]
    exact ok.goal
  have huniq : ∀ u ∈ closure half, (x.zoomed J κ).f u = (J.box κ).F.point → u = pole :=
    fun u hu e => chord_unique ok.good hg pole_mem_closure_half hu (e.trans hzg.symm)
  obtain ⟨φ, hc, hfit⟩ := exists_fit_two hQ ok.good R hl
  obtain ⟨hL, hsh⟩ := hφ φ hc
  have hfix : φ pole = pole :=
    change_fixes ok.good hc.agree hc.maps pole_mem_closure_half (Or.inl hpc)
      (hgoal.trans hzg.symm) hg
  exact ⟨hQ, hgoal, hpt, hleg, hone, hw, hroom, huniq, hlev, φ,
    hfit hL (Or.inl ⟨hpc, hfix⟩), hsh⟩

/-- **The pieces of the departure geometry.** -/
def DeparturePieces : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, x.OK J κ r N₀ B₀ →
          let k := x.key J
          let Q := altPart alt core gate k
          -- the alternative chord, the gate and the reverse comparison
          (Partition.validW Q N B δ ∧
            (alt k).launch = (J.box κ).F.point ∧
            (J.box κ).F.changes (alt k) r δ ∧
            (∀ c, (J.box κ).F.front c → (alt k).launch = c.start →
              (J.box κ).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
            (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
              E.before.d = (alt k).reverse ∧ E.alt.d = (J.box κ).F.fixed ∧
              E.shieldsAll (J.box κ).F.rear) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box κ).F.K, ∀ u, (J.box κ).F.rear u → (J.box κ).F.segment u = c →
                (J.box κ).X.longer.beyond (alt k).reverse (r ∘ Side.opp) δ u) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          -- the chord
          Regions (x.zoomed J κ) Q ∧
          ∀ φ : SphereMap, Changes (x.zoomed J κ) Q φ →
            LineValues (x.zoomed J κ) Q φ ∧
              ((pole ∈ closure Q.common ∧ φ pole = pole) ∨
                ∃ i, Q.inCap i pole ∧ (pull (x.zoomed J κ) Q φ).inCap i pole) ∧
              (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.front

theorem departureGeometry_of_pieces (h : DeparturePieces) : DepartureGeometry := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, fun x ok => ?_⟩
  obtain ⟨⟨hQ, hlaunch, hch, hbey, hE, hroute, hlev⟩, R, hφ⟩ := hx x ok
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  have hl : (altPart alt core gate (x.key J)).d.launch = (x.zoomed J κ).launch :=
    hlaunch.trans (hpoint.trans ok.launch.symm)
  obtain ⟨φ, hc, hfit⟩ := exists_fit hQ ok.good R hl
  obtain ⟨hL, hp, hsh⟩ := hφ φ hc
  exact ⟨hQ, hlaunch, hch, hbey, hE, hroute, hlev, φ, hfit hL hp, hsh⟩

end Lib.N11_4F
end IGBlueprint
