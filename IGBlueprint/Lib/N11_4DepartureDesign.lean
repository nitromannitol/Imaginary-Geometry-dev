import IGBlueprint.Lib.N11_4LineValues
import IGBlueprint.Lib.N11_4Shields

/-!
# Node 11.4: the departure geometry from a design of the alternative chord

`DeparturePieces` asks for the alternative chord and the gate, seen from the key, and then for facts
about every chord. Here those facts are reduced to the position of the images of the alternative
chart with respect to the chord's flanks: `DepartureDesign` is what remains to be constructed and
proved, and no change of charts occurs in it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

/-- The dilation which puts a departure chord into the coordinates of the box. -/
def depShift (J : Junction) (κ : Shape) (x : DepChord) : Sph ≃ₜ Sph :=
  dilationHomeo (Real.exp_pos (-(J.e.sign * x.height J κ))).ne'

/-- What is cut out of the region of the chord: the lower side and the two flanks. -/
def depCut (J : Junction) (κ : Shape) (x : DepChord) : Set Sph :=
  depShift J κ x '' (halfᶜ ∪ ⋃ t, (x.c t).trace)

/-- The flank on the side `s` of the chord, in the coordinates of the box. -/
def depFlank (J : Junction) (κ : Shape) (x : DepChord) (s : Side) : Set Sph :=
  depShift J κ x '' (x.c (departSide J.e s)).trace

theorem depShift_compl_half (J : Junction) (κ : Shape) (x : DepChord) :
    depShift J κ x '' halfᶜ = halfᶜ := by
  have ha : (0 : ℝ) < Real.exp (-(J.e.sign * x.height J κ)) := Real.exp_pos _
  unfold depShift
  set h := dilationHomeo ha.ne' with hh
  ext z
  rw [h.image_eq_preimage_symm, mem_preimage, mem_compl_iff, mem_compl_iff,
    ← dilationHomeo_mem_half ha (h.symm z)]
  exact not_congr (by rw [← hh, h.apply_symm_apply])

theorem halfCompl_subset_depCut (J : Junction) (κ : Shape) (x : DepChord) :
    halfᶜ ⊆ depCut J κ x :=
  (depShift_compl_half J κ x).symm ▸ image_mono subset_union_left

theorem isClosed_depCut (J : Junction) (κ : Shape) (x : DepChord) : IsClosed (depCut J κ x) := by
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  exact (depShift J κ x).isClosedMap _ (hhalf.isClosed_compl.union (isClosed_iUnion_of_finite
    fun t => (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed))

theorem isComp_depCut {J : Junction} {κ : Shape} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J κ r N₀ B₀) : IsComp (depCut J κ x)ᶜ (x.zoomed J κ).region := by
  set h := depShift J κ x with hh
  have e0 : (half \ ⋃ t, (x.c t).trace) = (halfᶜ ∪ ⋃ t, (x.c t).trace)ᶜ := by
    rw [compl_union, compl_compl, Set.sdiff_eq]
  obtain ⟨z, hz, e⟩ := e0 ▸ ok.region
  have hcompl : h '' (halfᶜ ∪ ⋃ t, (x.c t).trace)ᶜ = (depCut J κ x)ᶜ :=
    image_compl_eq h.bijective
  refine ⟨h z, hcompl ▸ mem_image_of_mem h hz, ?_⟩
  have hreg : (x.zoomed J κ).region = h '' x.d.region := by
    show (h ∘ x.d.f) '' half = h '' (x.d.f '' half)
    rw [image_comp]
  rw [hreg, e, h.image_connectedComponentIn hz, hcompl]

theorem depFlank_banks {J : Junction} {κ : Shape} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J κ r N₀ B₀) (s : Side) (u : ℝ) (hu : u ∈ s.ray) :
    (x.zoomed J κ).f (realPt u) ∈ depFlank J κ x s := by
  show depShift J κ x (x.d.f (realPt u)) ∈ _
  exact mem_image_of_mem _ (ok.banks s (mem_image_of_mem _ (mem_image_of_mem _ hu)))

/-- **The design of the departure comparison.** The first block is `DeparturePieces`' own, on the
alternative chord and the gate. The second places the images of the alternative chart: `K` is the
complement of the alternative region. -/
def DepartureDesign : Prop :=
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
            (κ = .redraw ∨ κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box κ).F.K, ∀ u, (J.box κ).F.rear u → (J.box κ).F.segment u = c →
                (J.box κ).X.longer.beyond (alt k).reverse (r ∘ Side.opp) δ u) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          -- the images of the alternative chart
          (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ (alt k).region ∧ (alt k).f pole ∈ K ∧
            (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J κ).region) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (depCut J κ x \ K)) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∈ K →
              (alt k).f q ∈ depCut J κ x ∧ IsPreconnected (K \ {(alt k).f q}))) ∧
          -- the line
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (alt k).f (realPt y) ∉ depFlank J κ x s.opp ∧
            (alt k).f (realPt y) ≠ (x.zoomed J κ).launch ∧
            (alt k).f (realPt y) ≠ (x.zoomed J κ).goal ∧
            (alt k).w.cum s |y| = r s) ∧
          -- the goal is cut off by the gate, in both charts
          (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
            ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
              (∃ u ∈ S, (x.zoomed J κ).f u = (alt k).f (gate k i (1 + rCenter))) ∧
              Disjoint ((x.zoomed J κ).f '' S) ((alt k).f '' (gate k i '' transverse))) ∧
          -- the shields
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box κ).F.front (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box κ).F.front (c.map (x.zoomed J κ).f) →
              (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
                c'.map (alt k).f = c.map (x.zoomed J κ).f ∧
                (x.zoomed J κ).f '' c.trace ⊆ (alt k).f '' c'.trace) ∧
              ∀ u ∈ c.trace, ∀ v ∈ closure half,
                (x.zoomed J κ).f v = (x.zoomed J κ).f u → v = u))

theorem departurePieces_of_design (h : DepartureDesign) : DeparturePieces := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, fun x ok => ?_⟩
  obtain ⟨hA, ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hon⟩, hline, ⟨hpc, i, hcap, S, hSc, hSh, hSp,
    ⟨u, huS, hu⟩, hdis⟩, hsh⟩ := hx x ok
  have hQ := hA.1
  set d := x.zoomed J κ with hd
  set k := x.key J with hk
  set Q := altPart alt core gate k with hQd
  have hQg : Q.d.good := hQ.1
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  have hl : Q.d.launch = d.launch := hA.2.1.trans (hpoint.trans ok.launch.symm)
  have hR : Regions d Q :=
    regions_of_image hQ hQg hK (isClosed_depCut J κ x) hhK (halfCompl_subset_depCut J κ x)
      hΩ (isComp_depCut ok) hpole hmeet hfar hon (depChord_localAt_launch J κ x ok)
  refine ⟨hA, hR, fun φ hc => ?_⟩
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h0 : φ (pt 0) = pt 0 :=
    change_fixes ok.good hc.agree hc.maps zero_mem_closure_half (Or.inl h0c) hl hR.launch
  have hDT : d.region ⊆ (depCut J κ x)ᶜ := by
    obtain ⟨z0, -, e⟩ := isComp_depCut ok
    rw [hd, e]
    exact connectedComponentIn_subset _ _
  have hgoalT : d.f pole ∈ depCut J κ x := by
    refine halfCompl_subset_depCut J κ x fun hm => ?_
    have hg : d.f pole = J.e.turn pole := ok.goal
    rw [hg] at hm
    cases he : J.e
    · rw [he] at hm
      obtain ⟨w, -, e⟩ := hm
      exact OnePoint.coe_ne_infty w e
    · rw [he] at hm
      have e1 : End.top.turn pole = pt 0 := by
        show dilation (-1) (invert pole) = pt 0
        have : invert pole = pt 0 := rfl
        rw [this]
        show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
        rw [mul_zero]
      rw [e1] at hm
      obtain ⟨w, hw, e⟩ := hm
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  -- the values on the line
  have hL : LineValues d Q φ := by
    refine lineValues_of_image (T := depCut J κ x) (W := J.e.near (-(20 * J.L)))
      (F := depFlank J κ x) hQ ok.good hc h0 (fun h => absurd h hpc) r hDT ok.clean
      ok.readings (fun s y hy hq => (hline s y hy hq).2.2.2.2) (depFlank_banks ok)
      fun s y hy hq => ?_
    obtain ⟨hW, hF, hf0, hfp, -⟩ := hline s y hy hq
    have hrn : realPt y ∉ half := by
      rintro ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)
    have hK' : Q.d.f (realPt y) ∈ K :=
      boundary_mem_cut hK hhK hΩ hQg.2.1 hpole (fitDom_subset_closure hQ hq) hrn
    exact ⟨(hon _ hq hK').1, hW, hF, hf0, hfp⟩
  -- the cap of the goal in the chart of the chord
  set g1 : Sph := Q.gate i (1 + rCenter) with hg1
  have h1w : (1 + rCenter : ℂ) ∈ rect := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [rCenter]
  have hg1D : g1 ∈ fitDom Q :=
    Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (rect_subset_withRails h1w)⟩)
  have hg1h : g1 ∈ half := (hQ.2.2.1 i).2.2.1 h1w
  have hg1R : Q.d.f g1 ∈ d.region := (hR.near g1 hg1D).self_of_nhdsWithin hg1h
  have hin : ∀ v ∈ closure half, d.f v = Q.d.f g1 → v ∈ half := fun v hv e => by
    by_contra hvh
    have := boundary_mem_cut (isClosed_depCut J κ x) (halfCompl_subset_depCut J κ x)
      (isComp_depCut ok) ok.good.2.1 hgoalT hv hvh
    exact hDT (e ▸ hg1R) this
  have hφg : u = φ g1 := by
    have e2 : d.f (φ g1) = Q.d.f g1 := hc.agree hg1D
    exact ok.good.2.1.1.2.2.1.injOn (hin u (hSh huS) hu) (hin _ (hc.maps hg1D) e2)
      (hu.trans e2.symm)
  have hcap' : (pull d Q φ).inCap i pole := by
    change pole ∈ connectedComponentIn (closure half \ ((φ ∘ Q.gate i) '' transverse)) (φ g1)
    have hsub : S ⊆ closure half \ ((φ ∘ Q.gate i) '' transverse) := by
      intro v hv
      refine ⟨hSh hv, ?_⟩
      rintro ⟨w, hw, e⟩
      have hwr : w ∈ withRails := hw.1
      have hgw : Q.gate i w ∈ fitDom Q := Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hwr⟩)
      refine Set.disjoint_left.1 hdis (mem_image_of_mem _ hv)
        ⟨Q.gate i w, mem_image_of_mem _ hw, ?_⟩
      change φ (Q.gate i w) = v at e
      rw [← e]
      exact (hc.agree hgw).symm
    exact hSc.subset_connectedComponentIn (hφg ▸ huS) hsub hSp
  refine ⟨hL, Or.inr ⟨i, hcap, hcap'⟩, ?_⟩
  exact shieldsAll_pair hQ hQg hc (fun c a b e => (hsh c a b e).1)
    (fun c a b e hu => ((hsh c a b e).2 hu).1) (fun c a b e hu => ((hsh c a b e).2 hu).2)

theorem departureStmt_of_design (h : DepartureDesign) : DepartureLocalStmt :=
  departureLocal_of_geometry (departureGeometry_of_pieces (departurePieces_of_design h))

end Lib.N11_4F
end IGBlueprint
