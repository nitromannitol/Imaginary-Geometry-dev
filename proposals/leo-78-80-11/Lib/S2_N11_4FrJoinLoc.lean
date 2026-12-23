import IGBlueprint.Lib.S2_N11_4FrJoinDes

/-!
# Node 11.4: from the design to the departure comparison, one junction and one shape at a time

The proofs of `departurePieces_of_design`, `departureGeometry_of_pieces` and `departureLocal_of_geometry` with `J` and `κ`
fixed, and with any clause `Rt` for the room after a rear segment. `openRouteR` is `BoxData.openRoute` with `Rt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

variable (Rt : Tube → ChordData → (Side → ℝ) → ℝ → Curve → Prop)

/-- `BoxData.openRoute` with `Rt`. -/
def openRouteR (F : BoxData) (A : Comparison 1) (r : Side → ℝ) (δ : ℝ) (c : Curve) : Prop :=
  ∀ u, F.rear u → F.segment u = c → Rt F.outer A.alt.d.reverse (r ∘ Side.opp) δ u

/-- What `DepartureGeometry` asks for the junction `J` and the shape `κ`. -/
def GeometryAtR (J : Junction) (κ : Shape) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop :=
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, x.OK J κ r N₀ B₀ →
          let k := x.key J
          let Q := altPart alt core gate k
          Partition.validW Q N B δ ∧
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
              Rt (J.box κ).X.longer (alt k).reverse (r ∘ Side.opp) δ u) ∧
          (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H) ∧
          ∃ φ : SphereMap, Fit (x.zoomed J κ) Q φ ∧
            (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.front

/-- What `DepartureLocalStmt` asks for the junction `J` and the shape `κ`. -/
def LocalStmtAtR (J : Junction) (κ : Shape) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop :=
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 1 → ℂ → Sph), Measurable alt ∧
        ∀ x : DepChord, x.OK J κ r N₀ B₀ →
          ∃ A : Comparison 1, departureW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J) ∧
            A.alt.d.launch = (J.box κ).F.point ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box κ).F.K, openRouteR Rt (longerBox (J.box κ)) A r δ c) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails

/-- `DepartureStmt` at one shape, with `Rt`. -/
def DepartureStmtAtR (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∀ x : DepChord, x.OK J κ r N₀ B₀ →
        ∃ A : Comparison 1, departureW (J.box κ).F A r N B δ H ∧ A.before.d = x.zoomed J κ ∧
          A.alt.d.launch = (J.box κ).F.point ∧
          (κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            ∀ c ∈ (J.box κ).F.K, openRouteR Rt (longerBox (J.box κ)) A r δ c)

variable {Rt}

theorem geometry_of_designR {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (h : DesignAtR Rt J κ r N₀ B₀) : GeometryAtR Rt J κ r N₀ B₀ := by
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h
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
  obtain ⟨φ, hc, hfit⟩ := exists_fit hQ ok.good hR hl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hA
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
  refine ⟨a1, a2, a3, a4, a5, a6, a7, φ, hfit hL (Or.inr ⟨i, hcap, hcap'⟩), ?_⟩
  exact shieldsAll_pair hQ hQg hc (fun c a b e => (hsh c a b e).1)
    (fun c a b e hu => ((hsh c a b e).2 hu).1) (fun c a b e hu => ((hsh c a b e).2 hu).2)

theorem local_of_geometryR {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (h : GeometryAtR Rt J κ r N₀ B₀) : LocalStmtAtR Rt J κ r N₀ B₀ := by
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h
  refine ⟨max N (max N₀ J.N), max B B₀, δ, max H J.H, lt_max_of_lt_left hB, hδ,
    lt_max_of_lt_left hH,
    boxValid_mono hbox.valid ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _),
    alt, fun k i z => (alt k).f (gate k i z), halt, fun x ok => ?_⟩
  obtain ⟨hQ, hlaunch, hch, hbey, ⟨E, hE, hEb, hE1, hE2, hE3⟩, hroute, hlev, φ, F, hsh⟩ := hx x ok
  have hNle : N ≤ max N (max N₀ J.N) := le_max_left _ _
  have hBle : B ≤ max B B₀ := le_max_left _ _
  have hd : (x.zoomed J κ).bounded (max N (max N₀ J.N)) (max B B₀) :=
    bounded_mono ok.bounded ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _)
  have hQ' := partition_validW_mono hQ hNle hBle
  have hplace : ∀ i, EqOn ((pair (x.zoomed J κ) (altPart alt core gate (x.key J)) φ).before.place i)
      (fun z => (alt (x.key J)).f (gate (x.key J) i z)) withRails := fun i z hz =>
    F.agree (gate_mem_fitDom (altPart alt core gate (x.key J)) i hz)
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  refine ⟨pair (x.zoomed J κ) (altPart alt core gate (x.key J)) φ,
    ⟨pair_validW hQ' F hδ ok.good hd, ?_, hsh, ?_, hch, hbey,
      ⟨E, comparison_validW_mono hE hNle hBle, bands_mono hEb (le_max_left _ _), hE1, hE2, hE3⟩⟩,
    rfl, rfl, hlaunch, ?_, hplace⟩
  · intro i
    have hc : rCenter ∈ withRails := by
      refine ⟨by simp [rCenter], ?_, ?_⟩ <;> simp [rCenter] <;> norm_num
    rw [hplace i hc]
    exact (hlev i).trans (le_max_left _ _)
  · rw [hpoint]
    exact ok.launch
  · intro hk he c hc u hu hs
    exact hroute hk he c hc u hu hs

/-- One shape at a time: the design gives the local departure comparison. -/
theorem local_of_designR {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (h : DesignAtR Rt J κ r N₀ B₀) : LocalStmtAtR Rt J κ r N₀ B₀ :=
  local_of_geometryR hJ hκ (geometry_of_designR hJ hκ h)

/-- **`DepartureLocalStmt` at the shape `free`**, with `Rt`, from the two room statements. -/
theorem localStmt_freeR (hRt : Shrinks Rt) (P5 : FrontRoomStep) (P6 : RearRoomR Rt) (J : Junction) (hJ : J.OK)
    (hU : ∃ c, Uses (J.box .free).X J.e c) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) :
    LocalStmtAtR Rt J .free r N₀ B₀ :=
  local_of_designR hJ (show J.allows .free from trivial) (design_freeR hRt P5 P6 J hJ hU r hr N₀ B₀)

/-- **`DepartureStmt` at the shape `free`**, with `Rt`, from the two room statements. -/
theorem departureStmtAt_freeR (hRt : Shrinks Rt) (P5 : FrontRoomStep) (P6 : RearRoomR Rt) :
    DepartureStmtAtR Rt .free := by
  intro J hJ _ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, -, hx⟩ := localStmt_freeR hRt P5 P6 J hJ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, -, h3, h4, -⟩ := hx x ok
  exact ⟨A, h1, h2, h3, h4⟩

end Lib.N11_4Fre
end IGBlueprint
