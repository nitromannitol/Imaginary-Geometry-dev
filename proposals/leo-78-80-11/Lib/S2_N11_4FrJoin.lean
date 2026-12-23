import IGBlueprint.Lib.S2_N11_4FreRoot
import IGBlueprint.Lib.S2_N11_4FrDRoot
import IGBlueprint.Lib.S2_N11_4FrGRoot
import IGBlueprint.Lib.S2_N11_4FrVPair
import IGBlueprint.Lib.S2_N11_4FrC
import IGBlueprint.Lib.S2_N11_4FrCLft

/-!
# Node 11.4: the walk-free departure from the two room statements

Six of the eight parts of `N11_4FreDefs` are proved; `FrontRoomStep` and `RearRoomStep` are the only hypotheses here.
`DesignAt` is the conclusion of `DepartureDesign` for one junction and one shape.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

/-- The model of the walk-free departure, from the two room statements. -/
theorem freeModelW_of_rooms (P5 : FrontRoomStep) (P6 : RearRoomStep) (J : Junction) (hJ : J.OK)
    (hU : ∃ c, Uses (J.box .free).X J.e c) (r : Side → ℝ) (hr : ∀ s, -2 < r s) : FreeModelW J r :=
  freeModelW N11_4FrD.domainStep N11_4FrC.chartStep N11_4FrG.gateStep N11_4FrC.liftStep N11_4FrC.markStep
    (N11_4FrV.reverseStep N11_4FrG.gateStep) P5 P6 J hJ hU r hr

/-- What `DepartureDesign` asks for the junction `J` and the shape `κ`. -/
def DesignAt (J : Junction) (κ : Shape) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop :=
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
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

theorem departureDesign_iff : DepartureDesign ↔ ∀ (J : Junction), J.OK → ∀ κ, J.allows κ →
    (∃ c, Uses (J.box κ).X J.e c) → ∀ (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (N₀ : ℕ) (B₀ : ℝ),
      DesignAt J κ r N₀ B₀ := Iff.rfl

/-- **`DepartureDesign` at the shape `free`**, from the two room statements. -/
theorem design_free (P5 : FrontRoomStep) (P6 : RearRoomStep) (J : Junction) (hJ : J.OK)
    (hU : ∃ c, Uses (J.box .free).X J.e c) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) :
    DesignAt J .free r N₀ B₀ :=
  departureDesign_free_of_steps N11_4FrD.domainStep N11_4FrC.chartStep N11_4FrG.gateStep N11_4FrC.liftStep N11_4FrC.markStep
    (N11_4FrV.reverseStep N11_4FrG.gateStep) P5 P6 J hJ hU r hr N₀ B₀

end Lib.N11_4Fre
end IGBlueprint
