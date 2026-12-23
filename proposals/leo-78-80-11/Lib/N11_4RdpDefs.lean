import IGBlueprint.Lib.N11_4RdgRoot
import IGBlueprint.Lib.N11_4RomDef
import IGBlueprint.Lib.S2_N11_4FrJoinLoc
import IGBlueprint.Lib.N11_3RmuDef
import IGBlueprint.Lib.N11_4CrlDep

/-!
# Node 11.4, `DepPart`: the open steps

`RearStep`, `IdleStep`: room for the reversed alternative chord after a rear segment, at an end with an active shield and at an end
without one. `AgreeStep`: two pairs of shields whose arcs match near the end have regions which agree there.
`DesignBody`, `LocalBody` are the texts of `DesignAtR` and `LocalStmtAtR` with the alternative chord named.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rdp

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)

/-! ### The open steps -/

/-- **Room after a rear segment, beside a shield.** The fixed sets are those of `N11_4RdgRoot`; `δ` does not depend on the chord. -/
def RearStep : Prop := ∀ J : Junction, 64 ≤ J.L → R11w.Rom.Site J .redraw → ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  IsClosed P → halfᶜ ⊆ P → Disjoint P (J.box .free).F.box.area → (∀ c ∈ J.midK J.i, Disjoint P c.trace) →
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) → P ∩ K₁ ⊆ (Win J)ᶜ →
  ∀ (r : Side → ℝ) (ε : ℝ) (N₀ : ℕ) (B₀ : ℝ), ∃ δ : ℝ, 0 < δ ∧
    ∀ x : DepChord, x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
      ∀ (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
        RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ → ∀ u, (J.box .redraw).F.rear u →
          (J.box .redraw).F.segment u ∈ (J.box .redraw).F.K →
            beyondU (J.box .redraw).F.outer a.reverse (r ∘ Side.opp) δ u

/-- **Room after a rear segment, without a shield**: the flanks run along the line, the domain is that of the free chord. The room is in
the longer tube, as for the free chord. -/
def IdleStep : Prop := ∀ J : Junction, J.OK → (∀ s, J.e.wallValue (J.p.wall s) = 0) →
  ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  IsClosed P → halfᶜ ⊆ P → Disjoint P (J.box .free).F.box.area →
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) → P ∩ K₁ ⊆ (Win J)ᶜ →
  ∀ (r : Side → ℝ) (ε : ℝ) (N₀ : ℕ) (B₀ : ℝ), ∃ δ : ℝ, 0 < δ ∧
    ∀ x : DepChord, x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
      ∀ (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
        RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ → ∀ u, (J.box .redraw).F.rear u →
          (J.box .redraw).F.segment u ∈ (J.box .redraw).F.K →
            beyondU (J.box .redraw).X.longer a.reverse (r ∘ Side.opp) δ u

/-- **Shields which match near the bottom have the same region there**, with the same accesses. -/
def AgreeStep : Prop := ∀ S S' : Shields, usable S → usable S' → ∀ h : ℝ,
  (∀ t : Side, OrderedMatch (End.bottom.near h) (t.select S.1 S.2) (t.select S'.1 S'.2)) →
    ∀ α β : ℝ, (R11w.Crl.between α β S).agrees (R11w.Crl.between α β S') (End.bottom.near h)

/-! ### Texts with the alternative chord named -/

section
variable (Rt : Tube → ChordData → (Side → ℝ) → ℝ → Curve → Prop) (J : Junction) (κ : Shape) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ)
  (N : ℕ) (B δ H : ℝ) (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate)

/-- The text of `DesignAtR` after its data. -/
def DesignBody : Prop :=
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
            Rt (J.box κ).X.longer (alt k).reverse (r ∘ Side.opp) δ u) ∧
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

theorem designAt_iff : DesignAtR Rt J κ r N₀ B₀ ↔ ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
    ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
      Measurable alt ∧ DesignBody Rt J κ r N₀ B₀ N B δ H alt core gate := Iff.rfl

end

end Lib.N11_4Rdp
end IGBlueprint
