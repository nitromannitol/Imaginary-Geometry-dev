import IGBlueprint.Lib.N11_4Frames

/-! # Node 11.4: the middle comparison with a reference which sees only the RECORD of the flanks

`MiddleStmt` lets the alternative chord see the whole flanks. In the redrawing the flanks are the shields, and the reference law may
see only their record: the part between the cuts of the two shield labels. `MiddleTrimAt κ` is `MiddleStmt` for the shape `κ` with

* `x.trim` for `x.record` everywhere: the flanks are cut at the gates of their labels (`cutOf`), as in `Walks.record`;
* the common chart `φ` and the pictures `pic` of the gates as Borel functions of the trimmed record and the point;
* `phys` is the common chart applied to the curve, and the gates lie within `H` of the two heights;
* every flank of a chord which is compared is simple: a flank may not go back along itself and hide
  a finger between two visits of its cut;
* one more clause of locality: where the flanks match near an end, the alternative chords have their accesses in the same order.

The redrawing needs it for `κ = .redraw`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- Where the flank on the side `t` is cut at the end of `J`: at the gate of its label; a flank along the wall at the level of
the shields. For `κ = .redraw` these are the cuts `Copy.wCut` of the shields. -/
def cutOf (J : Junction) (κ : Shape) (t : Side) (D : ℝ) : Region :=
  match J.flank κ t with
  | some P => P.X.gate J.e (D + P.off)
  | none => extendedLevel J.e (J.deep D)

/-- What the alternative chord may depend on: the two heights, the flanks BETWEEN THE CUTS, and the crossing of the first box. -/
def trim (J₀ J₁ : Junction) (κ : Shape) (x : MidChord) : (ℝ × ℝ) × Key :=
  ((x.D₀, x.D₁), (fun t => (x.c t).betweenCuts fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁),
    x.cross J₀ κ)

/-- The accesses of the two chords in the window `Z` come in the same order: two boundary points which are seen from one connected part
of the window keep their order under the change of the chart. -/
def InOrder (a b : ChordData) (Z : Region) : Prop :=
  let T := localCoord (InverseOn b.f half ∘ a.f)
  ∀ O : Set ℂ, IsPreconnected O → O ⊆ H ∩ (a.f ∘ pt) ⁻¹' Z → ∀ x x' y y' : ℝ,
    a.f (realPt x) ∈ Z → a.f (realPt x') ∈ Z → (𝓝[O] (x : ℂ)).NeBot → (𝓝[O] (x' : ℂ)).NeBot →
    Tendsto T (𝓝[O] (x : ℂ)) (𝓝 (y : ℂ)) → Tendsto T (𝓝[O] (x' : ℂ)) (𝓝 (y' : ℂ)) → x < x' → y < y'

/-- **The middle comparison with a trimmed reference, for the shape `κ`.** -/
def MiddleTrimAt (κ : Shape) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
      (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ),
      ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧
        ∃ (C : MidChord → Comparison 3) (alt : (ℝ × ℝ) × Key → ChordData) (place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph)
          (φ : (ℝ × ℝ) × Key → SphereMap) (pic : (ℝ × ℝ) × Key → Fin 3 → ℂ → Sph),
          Measurable alt ∧ (Measurable fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
          (Measurable fun p : ((ℝ × ℝ) × Key) × Sph => φ p.1 p.2) ∧
          (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => pic p.1 i p.2) ∧
          (∀ k, ordinary k → ∃ (R : Kernel ((ℝ × ℝ) × Key) Curve)
              (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)),
            IsFiniteKernel R ∧ Measurable rd ∧ Measurable phys ∧ MeasurableSet Kp ∧
            ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → (∀ t, (x.c t).Simple) →
              let z := trim J₀ J₁ κ x
              (C x).law k true = R z ∧
              (C x).law k false =
                ((x.d.law k).restrict {m | (z, m) ∈ Kp}).map (fun m => rd (z, m)) ∧
              (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ Kp ∧ phys (z, rd (z, m)) = m) ∧
              (∀ e : Curve, e.trace ⊆ closure half → phys (z, e) = e.map (φ z)) ∧
              (∀ m, (z, m) ∈ Kp → (phys (z, rd (z, m))).Prefix m) ∧
              (∀ᵐ m ∂(x.d.law k), (z, m) ∈ Kp → x.Arc J₀ J₁ κ (phys (z, rd (z, m)))) ∧
              ∀ m c, x.Arc J₀ J₁ κ m → m.Prefix c → (z, c) ∈ Kp ∧ rd (z, c) = rd (z, m)) ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → (∀ t, (x.c t).Simple) →
            Comparison.validW (C x) N B δ ∧ (C x).before.d = x.d ∧
            (C x).alt.d = alt (trim J₀ J₁ κ x) ∧
            (∀ i, EqOn ((C x).before.place i) (place (x.key J₀ J₁ κ) i) withRails) ∧
            (∀ i, EqOn ((C x).before.place i) (pic (trim J₀ J₁ κ x) i) withRails) ∧
            (∀ i, |level ((C x).before.place i rCenter) - J₀.e.sign * x.D₀| ≤ H ∨
              |level ((C x).before.place i rCenter) - J₁.e.sign * x.D₁| ≤ H) ∧
            EqOn (x.d.f ∘ (C x).before.core) (φ (trim J₀ J₁ κ x)) (closure half) ∧
            ∀ m, x.Arc J₀ J₁ κ m → ∀ t,
              let P := (C x).A t
              let c := m.map (InverseOn P.d.f (closure half))
              P.confined (C x).S c ∧ P.read (C x).S c ∈ (C x).keep ∧
                P.physical (P.read (C x).S c) = m) ∧
          ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
            (∀ t, (x.c t).Simple) → (∀ t, (y.c t).Simple) → x.key J₀ J₁ κ = y.key J₀ J₁ κ →
              (∀ Z : Region, x.d.agrees y.d Z → (C x).alt.d.agrees (C y).alt.d Z) ∧
              ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ, (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
                InOrder (C x).alt.d (C y).alt.d (J.e.near a)

end IGBlueprint.Lib.N11_4Rdm2
