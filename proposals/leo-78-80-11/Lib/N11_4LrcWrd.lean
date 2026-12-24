import IGBlueprint.Lib.N11_4TrimRoot
import IGBlueprint.Lib.N11_4LabelRoom

/-! # Node 11.4: the words of the middle comparison with the room clause

`TrimFramesL`, `TrimDesignL`, `MiddleTrimAtL` are `TrimFrames`, `TrimDesign` (`N11_4TrimRoot`) and `MiddleTrimAtS` (`N11_4RtmWrd`) for junctions which have
the clause `LabelRoom κ` (`N11_4LabelRoom`), as `FirstGatesF` asks it. The first gates are false without the clause, so the old words cannot be had from
them. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

/-- `TrimFrames`, for junctions with room. -/
def TrimFramesL (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ F : MidFrame,
    TrimCoherent J₀ J₁ κ r₀ r₁ ρ N₀ B₀ F ∧
    GateBounds F.place (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ F.place (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimFrameAt J₀ J₁ κ F x N B

/-- `TrimDesign`, for junctions with room. -/
def TrimDesignL (κ : Shape) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
      (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ), J₀.LabelRoom κ → J₁.LabelRoom κ →
      ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧
        ∃ (alt : (ℝ × ℝ) × Key → ChordData) (core : (ℝ × ℝ) × Key → SphereMap)
          (gate : (ℝ × ℝ) × Key → Fin 3 → Gate) (S : (ℝ × ℝ) × Key → PrefixStop)
          (keep : (ℝ × ℝ) × Key → Set Curve) (place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph)
          (core₀ : MidChord → SphereMap) (gate₀ : MidChord → Fin 3 → Gate)
          (into out g : ((ℝ × ℝ) × Key) × Curve → Curve)
          (E T : Set (((ℝ × ℝ) × Key) × Curve)),
          Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
          Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => ((alt p.1).f ∘ core p.1) p.2) ∧
          (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => (alt p.1).f (gate p.1 i p.2)) ∧
          Measurable into ∧ Measurable out ∧ Measurable g ∧
          MeasurableSet E ∧ MeasurableSet T ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
            let z := trim J₀ J₁ κ x
            let C := midCmp alt core gate S keep z x.d (core₀ x) (gate₀ x)
            (∀ c, g (z, c) = (C.A true).read C.S c ∧
              ((z, c) ∈ T ↔ (C.A true).confined C.S c ∧ (C.A true).read C.S c ∈ C.keep)) ∧
            Comparison.validW C N B δ ∧
            (∀ i, EqOn (C.before.place i) (place (x.key J₀ J₁ κ) i) withRails) ∧
            (∀ i, EqOn (C.before.place i) (fun w => (alt z).f (gate z i w)) withRails) ∧
            (∀ i, |level (C.before.place i rCenter) - J₀.e.sign * x.D₀| ≤ H ∨
              |level (C.before.place i rCenter) - J₁.e.sign * x.D₁| ≤ H) ∧
            EqOn (x.d.f ∘ C.before.core) ((alt z).f ∘ core z) (closure half) ∧
            (∀ e : Curve, e.trace ⊆ closure half → out (z, e) = e.map ((alt z).f ∘ core z)) ∧
            (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ E ∧ ∀ t,
              let P := C.A t
              let c := m.map (InverseOn P.d.f (closure half))
              P.confined C.S c ∧ P.read C.S c ∈ C.keep ∧ P.physical (P.read C.S c) = m) ∧
            (∀ a, (z, a) ∈ E → out (z, into (z, a)) = a) ∧
            (∀ b, (z, b) ∈ E → midGood J₀ J₁ κ z b → midGood J₀ J₁ κ (x.record J₀ κ) b) ∧
            Measurable ((C.A false).read C.S) ∧
            MeasurableSet {c | (C.A false).confined C.S c} ∧
            ∀ k, ordinary k → ∀ᵐ c ∂chordal k x.d.w,
              ((C.A false).confined C.S c ∧ (C.A false).read C.S c ∈ C.keep ↔
                (z, c.map x.d.f) ∈ midKept J₀ J₁ κ E) ∧
              ((C.A false).confined C.S c → (C.A false).read C.S c ∈ C.keep →
                (C.A false).read C.S c = into (z, midRead J₁ κ (z, c.map x.d.f)))) ∧
          ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
            x.key J₀ J₁ κ = y.key J₀ J₁ κ →
              (∀ Z : Region, x.d.agrees y.d Z →
                (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
              ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
                (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
                InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)

/-- **`MiddleTrimAtS`, for junctions with room.** -/
def MiddleTrimAtL (κ : Shape) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
      (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ), J₀.LabelRoom κ → J₁.LabelRoom κ →
      ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧
        ∃ (C : MidChord → Comparison 3) (alt : (ℝ × ℝ) × Key → ChordData) (place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph)
          (φ : (ℝ × ℝ) × Key → SphereMap) (pic : (ℝ × ℝ) × Key → Fin 3 → ℂ → Sph),
          Measurable alt ∧ (Measurable fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
          (Measurable fun p : ((ℝ × ℝ) × Key) × Sph => φ p.1 p.2) ∧
          (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => pic p.1 i p.2) ∧
          (∀ k, ordinary k → ∃ (R : Kernel ((ℝ × ℝ) × Key) Curve)
              (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)),
            IsFiniteKernel R ∧ Measurable rd ∧ Measurable phys ∧ MeasurableSet Kp ∧
            ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
              let z := trim J₀ J₁ κ x
              (C x).law k true = R z ∧
              (C x).law k false =
                ((x.d.law k).restrict {m | (z, m) ∈ Kp}).map (fun m => rd (z, m)) ∧
              (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ Kp ∧ phys (z, rd (z, m)) = m) ∧
              (∀ e : Curve, e.trace ⊆ closure half → phys (z, e) = e.map (φ z)) ∧
              (∀ m, (z, m) ∈ Kp → (phys (z, rd (z, m))).Prefix m) ∧
              (∀ᵐ m ∂(x.d.law k), (z, m) ∈ Kp → x.Arc J₀ J₁ κ (phys (z, rd (z, m)))) ∧
              ∀ m c, x.Arc J₀ J₁ κ m → m.Prefix c → (z, c) ∈ Kp ∧ rd (z, c) = rd (z, m)) ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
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
          ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → HalfFlanks y →
            x.key J₀ J₁ κ = y.key J₀ J₁ κ →
              (∀ Z : Region, x.d.agrees y.d Z → (C x).alt.d.agrees (C y).alt.d Z) ∧
              ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ, (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
                InOrder (C x).alt.d (C y).alt.d (J.e.near a)

end IGBlueprint.Lib.N11_4Lrc
