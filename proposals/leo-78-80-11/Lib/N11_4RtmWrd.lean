import IGBlueprint.Lib.N11_4Rdm2Wish

/-! # Node 11.4: the middle comparison with a trimmed reference, for flanks which are simple half chords

`MiddleTrimAtS κ` is `MiddleTrimAt κ` (`N11_4Rdm2Wish`) with one more hypothesis, `HalfFlanks`, at each chord which is compared: `MidChord.OK` does not
say how a flank without a label runs between the two windows, nor where it starts, and then the trimmed record can miss a part of it. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- The flanks of the chord are simple chords of the half plane from `0` to the pole. -/
def HalfFlanks (x : MidChord) : Prop := ∀ t, halfChord (x.c t) ∧ (x.c t).Simple

/-- **The middle comparison with a trimmed reference, for the shape `κ`, for chords whose flanks are simple half chords.** -/
def MiddleTrimAtS (κ : Shape) : Prop :=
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
              (∀ Z : Region, IsOpen Z → x.d.agrees y.d Z → (C x).alt.d.agrees (C y).alt.d Z) ∧
              ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ, (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
                InOrder (C x).alt.d (C y).alt.d (J.e.near a)

/-- The new words ask less. -/
theorem MiddleTrimAt.half {κ : Shape} (h : MiddleTrimAt κ) : MiddleTrimAtS κ := by
  intro J₀ J₁ E a₀ a₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, C, alt, place, φ, pic, h1, h2, h3, h4, h5, h6, h7⟩ := h J₀ J₁ E a₀ a₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, C, alt, place, φ, pic, h1, h2, h3, h4, fun k hk => ?_, fun x hx _ => h6 x hx, fun x y hx hy _ _ e => ⟨fun Z _ => (h7 x y hx hy e).1 Z, (h7 x y hx hy e).2⟩⟩
  obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := h5 k hk
  exact ⟨R, rd, phys, Kp, f1, f2, f3, f4, fun x hx _ => f5 x hx⟩

end IGBlueprint.Lib.N11_4Rdm2
