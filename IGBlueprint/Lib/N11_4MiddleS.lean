import IGBlueprint.Lib.N11_4TrimRoot
import IGBlueprint.Lib.N11_4RtmWrd

/-!
# Node 11.4: the middle statement for flanks which are simple half chords

`MiddleStmtS` is `MiddleStmt` (`N11_4Frames`) with the hypothesis `HalfFlanks` at each chord which
is compared, where `MiddleTrimAtS` has it. It follows from `MiddleTrimAtS` for all shapes and the
measurability of the trimmed record.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2

/-- `MiddleStmt` for chords whose flanks are simple half chords. -/
def MiddleStmtS : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → ∀ κ, J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
      (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ),
      ∃ (N : ℕ) (B δ : ℝ), 0 < B ∧ 0 < δ ∧
        ∃ (C : MidChord → Comparison 3) (alt : (ℝ × ℝ) × Key → ChordData)
          (place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph), Measurable alt ∧
          (∀ k, ordinary k → ∃ (R : Kernel ((ℝ × ℝ) × Key) Curve)
              (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)),
            IsFiniteKernel R ∧ Measurable rd ∧ Measurable phys ∧ MeasurableSet Kp ∧
            ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
              let z := x.record J₀ κ
              (C x).law k true = R z ∧
              (C x).law k false =
                ((x.d.law k).restrict {m | (z, m) ∈ Kp}).map (fun m => rd (z, m)) ∧
              (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ Kp ∧ phys (z, rd (z, m)) = m) ∧
              (∀ m, (z, m) ∈ Kp → (phys (z, rd (z, m))).Prefix m) ∧
              (∀ᵐ m ∂(x.d.law k), (z, m) ∈ Kp → x.Arc J₀ J₁ κ (phys (z, rd (z, m)))) ∧
              ∀ m c, x.Arc J₀ J₁ κ m → m.Prefix c → (z, c) ∈ Kp ∧ rd (z, c) = rd (z, m)) ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
            Comparison.validW (C x) N B δ ∧ (C x).before.d = x.d ∧
            (C x).alt.d = alt (x.record J₀ κ) ∧
            (∀ i, EqOn ((C x).before.place i) (place (x.key J₀ J₁ κ) i) withRails) ∧
            ∀ m, x.Arc J₀ J₁ κ m → ∀ t,
              let P := (C x).A t
              let c := m.map (InverseOn P.d.f (closure half))
              P.confined (C x).S c ∧ P.read (C x).S c ∈ (C x).keep ∧
                P.physical (P.read (C x).S c) = m) ∧
          ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
            HalfFlanks x → HalfFlanks y →
            x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
              (C x).alt.d.agrees (C y).alt.d Z

theorem middleStmtS_of_trimAtS (hm : MidTrimMeasurable) (h : ∀ κ, MiddleTrimAtS κ) :
    MiddleStmtS := by
  intro J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨τ, hτm, hτ⟩ := hm J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, C, alt, place, φ, pic, halt, -, -, -, hlaw, hx, hloc⟩ :=
    h κ J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  refine ⟨N, B, δ, hB, hδ, C, fun z => alt (τ z), place, halt.comp hτm, fun k hk => ?_,
    fun x ok hsim => ?_, fun x y ox oy sx sy hkey Z hZ => (hloc x y ox oy sx sy hkey).1 Z hZ⟩
  · obtain ⟨R, rd, phys, Kp, hR, hrd, hphys, hKp, hR'⟩ := hlaw k hk
    have hpm : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => (τ p.1, p.2) :=
      (hτm.comp measurable_fst).prodMk measurable_snd
    refine ⟨R.comap τ hτm, fun p => rd (τ p.1, p.2), fun p => phys (τ p.1, p.2),
      (fun p => (τ p.1, p.2)) ⁻¹' Kp, inferInstance, hrd.comp hpm, hphys.comp hpm, hpm hKp,
      fun x ok hsim => ?_⟩
    have h' := hR' x ok hsim
    dsimp only at h'
    rw [hτ x ok] at h'
    obtain ⟨h1, h2, h3, -, h4, h5, h6⟩ := h'
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨hv, hd, ha, hp, -, -, -, harc⟩ := hx x ok hsim
    exact ⟨hv, hd, ha.trans (by rw [hτ x ok]), hp, harc⟩

/-- The new words ask less. -/
theorem middleStmtS_of_middleStmt (h : MiddleStmt) : MiddleStmtS := by
  intro J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, δ, hB, hδ, C, alt, place, halt, hlaw, hx, hloc⟩ :=
    h J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  refine ⟨N, B, δ, hB, hδ, C, alt, place, halt, fun k hk => ?_, fun x ok _ => hx x ok,
    fun x y ox oy _ _ => hloc x y ox oy⟩
  obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := hlaw k hk
  exact ⟨R, rd, phys, Kp, f1, f2, f3, f4, fun x ok _ => f5 x ok⟩

end IGBlueprint.Lib.N11_4
