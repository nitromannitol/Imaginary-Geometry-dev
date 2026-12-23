import IGBlueprint.Lib.S2_N11_4ProtectedStroke
import IGBlueprint.Lib.N11_4JnsDefs

/-!
# Node 11.4: the facts of the middle for chords with given flanks

`MidFactsAt c` is `MidFacts` for chords with the flanks `c` only; `facts_of` gives them from the clauses of `MiddleAt .free`.
Made by a script.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Jns

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke

/-- What the middle statement gives at one level `k`, for chords with the flanks `c`. -/
structure MidFactsAt (k : ℝ) (J₀ J₁ : Junction) (c : Side → Curve) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (N : ℕ) (B δ : ℝ) (C : MidChord → Comparison 3) (R : Kernel ((ℝ × ℝ) × Key) Curve)
    (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)) : Prop where
  fin : IsFiniteKernel R
  meas_rd : Measurable rd
  meas_phys : Measurable phys
  meas_Kp : MeasurableSet Kp
  valid : ∀ x : MidChord, x.c = c → x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → Comparison.validW (C x) N B δ
  ref : ∀ x : MidChord, x.c = c → x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → (C x).law k true = R (x.record J₀ .free)
  law : ∀ x : MidChord, x.c = c → x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → (C x).law k false =
    ((x.d.law k).restrict {m | (x.record J₀ .free, m) ∈ Kp}).map (fun m => rd (x.record J₀ .free, m))
  arc : ∀ x : MidChord, x.c = c → x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → ∀ m, x.Arc J₀ J₁ .free m →
    (x.record J₀ .free, m) ∈ Kp ∧ phys (x.record J₀ .free, rd (x.record J₀ .free, m)) = m
  pre : ∀ x : MidChord, x.c = c → x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → ∀ m, (x.record J₀ .free, m) ∈ Kp →
    (phys (x.record J₀ .free, rd (x.record J₀ .free, m))).Prefix m
  ae : ∀ x : MidChord, x.c = c → x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → ∀ᵐ m ∂(x.d.law k),
    (x.record J₀ .free, m) ∈ Kp → x.Arc J₀ J₁ .free (phys (x.record J₀ .free, rd (x.record J₀ .free, m)))
  stop : ∀ x : MidChord, x.c = c → x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → ∀ m c, x.Arc J₀ J₁ .free m → m.Prefix c →
    (x.record J₀ .free, c) ∈ Kp ∧ rd (x.record J₀ .free, c) = rd (x.record J₀ .free, m)

/-- The facts from `MiddleAt .free`, for flanks which are simple half chords. -/
theorem facts_of {k : ℝ} {J₀ J₁ : Junction} {c : Side → Curve} (hc : ∀ t, halfChord (c t) ∧ (c t).Simple) {r₀ r₁ : Side → ℝ}
    {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ : ℝ} {C : MidChord → Comparison 3} {R : Kernel ((ℝ × ℝ) × Key) Curve}
    {rd phys : ((ℝ × ℝ) × Key) × Curve → Curve} {Kp : Set (((ℝ × ℝ) × Key) × Curve)}
    (m1 : IsFiniteKernel R) (m2 : Measurable rd) (m3 : Measurable phys) (m4 : MeasurableSet Kp)
    (hv : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → N11_4Rdm2.HalfFlanks x → Comparison.validW (C x) N B δ)
    (mx : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → N11_4Rdm2.HalfFlanks x →
      let z := x.record J₀ .free
      (C x).law k true = R z ∧
      (C x).law k false = ((x.d.law k).restrict {m | (z, m) ∈ Kp}).map (fun m => rd (z, m)) ∧
      (∀ m, x.Arc J₀ J₁ .free m → (z, m) ∈ Kp ∧ phys (z, rd (z, m)) = m) ∧
      (∀ m, (z, m) ∈ Kp → (phys (z, rd (z, m))).Prefix m) ∧
      (∀ᵐ m ∂(x.d.law k), (z, m) ∈ Kp → x.Arc J₀ J₁ .free (phys (z, rd (z, m)))) ∧
      ∀ m c, x.Arc J₀ J₁ .free m → m.Prefix c → (z, c) ∈ Kp ∧ rd (z, c) = rd (z, m)) :
    MidFactsAt k J₀ J₁ c r₀ r₁ ρ N₀ B₀ N B δ C R rd phys Kp := by
  have hs : ∀ y : MidChord, y.c = c → N11_4Rdm2.HalfFlanks y := fun y e t => by rw [e]; exact hc t
  exact
    { fin := m1
      meas_rd := m2
      meas_phys := m3
      meas_Kp := m4
      valid := fun y e hy => hv y hy (hs y e)
      ref := fun y e hy => (mx y hy (hs y e)).1
      law := fun y e hy => (mx y hy (hs y e)).2.1
      arc := fun y e hy => (mx y hy (hs y e)).2.2.1
      pre := fun y e hy => (mx y hy (hs y e)).2.2.2.1
      ae := fun y e hy => (mx y hy (hs y e)).2.2.2.2.1
      stop := fun y e hy => (mx y hy (hs y e)).2.2.2.2.2 }

end IGBlueprint.Lib.N11_4Jns
