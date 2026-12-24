import IGBlueprint.Lib.N11_4TrimCommonChart

/-!
# Node 11.4: the clauses of the near side behind the gate

`SideGate` is a gate seen from the side `s` of the chart of the alternative chord: in the coordinates of the chart it is a crosscut of the
half-plane from `s.sign * e₁`, on the moved crossing, to `s.sign * e₂`, on a trimmed flank.  The first visit `rc` of the start of the crossing is
between `e₁` and `e₂`, and `rg = e₂`.
Two arcs of the closed half-plane with alternating ends on the line meet: `half_cross_four` in `N11_4TrimOrder`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

structure SideGate (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (Φ : MidRec → SphereMap) (x : MidChord)
    (s : Side) (i : Fin 2) (g : Gate) (y e₁ e₂ : ℝ) : Prop where
  end01 : y = 0 ∨ y = 1
  pos : 0 < e₁
  lt : e₁ < e₂
  cont : ContinuousOn g withRails
  inj : InjOn g withRails
  maps : MapsTo g rect half
  rails : ∀ w ∈ withRails \ rect, ∃ u : ℝ, g w = realPt u
  /-- the chart takes `g` to the gate -/
  pic : ∀ w ∈ withRails, midF J₁ κ Φ (trim J₀ J₁ κ x) (g w) = phys (x.key J₀ J₁ κ) i w
  first : g ⟨0, y⟩ = realPt (s.sign * e₁)
  last : g ⟨0, 1 - y⟩ = realPt (s.sign * e₂)
  moved : phys (x.key J₀ J₁ κ) i ⟨0, y⟩ ∈ movedCross J₀ κ (trim J₀ J₁ κ x)
  flank : ∃ t, phys (x.key J₀ J₁ κ) i ⟨0, 1 - y⟩ ∈ ((trim J₀ J₁ κ x).2.1 t).trace
  /-- the side `z.re < 0` of the gate is in the capped part -/
  front : ∀ w ∈ rect, w.re < 0 → phys (x.key J₀ J₁ κ) i w ∈ capPart J₀ J₁ κ phys x
  /-- and it is seen from the tip without crossing the gate -/
  base : ∃ C : Set Sph, IsPreconnected C ∧ C ⊆ half ∧ Disjoint C (g '' transverse) ∧ g ⟨-2, 1/2⟩ ∈ C ∧
    ∀ᶠ w in 𝓝[half] (pt 0), w ∈ C

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {i : Fin 2} {g : Gate} {y e₁ e₂ rc : ℝ}

/-- From the first visit of the start of the crossing to the far foot of the gate, the side stays in the window of the first end. -/
theorem side_near (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (arc : CompletionArc J₀ J₁ κ R x) (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂)
    (hrc : 0 < rc) (h₁ : e₁ ≤ rc) (h₂ : rc ≤ e₂)
    (hstart : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * rc)) =
      dilation (Real.exp (J₀.e.sign * ((trim J₀ J₁ κ x).1.1 + (J₀.box κ).off))) (trim J₀ J₁ κ x).2.2.start)
    (before : ∀ r, 0 ≤ r → r < rc → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ movedCross J₀ κ (trim J₀ J₁ κ x))
    (after : ∀ r, rc < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ movedCross J₀ κ (trim J₀ J₁ κ x)) :
    ∀ r ∈ Icc rc e₂, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x) := by
  sorry

/-- Behind the gate the side is off the closure of the capped part.  `one` is the single preimage of a boundary point off the crossing. -/
theorem side_off_cap (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂) (h₁ : e₁ ≤ rc)
    (one : ∀ r, rc < r → r < e₂ → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x) →
      ∀ v ∈ closure half, midF J₁ κ Φ (trim J₀ J₁ κ x) v = midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) →
        v = realPt (s.sign * r)) :
    ∀ r, rc < r → r < e₂ → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ closure (capPart J₀ J₁ κ phys x) := by
  sorry

/-- Just after the far foot of the gate the chart near the side lies in the capped part. -/
theorem side_on_cap (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂) :
    ∀ᶠ r in 𝓝[>] e₂, ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)),
      midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x := by
  sorry

end IGBlueprint.Lib.N11_4
