import IGBlueprint.Lib.N72_7FinFotDefs
import IGBlueprint.Lib.N72_4FinAsm

/-!
# Node 72.7, `NearStep`: the picture after the collision

After the collision, in turns, nothing of the cone is left: the pair `fut p x` and the band `d` of its path from the root. `rootField` is the passage field in this coordinate,
with the height of the lift; the turn of the embedding does not occur in it. `Spot` is the picture of `Near` in this coordinate. It has no clause on the turn of the bank and no
point of the cover or of the circle: as the picture may be taken small, those clauses of `Near` are not random.

`SpotStep` is the random part of `NearStep`. The rest is proved: `N72_7FinFnrFld` (the field), `N72_7FinFnrWnd` (`wind`), `N72_7FinFnrAsm` (`nearStep_of`).

The start `σ₀` of the picture is no arbitrary time. At an inner tip, for `K < 8`, the two sides of the past meet near the tip, and `φ` is not injective on the closed half-plane. It
is the first landing on the line beyond a rational level: there one side is the new line and the other the simple outer side of the past. These landings go to the foot.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_4Fin (fut Fut)
open IGBlueprint.Lib.N72_7Fin.Fot (Extreme bp)
open QuantumZipper (H)

/-- The field after the collision at the driver `w`, in turns, read in the small chart `ζ` with the turn `e` (the map to the disc is not injective on the half-plane, so there is
no field in turns by itself). The height is the one of the lift: on the lap it is `lam p.K - π chi(dual p.K)`, the outward height of the bare word on the positive line. -/
def rootField (p : ConeProfile) (w : ℝ) (h : DiskField) (ζ : ℂ → ℂ) (e : ℂ → ℝ) : HField :=
  pullAdd hWin (fun y => cis w * Complex.exp (2 * π * Complex.I * ζ y))
    (fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + p.circular.strength p.K) * (w + 2 * π * (ζ y).re) - p.b * (2 * π * (ζ y).im) - chi (dual p.K) * e y) (-h)

/-- **The picture at the foot**, in turns. `φ` brings the half-plane to a small domain with the foot on its edge; there the path from the time `σ₀` on is the path of the bare sample
`g`, and near the foot the field is its field. -/
structure Spot (p : ConeProfile) (w : ℝ) (d : ConeCollision) (g : HField) (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region)
    (q v₀ v₁ σ₀ σ₁ : ℝ) : Prop where
  ext : Extended φ half (φ '' half)
  inj : InjOn φ (closure half)
  sub : φ '' half ⊆ half
  foot : φ (realPt q) = realPt d.foot
  line : ∃ ε > 0, ∀ y ∈ Icc (q - ε) (q + ε), φ (realPt y) ∈ realPt '' Ioo (-1) 0
  extr : Extreme (bp p.K g) q v₀ v₁
  mem : 0 ≤ σ₀ ∧ σ₀ < σ₁ ∧ σ₁ ≤ 1
  path : ((bp p.K g).part 0 v₁).map φ = d.future.part σ₀ σ₁
  alone : ∃ N ∈ 𝓝 (realPt d.foot), ∀ σ ∈ Icc (0 : ℝ) 1, d.future.run σ ∈ N → σ ∈ Icc σ₀ σ₁
  turn : Lift H (localCoord (φ ∘ exchange)) e
  flat : Tendsto e (𝓝[H] ((-q⁻¹ : ℝ) : ℂ)) (𝓝 0)
  opn : IsOpen O
  win : onSphere V = O ∩ half
  here : realPt (-q⁻¹) ∈ O
  field : restrictField V (centeredOut (dual p.K) g) = restrictField V (rootField p w d.field (localCoord (φ ∘ exchange)) e)

/-- **The random part of `NearStep`**: the pair after the collision, near the foot, in arbitrarily small neighbourhoods. The embedding, the banks and the circle do not occur.
It is asked under `markedLaw`, not for each law `one p w`: null sets for each `w` do not make a null set, if nothing is said on measurability. -/
def SpotStep : Prop := ∀ p, Fit p → ∀ 𝒢 : Set HField, (∀ᵐ g ∂(Word.bare).field p.K, g ∈ 𝒢) →
  ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d : ConeCollision, Fut p (fut p x) d → ∀ N ∈ 𝓝 (realPt d.foot),
    ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ),
      Spot p (x.1.W (T p x.1)) d g φ e V O q v₀ v₁ σ₀ σ₁ ∧ φ '' closure half ⊆ N

end IGBlueprint.Lib.N72_7Fin.Fnr
