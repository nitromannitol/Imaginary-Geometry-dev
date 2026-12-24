import IGBlueprint.Lib.N11_4TrimChoiceOffA

/-! # Node 11.4: the path step from the joins and the finishing step -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

namespace Choice

/-- From the two joins to the path. -/
def Finish (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W _ x₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → (J₀.box κ).K.Nonempty →
    (∀ (D : ℝ) (t : Side), J₀.e.turn '' t.physicalRay = realPt '' Iio 0 →
      dirOf J₀ κ x₀ D t.opp < dirOf J₀ κ x₀ D t) →
    (∀ (b : Bridge J₀ κ x) (p q : Sph), AtPast J₀ κ x p → AtDeep J₀ κ x₀ x q →
      q ∈ connectedComponentIn (setA J₀ J₁ κ phys x b)ᶜ p) →
    (∀ (b : Bridge J₀ κ x) (p q : Sph), AtPast J₀ κ x p → AtDeep J₀ κ x₀ x q →
      q ∈ connectedComponentIn (setB J₀ J₁ κ x₀ x b)ᶜ p) →
    RoughPath J₀ J₁ κ x₀ W (trim J₀ J₁ κ x)

theorem pathStep_of (κ : Shape) (o : SideOrder κ) (h : PastHalf κ) (w : TailsOffWall κ)
    (b : OffB κ) (f : Finish κ) : PathStep κ := by
  have m := midMet κ
  have a := offA_joined κ
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs
  exact f J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs (m J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ)
    (o J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ)
    (a J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs (h J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok))
    (b J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs (h J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok) (m J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ) (w J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ))

/-- `ExistsStep` for `.redraw` from the five statements which are left. -/
theorem existsStep_redraw (o : SideOrder .redraw) (h : PastHalf .redraw) (w : TailsOffWall .redraw)
    (b : OffB .redraw) (f : Finish .redraw) : ExistsStep .redraw :=
  existsStep_of_path _ (pathStep_of _ o h w b f)

end Choice

end IGBlueprint.Lib.N11_4
