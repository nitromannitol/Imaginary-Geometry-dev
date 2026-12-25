import IGBlueprint.Lib.PrintedP5HeightLine
import IGBlueprint.Lib.PrintedP5CommonArc
import IGBlueprint.Lib.ArcRayAll

/-!
# IG IV, Theorem 1.7: the lines have heights

`arcCanon`: every simple arc of a line is the path of a canonical ray with bank values. With this and
`commonArc` only one named hypothesis is left in the existence of the heights of one line and of two lines:
`RayBanks`, the values of the mean of a stopped ray at its banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- Every simple arc of a line, moved to the origin, is the path of a canonical ray which has bank values. -/
theorem arcCanon {k : ℝ} (hk : 0 < k) : ArcCanon k := by
  intro a s r hsr hc hi
  obtain ⟨E, T, h1, h2, h3⟩ := ArcRay.s6bLine a s r hsr hc hi
  exact ⟨E, T, h1, h2 k hk, h3⟩

variable {b : Background} {p : Seed}

/-- **One line.** Every line has a height, given the bank values of the stopped rays. -/
theorem exists_height_of_banks (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h3 : ∀ (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay), PlaneVersion (sd p.q) F →
      RayBanks b p ⟨hp.1, hk⟩ hG F)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ} {F : Fld b.U → OffRay}
    (hF : OffGraph b p u v F) : ∃ (W : ArcRule) (N : ℝ → Fld b.U → ℤ), IsHeight b p v F W N :=
  exists_isHeight hb hp ⟨hp.1, hk⟩ (commonArc hp.1 hk) (arcCanon hp.1) h3 h0 hu hF

/-- **Two lines.** Two lines of one field have heights which stand together on their union, given the bank values of
the stopped rays. -/
theorem exists_heights_of_banks (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h3 : ∀ (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay), PlaneVersion (sd p.q) F →
      RayBanks b p ⟨hp.1, hk⟩ hG F)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂) :
    ∃ (W₁ W₂ : ArcRule) (N₁ N₂ : ℝ → Fld b.U → ℤ), IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ :=
  exists_isHeightPair hb hp ⟨hp.1, hk⟩ (commonArc hp.1 hk) (arcCanon hp.1) h3 h0 hu₁ hu₂ hF₁ hF₂

end IGBlueprint.PrintedP5
