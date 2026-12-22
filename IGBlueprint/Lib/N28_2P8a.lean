import IGBlueprint.Lib.N28_2P8aStep
import IGBlueprint.Lib.N28_2P8d
import IGBlueprint.Lib.N28_2P8eFrame

/-!
# Node 28.2, piece P8a: the step at one contact

`contact_step`: an ordinary helper which arrives together with the conical ray at a contact with its last loop leaves
together with it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC Fine Track)

namespace IGBlueprint.Lib.N28_2P8

/-- **The step at one contact.** -/
theorem contact_step {k : ℝ} (hk : flowing k) {𝒩 : Set Nest} (h𝒩 : ∀ N ∈ 𝒩, N.valid) (hN : NestLand 𝒩) {O V : Window}
    (hOV : O ≤ V) {h : Fld O} {g : Fld V} (hg : restrictField O g = h) {a c₀ c : Passage} (pa : IsPath a)
    (p₀ : IsPath c₀) (pc : IsPath c) (hs : SelfLand 𝒩 k h a) (hr : Recurs a) (hp : PairLand 𝒩 k g c₀ c)
    {u t S s y : ℝ} (hC : Contact a u t S s y) (hO : a.pos s ∈ points O) {y₀ y₁ : ℝ} {σ : ℝ → ℝ}
    (hy : y ∈ Ioo y₀ y₁) (hF : Follows a c₀ y₀ y₁ σ) {z₀ z₁ : ℂ} (s₀ : Seeded c₀ z₀) (s₁ : Seeded c z₁)
    (n₀ : z₀ ≠ a.pos s) (n₁ : z₁ ≠ a.pos s) {v : ℝ} (hv : c.fresh v) (he : a.pos s = c.pos v)
    (hi : a.matchedIn c k s v) : a.matchedOut c k s v :=
  N28_2P8a.contact_step_of
    (fun pa pc _ hN _ hχ _ _ _ _ _ _ _ _ h1 h2 hω hτ hs hI hi hc hv hvI hci he hm =>
      matched_of_rides pa pc hN hχ h1 h2 hω hτ hs hI hi hc hv hvI hci he hm)
    (fun pa p₀ pc _ _ _ _ _ _ hC hV _ _ _ hy hF _ _ h₀ h₁ n₀ n₁ _ _ _ hr₀ hrI hω hωm hωp hωs hv =>
      exists_frame pa p₀ pc hC hV hy hF h₀ h₁ n₀ n₁ hr₀ hrI hω hωm hωp hωs hv)
    hk h𝒩 hN hOV hg pa p₀ pc hs hr hp hC hO hy hF s₀ s₁ n₀ n₁ hv he hi

end IGBlueprint.Lib.N28_2P8
