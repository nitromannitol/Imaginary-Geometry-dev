import IGBlueprint.Lib.N27_4_LabelLaunch
import IGBlueprint.Lib.N27_4_SlotOnLabel
import IGBlueprint.Lib.N27_4_SlotRadius

/-! One radius for the slot on almost every label (Node 27.4, card 203). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem label_radius {k d c x θ : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {g : GatePair} (hg : g.steps.valid) (hw : g.freeAt k x θ) (hc : c + θ * chi k = d)
    {A : HField → Stage} {a : Stage} (ha : InnerStage a) {t : ℝ≥0} (ht : 0 < t)
    {Q : Measure HField} (hq : LabelLaunch k d t A a Q)
    {G : Set HField} {C : HField → Curve} {f : HField → ℂ → ℂ} {α : HField → ℂ → ℝ}
    {f₀ : ℂ → ℂ} {α₀ : ℂ → ℝ} (hd : DifferentiableOn ℂ f₀ H) (hi : InjOn f₀ H)
    (hl : Lift H f₀ α₀) (hb : SlotBoundary a t x f₀ α₀)
    (hgood : ∀ᵐ h ∂Q, h ∈ G ∧ C h = (A h).liftedFuture t ∧ f h = f₀ ∧ α h = α₀) :
    ∃ ε > 0, ∀ δ ∈ Ioo 0 ε, ∀ (n : MushroomNestSpec) (W : Window),
      let N := n.toNest
      let w := g.steps.word k x θ
      let T := fun h => coordField W (f h) (α h) (chi k) (shift h c)
      let μ := g.steps.law.map (restrictField W)
      W ≤ hWin → N.outer.flat ⊆ Ioo (-δ) δ →
      (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points W →
      AEMeasurable T Q → Q.map T ≪ μ →
      ∀ (J : Fld N.middle.inside → Curve) (E : Set HField),
        Measurable J → (N4_6.idLaunch w).agreement N k J →
        μ.map (slotField W N x θ k) = openingLaw k N (N4_6.idLaunch w) →
        SlotTest G E N δ (fun h => cutTransition (A h) t (f h) x)
          (J ∘ slotField W N x θ k ∘ T) C → ∀ᵐ h ∂Q, h ∈ E := by
  obtain ⟨hst, r, hr, hread⟩ := hq
  obtain ⟨ε, hε, hsr⟩ := slot_radius ha ht hk hg hw hr hd hi hl hb
  refine ⟨ε, hε, fun δ hδ n W => ?_⟩
  intro N w T μ hW hn hsub hT hac J E hJ hag hlaw hE
  obtain ⟨hwall, hN⟩ := hsr δ hδ
  obtain ⟨hthin, hmatch⟩ := hN n.toNest n.toNest_valid hn
  refine slot_on_label hk h41 hW n.toNest_valid hδ.1 hn hsub (freeAt_word_ready hk hg hw) hJ hag hlaw
    hT hac hE ha ht (link_hull ha t) hd hi hl hb.1 hc hb.2.1 hwall hmatch (hread n _ hthin) ?_
  filter_upwards [hgood, hst] with h h1 h2
  obtain ⟨g1, g2, g3, g4⟩ := h1
  obtain ⟨s1, s2, s3⟩ := h2
  refine ⟨g1, g2, ?_, ?_, s1, s2, s3⟩
  · funext z
    simp only [cutTransition, g3, s2, s3]
  · change coordField W (f h) (α h) (chi k) (shift h c) = _
    rw [g3, g4]

end IGBlueprint.Lib.N27_4
