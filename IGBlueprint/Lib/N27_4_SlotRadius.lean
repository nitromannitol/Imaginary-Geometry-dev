import IGBlueprint.Lib.N27_4_GateMatch
import IGBlueprint.Lib.N27_4_GateProfile
import IGBlueprint.Lib.N27_4_ThinWall

/-! One radius on which a slot launch is thin and matches the opening (Node 27.4, card 194). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_radius {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s)
    {g : GatePair} {k x θ r : ℝ} (hk : 0 < k) (hg : g.steps.valid)
    (hw : g.freeAt k x θ) (hr : 0 < r) {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hl : Lift H f α)
    (hb : SlotBoundary a s x f α) :
    let X := bareCut a s f α x
    ∃ ε > 0, ∀ δ ∈ Ioo 0 ε, WallTest δ (cutTransition a s f x) ∧
      ∀ N : Nest, N.valid → N.outer.flat ⊆ Ioo (-δ) δ →
        ThinLaunch N r X ∧ (N4_6.idLaunch (g.steps.word k x θ)).matchesOn N k X := by
  intro X
  obtain ⟨b, hb0, hpw, -⟩ := gate_profile hk hg hw (d := -θ * chi k) rfl
  obtain ⟨hf, hlim, D, hD, τ, he, ht, -, hang⟩ := hb
  have he' : ∀ z ∈ H, cutTransition a s f x z = τ (z + (x : ℂ)) := by
    intro z hz
    have hz' : z + (x : ℂ) ∈ H := by
      change 0 < (z + (x : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hz
    exact (he hz').symm
  obtain ⟨η, hη, hηD, hthin⟩ := thin_wall ha hs hr hD hd hi hl hf hlim ht he' hang
  refine ⟨min b η, lt_min hb0 hη, fun δ hδ => ?_⟩
  have h1 : δ < b := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have h2 : δ < η := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  refine ⟨wallTest_of_transition hδ.1 (h2.trans hηD) ht he', fun N hN hn => ?_⟩
  have hX : ThinLaunch N r X := hthin N hN (hn.trans (Ioo_subset_Ioo (by linarith) h2.le))
  exact ⟨hX, gate_match hN hpw (hn.trans (Ioo_subset_Ioo (by linarith) h1.le)) hX⟩

end IGBlueprint.Lib.N27_4
