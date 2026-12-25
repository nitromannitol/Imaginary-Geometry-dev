import IGBlueprint.Lib.RingStrandsDef

/-!
# The pieces are enough for the bound on the crossings of a ring

The finite nets and the rule "a common directed arc gives a common tail" are taken from the proof of 31.1 and 28.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N28_2Fin (Co Fol)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The lines of the plane field have all properties of `Lines`, for a countable set of seeds. -/
theorem ae_lines (h1 : LocalJoin) (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) {S : Set ℂ}
    (hS : S.Countable) : ∀ᵐ g ∂plaw (sd k), Lines (fun w => ln F θ w g) S := by
  have hG := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
  have a1 : ∀ᵐ g ∂plaw (sd k), HubAt fun w => ln F θ w g :=
    hubOfCore (coreEst_of IGBlueprint.n27_5 IGBlueprint.n28_2 liftLaw windowTrials) joinedLaw hk hF θ
  have a2 : ∀ᵐ g ∂plaw (sd k), ∀ q ∈ S, Ridge (ln F θ q g) q :=
    (ae_ball_iff hS).2 fun q _ => (ae_ray hk hF θ q).mono fun _ hg => hg.ridge q
  have a3 : ∀ᵐ g ∂plaw (sd k), ∀ q ∈ S, ∀ p ∈ S, ∀ s t, ln F θ q g s = ln F θ p g t →
      CR (ln F θ q g) (ln F θ p g) s t :=
    (ae_ball_iff hS).2 fun q _ => (ae_ball_iff hS).2 fun p _ =>
      (ae_contact IGBlueprint.n27_5 IGBlueprint.n28_2 hk hG hF θ q p).mono fun _ hg s t hst => (hg s t hst).1
  have a4 : ∀ᵐ g ∂plaw (sd k), ∀ q ∈ S, LocAt (fun w => ln F θ w g) q :=
    (ae_ball_iff hS).2 fun q _ => h1 hk hF θ q
  filter_upwards [ae_tame hk hF θ, a1, a2, a3, a4] with g b0 b1 b2 b3 b4
  exact ⟨b0, b1, b2, fun q hq p hp s t hst => mat_of_rule (b2 q hq) (b2 p hp) (b3 q hq p hp) hst, b4⟩

/-- **The root.** -/
theorem crossRing_of (h1 : LocalJoin) (h2 : DiscTransfer) (h3 : HelperFollows) (h4 : HelperFollows → CrossLe) :
    CrossRing := by
  intro Ω _ k θ P b z h γ hs hz
  have hk : flowing k := hs.1
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hd : ∀ᵐ x ∂P, ∀ a : ℚ × ℚ × ℚ, GoodDisc b.U ((a.1 : ℂ) + (a.2.1 : ℂ) * Complex.I) (a.2.2 : ℝ) →
      DiscOK z (fun i => Ray.atPoint b.U (z i) (γ x i)) ((a.1 : ℂ) + (a.2.1 : ℂ) * Complex.I) (a.2.2 : ℝ) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases ha : GoodDisc b.U ((a.1 : ℂ) + (a.2.1 : ℂ) * Complex.I) (a.2.2 : ℝ)
    · filter_upwards [h2 hk hG hF P b θ z h γ hs _ _ ha.2.2.1 ha.2.2.2 _
        (ae_lines h1 hk hF θ (countable_range z))] with x ⟨g, hg, hx⟩ _
      exact ⟨_, hg, fun i hi => (hx i hi).1⟩
    · exact ae_of_all _ fun _ h => absurd h ha
  filter_upwards [hd] with x hx c r₁ r₂ h0 hr hc
  refine h4 h3 b.U z _ (fun o s hos => ?_) hz c r₁ r₂ h0 hr hc
  obtain ⟨⟨u, v, rfl⟩, ⟨q, rfl⟩, -⟩ := id hos
  exact hx (u, v, q) hos

end IGBlueprint.Lib.RingStrands
