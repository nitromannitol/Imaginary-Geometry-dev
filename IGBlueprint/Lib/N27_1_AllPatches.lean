import IGBlueprint.Lib.N27_1_OnePatch
import IGBlueprint.Lib.N27_1_ShorePieces

/-! Node 27.1, piece 8.09: odd reflection for all rational shores at once. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2
namespace Items

section
variable {U V : Window} {k : ℝ} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    {τ t : PlaneRay → ℝ} {M M₁ : ExitPair U → Fld U}

theorem allPatches (h : CutMean k m J τ M) (q : ℚ)
    (h₁ : CutMean k m J (fun b => min (q:ℝ) (τ b)) M₁) :
    let t := fun b => min (q:ℝ) (τ b)
    ∀ᵐ x ∂J, ∀ c r : ℚ, 0 < r → r < 1 →
      roomShore U r (seenShore t c x) → PatchOdd τ t M M₁ c r x := by
  intro t
  rw [ae_all_iff]
  intro c
  rw [ae_all_iff]
  intro r
  by_cases hr : 0 < r
  swap
  · exact ae_of_all _ fun x h => absurd h hr
  by_cases hr' : r < 1
  swap
  · exact ae_of_all _ fun x _ h => absurd h hr'
  obtain ⟨E, hE, hcov, hb⟩ := shorePieces h₁ c r hr hr'
  have hn : ∀ᵐ x ∂J, ∀ n, x ∈ E n → PatchOdd τ t M M₁ c r x := by
    rw [ae_all_iff]
    intro n
    rcases eq_or_ne (J (E n)) 0 with h0 | h0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxE
      exact absurd hxE hx
    · exact onePatch h q h₁ c r (E n) (hE n).1 (pos_iff_ne_zero.2 h0) (hE n).2 (hb n)
  filter_upwards [hcov, hn] with x hx hn _ _ hroom
  obtain ⟨n, hxn⟩ := hx hroom
  exact hn n hxn

end

end Items
end IGBlueprint.Lib.N27_1.Q025
