import IGBlueprint.Lib.N27_1Pieces2
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1
namespace Items

variable {k s : ℝ} {b : PlaneRay} {f : ℂ → ℂ} {a : ℂ → ℝ}

/-- IG 27.1 piece 2.05: the disk data of a launch. -/
theorem launchDiskData (hd : LaunchData b s k f a) :
    ∃ g δ θ, DiskData b s f a g δ θ := by
  obtain ⟨-, -, -, o, r₁, g, Gd, R, δ, θ, ha, -, -, -, -, hR, hgd, hgi, hgm, -, hGd, hGeq, -,
    hG0, hfg, -, -, hδ, hδa, hθ, hδ0, hθ0, haa, hgj, hl⟩ := hd
  have haw : o.a.w = -b.U s := by
    rw [ha]
    rfl
  rw [haw] at hG0 hδ0 hθ0
  exact ⟨g, δ, θ, hgd, hgi, hgm, hgj, fun z hz => hfg z (Or.inl hz), hδ, hδa, hθ, hδ0, hθ0, haa,
    R, Gd, hR, hGd, hGeq, hG0, hl⟩

end Items
end IGBlueprint.Lib.N27_1.Q025
