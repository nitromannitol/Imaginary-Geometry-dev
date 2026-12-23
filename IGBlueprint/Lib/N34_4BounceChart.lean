import IGBlueprint.Lib.N34_4BounceLand

/-!
# Node 34.4: at a touching of the wall there is a chart on which the ray lands
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P5
open IGBlueprint.Lib.N28_2Fin (ratC)

theorem lands_exists {D Wc Γ E : Set ℂ} {j : ℝ → ℂ} {a c : Passage} {s₀ s₁ t₀ : ℚ} {t' τ q b : ℝ}
    (X : Touch D Wc Γ E j a c s₀ s₁ t₀ t' τ q b) :
    ∃ (i : ℚ × ℚ) (e : Side), ∃ N ∈ Kn, ∃ χ : ℂ → ℂ, ratC i ∈ D \ Wc ∧ ratC i ∈ E ∧
      Lands D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) τ) (ratC i) N e c.pos τ χ ∧
      BijOn χ H (cellOf D Wc (ratC i)) := by
  obtain ⟨i, e, N, hN, χ, hu, huE, hd, hbij, hbase, hcont, hin, hmaps, hflat,
    ⟨xr, ρ, hρ, hxc, hx0, hxray, hxj⟩, ⟨y, hyc, hy0, hy⟩, -⟩ := X.corner.chart
  exact ⟨i, e, N, hN, χ, hu, huE,
    lands_of_touch X (Kn_valid N hN) hd hbij hbase hcont hin hmaps hflat hρ hxc hx0 hxray hxj hyc hy0 hy, hbij⟩

end IGBlueprint.Lib.N34_4
