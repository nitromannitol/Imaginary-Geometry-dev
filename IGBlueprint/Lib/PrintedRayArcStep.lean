import IGBlueprint.Lib.PrintedRayArcConstant

/-!
# The boundary value of the line minus the ray of a simple stretch, at a fresh tip arc

`SameRayConicStmt` says that the conic and the ordinary mean of one ray differ near a fresh tip arc by the two singular
terms. With `ray_arc_integer` it gives one multiple of the period for the conic line minus the ordinary ray `E`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-- The conic and the ordinary mean of one ray near a fresh tip arc. -/
def SameRayConicStmt : Prop :=
  ∀ (k α β : ℝ), 0 < k → ∀ (arc : ℝ → ℂ) (x : ℂ) (ρ : ℝ), 0 < ρ →
    ∀ (e : PlaneRay) (T : ℝ) (q : ℂ), ArcRay e T q arc x ρ →
    ∀ (u t₀ : ℝ), u < t₀ → t₀ < T → InjOn e.η (Icc u T) → Disjoint (e.η '' Ioc u T) (e.trace u) →
    (∀ t ≤ T, e.η t ≠ 0) → ContinuousOn e.tipLog (Iic T) → e.η t₀ + q = x →
    ∀ θ : ℂ → ℝ, ContinuousOn θ (ball x ρ) → (∀ z ∈ ball x ρ, ArgOf (θ z) (z - q)) →
    θ x = (e.tipLog t₀).im →
    ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ arc '' Icc 0 1 ∩ ball x δ,
      Tendsto (fun z => e.mean (Seed.flow k α β) T (z - q) - e.mean (Seed.flow k 0 0) T (z - q)
          - α * θ z - β * Real.log ‖z - q‖)
        (𝓝[ball x δ \ arc '' Icc 0 1] y) (𝓝 0)

/-- **One integer for the conic line and the ordinary ray of a simple stretch.** -/
theorem ray_arc_step (hN : RaySidesNamedStmt) (hC : SameRayConicStmt) {k α β : ℝ} (hk : 0 < k)
    {e E : PlaneRay} {T' s r Tm : ℝ} (hg : e.geometricTo Tm) (hp : e.canonicalTo Tm) (hrT : r ≤ Tm)
    (hE : E.canonicalTo T')
    (hsr : s < r) (hinj : InjOn e.η (Icc s r)) (hne : ∀ t ≤ r, e.η t ≠ 0)
    (hpre : E.prefixTo T' = N28_2Fin.arc (fun m => e.η m + -(e.η s)) s r) :
    ∃ n : ℤ, ∀ u t₀ t₁ : ℝ, s < u → u < t₀ → t₀ < t₁ → t₁ < r → InjOn e.η (Icc u t₁) →
      Disjoint (e.η '' Ioc u t₁) (e.trace u) →
      ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ θ : ℂ → ℝ, ContinuousOn θ (ball (e.η t₀) ρ) →
        (∀ z ∈ ball (e.η t₀) ρ, ArgOf (θ z) z) → θ (e.η t₀) = (e.tipLog t₀).im →
        ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ freshArc e 0 u t₁ '' Icc 0 1 ∩ ball (e.η t₀) δ,
          Tendsto (fun z => e.mean (Seed.flow k α β) t₁ z - E.mean (Seed.flow k 0 0) T' (z - e.η s)
              - α * θ z - β * Real.log ‖z‖)
            (𝓝[ball (e.η t₀) δ \ freshArc e 0 u t₁ '' Icc 0 1] y) (𝓝 (n * period k)) := by
  obtain ⟨n, hn⟩ := ray_arc_integer hN hk hg hp hrT hE hsr hinj hne hpre
  refine ⟨n, fun u t₀ t₁ hsu hut htt htr hi hfr => ?_⟩
  obtain ⟨ρ₁, hρ₁, h1⟩ := hn u t₀ t₁ hsu hut htt htr hi hfr
  obtain ⟨-, -, -, -, ρ₂, hρ₂, h2⟩ := fresh_arcRay hg hut htt (htr.le.trans hrT)
    (canonicalTo_to hp (htr.le.trans hrT)) hi hfr 0
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ θ hθ hθa hθx => ?_⟩
  obtain ⟨δ₁, hδ₁, l1⟩ := h1 ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩
  obtain ⟨-, -, hR⟩ := h2 ρ ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩
  rw [add_zero] at hR
  have hne1 : ∀ t ≤ t₁, e.η t ≠ 0 := fun t ht => hne t (ht.trans htr.le)
  obtain ⟨δ₂, hδ₂, l2⟩ := hC k α β hk (freshArc e 0 u t₁) (e.η t₀) ρ hρ.1 e t₁ 0 hR u t₀ hut htt hi hfr
    hne1 (tipLog_continuousOn_Iic (IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg (htr.le.trans hrT)) hne1) (add_zero _) θ hθ
    (fun z hz => by rw [sub_zero]; exact hθa z hz) hθx
  refine ⟨min δ₁ δ₂, ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans hδ₁.2⟩, fun y hy => ?_⟩
  have m1 : ball (e.η t₀) (min δ₁ δ₂) ⊆ ball (e.η t₀) δ₁ := ball_subset_ball (min_le_left _ _)
  have m2 : ball (e.η t₀) (min δ₁ δ₂) ⊆ ball (e.η t₀) δ₂ := ball_subset_ball (min_le_right _ _)
  have a := (l1 y ⟨hy.1, m1 hy.2⟩).mono_left (nhdsWithin_mono y (sdiff_subset_sdiff_left m1))
  have b := (l2 y ⟨hy.1, m2 hy.2⟩).mono_left (nhdsWithin_mono y (sdiff_subset_sdiff_left m2))
  have c := b.add a
  rw [zero_add] at c
  refine c.congr fun z => ?_
  simp only [sub_zero]
  ring

end IGBlueprint.PrintedP5
