import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2P2cLaunch

/-!
# Node 34.4, pieces for B3 at a wall: a chart passes from one sample to the other

`Lands` and `Ahead` see the wall only inside `D` and the two paths only near the times in question.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

theorem cellOf_congr {D W₁ W₂ : Set ℂ} {u : ℂ} (h : D \ W₁ = D \ W₂) : cellOf D W₁ u = cellOf D W₂ u := by
  unfold cellOf
  rw [h]

theorem flat_wall_congr {D W₁ W₂ : Set ℂ} {N : Nest} (hN : N.valid) {χ : ℂ → ℂ}
    (maps : MapsTo χ (closure (points N.outer.inside)) D) (wall : ∀ x ∈ N.outer.flat, χ x ∈ W₁)
    (h : D \ W₁ = D \ W₂) : ∀ x ∈ N.outer.flat, χ x ∈ W₂ := fun x hx => by
  have hD : χ x ∈ D := maps (IGBlueprint.Lib.N28_2P2.flat_mem_closure hN.2.2.1 hx)
  by_contra h2
  have : χ x ∈ D \ W₂ := ⟨hD, h2⟩
  rw [← h] at this
  exact this.2 (wall x hx)

/-- The chart with the arc ahead, read in the other sample. -/
theorem ahead_congr {D W₁ W₂ : Set ℂ} {u : ℂ} {N : Nest} (hN : N.valid) {e : Side} {p₁ p₂ q₁ q₂ : ℝ → ℂ}
    {τ₁ τ₂ σ₁ σ₂ : ℝ} {χ : ℂ → ℂ} (A : Ahead D W₁ u N e p₁ τ₁ χ q₁ σ₁) (h : D \ W₁ = D \ W₂) {φ ψ : ℝ → ℝ}
    (hφ : Tendsto φ (𝓝[<] τ₁) (𝓝[<] τ₂)) (hp : ∀ᶠ t in 𝓝[<] τ₁, p₂ (φ t) = p₁ t) {φ' : ℝ → ℝ}
    (hφ' : Tendsto φ' (𝓝[<] τ₂) (𝓝[<] τ₁)) (hp' : ∀ᶠ t in 𝓝[<] τ₂, p₁ (φ' t) = p₂ t)
    (hψ : Tendsto ψ (𝓝[>] σ₂) (𝓝[>] σ₁)) (hq : ∀ᶠ r in 𝓝[>] σ₂, q₁ (ψ r) = q₂ r) :
    Ahead D W₂ u N e p₂ τ₂ χ q₂ σ₂ where
  holo := A.holo
  bij := cellOf_congr h ▸ A.bij
  base := A.base
  cont := A.cont
  inj := A.inj
  maps := A.maps
  wall := flat_wall_congr hN A.maps A.wall h
  back := by
    obtain ⟨x, hx, hxe⟩ := A.back
    refine ⟨fun t => x (φ' t), hx.comp hφ', ?_⟩
    filter_upwards [hφ'.eventually hxe, hp'] with t h1 h2
    exact ⟨h1.1, h1.2.trans h2⟩
  ahead := by
    obtain ⟨x, hx, hxe⟩ := A.ahead
    refine ⟨fun r => x (ψ r), hx.comp hψ, ?_⟩
    filter_upwards [hψ.eventually hxe, hq] with r h1 h2
    exact ⟨h1.1, h1.2.trans h2⟩

/-- The chart at a landing, read in the other sample: the two paths are the same germ at the contact. -/
theorem lands_congr {D W₁ W₂ : Set ℂ} {u : ℂ} {N : Nest} (hN : N.valid) {e : Side} {p₁ p₂ : ℝ → ℂ}
    {τ₁ τ₂ : ℝ} {χ : ℂ → ℂ} (A : Lands D W₁ u N e p₁ τ₁ χ) (h : D \ W₁ = D \ W₂) {φ φ' : ℝ → ℝ}
    (hφl : Tendsto φ (𝓝[<] τ₁) (𝓝[<] τ₂)) (hφr : Tendsto φ (𝓝[>] τ₁) (𝓝[>] τ₂))
    (hφl' : Tendsto φ' (𝓝[<] τ₂) (𝓝[<] τ₁)) (hφr' : Tendsto φ' (𝓝[>] τ₂) (𝓝[>] τ₁))
    (hp : ∀ᶠ t in 𝓝 τ₁, p₂ (φ t) = p₁ t) (hp' : ∀ᶠ t in 𝓝 τ₂, p₁ (φ' t) = p₂ t) :
    Lands D W₂ u N e p₂ τ₂ χ where
  holo := A.holo
  bij := cellOf_congr h ▸ A.bij
  base := A.base
  cont := A.cont
  inj := A.inj
  maps := A.maps
  wall := flat_wall_congr hN A.maps A.wall h
  back := by
    obtain ⟨x, hx, hxe⟩ := A.back
    refine ⟨fun t => x (φ' t), hx.comp hφl', ?_⟩
    filter_upwards [hφl'.eventually hxe, nhdsWithin_le_nhds hp'] with t h1 h2
    exact ⟨h1.1, h1.2.trans h2⟩
  fwd := by
    obtain ⟨y, hy, hye⟩ := A.fwd
    refine ⟨fun t => y (φ' t), hy.comp hφr', ?_⟩
    filter_upwards [hφr'.eventually hye, nhdsWithin_le_nhds hp'] with t h1 h2
    exact ⟨h1.1, h1.2.trans h2⟩
  enters := by
    have h1 : ∃ᶠ t in 𝓝[>] τ₁, p₂ (φ t) ∈ cellOf D W₁ u := by
      refine (A.enters.and_eventually (nhdsWithin_le_nhds hp)).mono fun t ht => ?_
      rw [ht.2]
      exact ht.1
    have h2 := hφr.frequently (p := fun t => p₂ t ∈ cellOf D W₁ u) h1
    exact cellOf_congr h ▸ h2

end IGBlueprint.Lib.N34_4
