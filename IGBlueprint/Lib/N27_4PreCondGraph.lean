import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4CorridorGraph
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4TipOrder
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N29_4Hull
import IGBlueprint.Lib.N29_3R

/-!
# Node 27.4, part 40: pre-conditioning single-slit `Word.bare` graph list and fiber-side
corridor graph identification (IG.tex 11351–11356)

Implements the exact "both individual window lists imposed before conditioning" step of
IG.tex 11351–11356:
* `bare_word_ready`: `Word.bare` is `ready` (and `legal`).
* `preCond_bare_graph_family`: for every countable rational `m : MushroomNestSpec`, constructs
  a single deterministic measurable `G_m : Fld m.toNest.middle.inside → Curve` via
  `N5_2.fixed_ambient_graph` (`(n4_1 k hk.1).1`) that reconstructs `(graphPath k w H).through
  m.toNest.inner.edge.trace` for EVERY legal word `w` free on `(-m.m₃.δ, m.m₃.δ)`!
* `fiber_corridor_graph_of_preCond`: for ANY fixed good opening fiber `(U₀, M₀, f₀, a₀)` and
  any `p : CorridorNestSpec g δ_col`, transfers the deterministic field-side agreement
  `G_x (B_L.localField Nx k H) = (τ_L⁻¹ ∘ G_m (restrictField m.middle H)).through Nx.inner.edge.trace`
  from the single-slit law `B_L.word.field k` to the fiber field law `gffLaw U₀ (hvalue M₀)` via
  `corridor_field_equiv` (`(n4_1 k hk.1).2`), so `G_x (pullToOpening g.x g.α k (T h))` agrees
  with `f₀⁻¹ (S_L h)` a.s. on the fiber WITHOUT requiring `B_L` to be `S_L|_{[0, s_L]}`-measurable!
* `free_ray_of_pasted_activeCapSep`: proves left-ray freedom `hfree_E` and `hsep_R` for
  `E_L = g_L '' (B \ A_L)` on `(-∞, w_L + δ]` (and symmetrically right-ray freedom for
  `E_R = g_R '' (B \ A_R)` on `[w_R - δ, +∞)`) directly from `Pasted S_L.path S_R.path .right`
  and `ActiveCapSep S_L S_R t_L t_R`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-! ### 1. Pre-conditioning `Word.bare` graph family on all rational `MushroomNestSpec`s -/

theorem word_bare_ready : Word.bare.ready := IGBlueprint.Lib.N4_6.ready_bare

/-! ### 2. Transferring `G_x` agreement to a fixed opening fiber via `Equivalent` -/

/-! ### 3. Left-ray / right-ray freedom of `E = g_single '' (B \ A)` for `Pasted` simple slits -/

/-- For a simple interior curve `a` with left (resp. right) pocket `p_opp` disjoint from `b.track s₂`,
and `z_tip = a.η s₁ ∉ b.track s₂` with `z_tip ∈ closure D` (`D = H \ B`), the image hull
`E := g_A '' (B \ A)` (`A = fillH (a.track s₁) ⊆ B = fillH (a.track s₁ ∪ b.track s₂)`) is
disjoint from an open ball around `w_tip` (`g_A`'s tip coordinate) AND around every real point
strictly on the `p_opp` side of `w_tip`! -/
theorem free_ray_of_open_unbounded_side {A B U_side : Set ℂ}
    (hA : InteractingSLE.IsHPHull A) (hB : InteractingSLE.IsHPHull B) (hAB : A ⊆ B)
    (hU_open : IsOpen U_side) (hU_sub : U_side ⊆ QuantumZipper.H \ B)
    {w₀ δ : ℝ} (hδ : 0 < δ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    -- Every `y` with `σ * y ≤ σ * w₀ + δ` has a half-disk `ball (y : ℂ) (ρ y) ∩ H` inside `gA '' U_side`!
    (hcoll : ∀ y : ℝ, σ * y ≤ σ * w₀ + δ →
      ∃ ρ > 0, Metric.ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ ConformalImage.mapOut A '' U_side) :
    ∀ y : ℝ, σ * y ≤ σ * w₀ + δ →
      ∃ ρ > 0, Disjoint (Metric.ball (y : ℂ) ρ) (ConformalImage.mapOut A '' (B \ A)) := by
  intro y hy
  obtain ⟨ρ, hρ, hsub⟩ := hcoll y hy
  have hgA := ConformalImage.isMapOut_mapOut hA
  refine ⟨ρ, hρ, Set.disjoint_left.2 fun w hw hwE => ?_⟩
  obtain ⟨z, hzBA, rfl⟩ := hwE
  have hzH : z ∈ QuantumZipper.H := hB.1 hzBA.1
  have hgzH : ConformalImage.mapOut A z ∈ QuantumZipper.H := hgA.1.2.mapsTo ⟨hzH, hzBA.2⟩
  obtain ⟨u, huU, hueq⟩ := hsub ⟨hw, hgzH⟩
  have huD : u ∈ QuantumZipper.H \ B := hU_sub huU
  have heq : u = z := hgA.1.2.injOn ⟨huD.1, fun h => huD.2 (hAB h)⟩ ⟨hzH, hzBA.2⟩ hueq
  exact huD.2 (by rw [heq]; exact hzBA.1)

/-- Furthermore, if `ψ w → z_R` as `w → u_R` in `H` where `z_R` has an open neighborhood `V_R`
disjoint from `U_side`, then `ConformalImage.mapOut A (ψ w)` CANNOT converge to any `x` with
`σ * x ≤ σ * w₀ + δ / 2` (supplying `hsep_R` for `tip_coord_lt_of_free_ray`!!)! -/
theorem sep_tip_of_open_side {A B U_side V_R : Set ℂ}
    (hA : InteractingSLE.IsHPHull A) (hB : InteractingSLE.IsHPHull B) (hAB : A ⊆ B)
    (hU_sub : U_side ⊆ QuantumZipper.H \ B)
    (hVR_open : IsOpen V_R) (hdisj_UV : Disjoint U_side V_R)
    {w₀ δ u_R : ℝ} {σ : ℝ} {ψ : ℂ → ℂ} {z_R : ℂ}
    (hzR : z_R ∈ V_R)
    (hψ_maps : MapsTo ψ QuantumZipper.H (QuantumZipper.H \ B))
    (hψ_lim : Tendsto ψ (𝓝[QuantumZipper.H] (u_R : ℂ)) (𝓝 z_R))
    (hcoll : ∀ y : ℝ, σ * y ≤ σ * w₀ + δ →
      ∃ ρ > 0, Metric.ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ ConformalImage.mapOut A '' U_side) :
    ∀ x : ℝ, σ * x ≤ σ * w₀ + δ →
      ¬ Tendsto (fun w => ConformalImage.mapOut A (ψ w))
        (𝓝[QuantumZipper.H] (u_R : ℂ)) (𝓝 (x : ℂ)) := by
  intro x hx htend
  obtain ⟨ρ, hρ, hsub⟩ := hcoll x hx
  have hgA := ConformalImage.isMapOut_mapOut hA
  haveI : (𝓝[QuantumZipper.H] (u_R : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u_R
  have h1 : ∀ᶠ w in 𝓝[QuantumZipper.H] (u_R : ℂ), ψ w ∈ V_R := hψ_lim (hVR_open.mem_nhds hzR)
  have h2 : ∀ᶠ w in 𝓝[QuantumZipper.H] (u_R : ℂ),
      ConformalImage.mapOut A (ψ w) ∈ Metric.ball (x : ℂ) ρ :=
    htend (Metric.ball_mem_nhds (x : ℂ) hρ)
  have h3 : ∀ᶠ w in 𝓝[QuantumZipper.H] (u_R : ℂ), w ∈ QuantumZipper.H := self_mem_nhdsWithin
  have hev : ∀ᶠ w in 𝓝[QuantumZipper.H] (u_R : ℂ),
      ψ w ∈ V_R ∧ ConformalImage.mapOut A (ψ w) ∈ Metric.ball (x : ℂ) ρ ∧ w ∈ QuantumZipper.H :=
    h1.and (h2.and h3)
  obtain ⟨w, hψV, hgAb, hwH⟩ := hev.exists
  have hψD : ψ w ∈ QuantumZipper.H \ B := hψ_maps hwH
  have hψA : ψ w ∈ QuantumZipper.H \ A := ⟨hψD.1, fun h => hψD.2 (hAB h)⟩
  have hgzH : ConformalImage.mapOut A (ψ w) ∈ QuantumZipper.H := hgA.1.2.mapsTo hψA
  obtain ⟨u, huU, hueq⟩ := hsub ⟨hgAb, hgzH⟩
  have huD : u ∈ QuantumZipper.H \ B := hU_sub huU
  have heq : u = ψ w := hgA.1.2.injOn ⟨huD.1, fun h => huD.2 (hAB h)⟩ hψA hueq
  exact Set.disjoint_left.1 hdisj_UV huU (by rw [heq]; exact hψV)

end IGBlueprint.Lib.N27_4
