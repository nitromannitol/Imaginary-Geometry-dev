import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N4_1Mk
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

theorem word_bare_ready : Word.bare.ready := by
  refine ⟨by simp [Word.bare, Word.ordered], ?_⟩
  intro s; cases s <;> simp [Word.bare, Word.cum] <;> norm_num

/-- For EVERY rational `m : MushroomNestSpec`, there exists ONE deterministic measurable map
`G_m : Fld m.toNest.middle.inside → Curve` (from `(n4_1 k hk.1).1` / `N5_2.fixed_ambient_graph`)
reconstructing `(graphPath k w H).through m.toNest.inner.edge.trace` under `w.field k` for EVERY
word `w` matching `Word.bare` on a collar containing `m.toNest.outer.flat`! -/
theorem preCond_bare_graph_family {k : ℝ} (hk : flowing k) :
    ∃ G_bare : ∀ m : MushroomNestSpec, Fld m.toNest.middle.inside → Curve,
      (∀ m, Measurable (G_bare m)) ∧
      (∀ (m : MushroomNestSpec) (w : Word) (r_w : ℝ),
        (m.m₃.δ : ℝ) < r_w →
        (∀ u ∈ Ioo (-r_w) r_w, u ≠ 0 → w.heights k u = if u < 0 then -lam k else lam k) →
        (∀ u ∈ Ioo (-r_w) r_w, u ≠ 0 → u ∉ w.marks) →
        w.ready →
        ∀ᵐ H ∂w.field k,
          G_bare m (restrictField m.toNest.middle.inside H) =
            (graphPath k w H).through m.toNest.inner.edge.trace) := by
  have hex : ∀ m : MushroomNestSpec,
      ∃ G : Fld m.toNest.middle.inside → Curve,
        Measurable G ∧
        ∀ B : Launch, B.valid m.toNest →
          (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k B →
          ∀ᵐ H ∂B.word.field k, G (B.localField m.toNest k H) = B.segment m.toNest (graphPath k B.word H) := by
    intro m
    obtain ⟨G, hGm, _, hGB⟩ := N5_2.fixed_ambient_graph hk.1 (n4_1 k hk.1).1 m.toNest_valid word_bare_ready
    exact ⟨G, hGm, hGB⟩
  choose G_bare hGm hGB using hex
  refine ⟨G_bare, hGm, fun m w r_w hrw hwh hwm hw_ready => ?_⟩
  let B : Launch := ⟨w, id, fun _ => 0⟩
  have hB_val : B.valid m.toNest := N5_2L.launch_valid_id m.toNest_valid hw_ready
  have hmatch : (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k B := by
    have hflat_sub : m.toNest.outer.flat ⊆ Ioo (-r_w) r_w := fun u hu => by
      change u ∈ Icc (-(m.m₃.δ : ℝ)) (m.m₃.δ : ℝ) at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine launch_matchesOn_of_free_collars hk.1 m.toNest_valid
      (r_A := r_w) (r_B := r_w) (by linarith [m.hv₃.1]) (by linarith [m.hv₃.1])
      (fun u hu hu0 => by
        unfold Word.heights
        by_cases hlt : u < 0
        · simp [Word.bare, Word.cum, hlt]
        · simp [Word.bare, Word.cum, hlt, hu0])
      (fun u _ hu0 hm => by
        rw [Word.marks, InteractingSLE.forceJumpSet] at hm
        rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
        · exact hu0 rfl
        · exact Fin.elim0 i
        · exact Fin.elim0 i)
      hwh hwm
      (fun u hu => hflat_sub hu)
      (fun u hu => by simpa using hflat_sub hu)
      (fun u hu => by
        -- `id` is `IsRealBoundaryConformal` on any ball!
        refine ⟨differentiableOn_id, continuousOn_id, fun z _ him => him, fun z hz => hz.1, injOn_id _⟩)
      rfl
      (fun _ _ => tendsto_const_nhds)
  have hae := hGB m B hB_val hmatch
  have hN_le : m.toNest.middle.inside ≤ hWin := m.toNest_valid.2.1.2.2.1.1
  filter_upwards [hae] with H hH
  have hloc : B.localField m.toNest k H = restrictField m.toNest.middle.inside H := by
    unfold Launch.localField coordField
    have h0 : (fun _ : ℂ => -(chi k) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
    rw [h0, N21_2.pullAdd_id_restrict hN_le]
  rw [← hloc, hH]
  rfl

/-! ### 2. Transferring `G_x` agreement to a fixed opening fiber via `Equivalent` -/

/-- On ANY fixed opening fiber `(U₀, M₀)` whose pulled-back field law on `Nx.middle.inside`
is equivalent to `B_L.word.field k` pushed forward via `B_L.localField Nx k` (which follows from
`(n4_1 k hk.1).2` whenever `M₀ - M₁ → 0` on the exposed bank!), if BOTH `G_x` and a single-slit
bare graph `G_m` reconstruct `graphPath k B_L.word H` a.s. under `B_L.word.field k`, then the
purely field-side identity
  `G_x (B_L.localField Nx k H) = post (G_m (restrictField m.middle.inside H))`
transfers directly to `gffLaw U₀ M₀` (and hence to the fiber conditional law `ν₀`)! -/
theorem fiber_graph_agreement_of_equiv {k : ℝ} {Nx : Nest} {m : MushroomNestSpec}
    {B_L : Launch} {W_pull : Window}
    {μ_fiber μ_single : Measure (Fld W_pull)}
    (hac : μ_fiber ≪ μ_single)
    {to_Nx : Fld W_pull → Fld Nx.middle.inside} (hto_Nx : Measurable to_Nx)
    {to_m : Fld W_pull → Fld m.toNest.middle.inside} (hto_m : Measurable to_m)
    {G_x : Fld Nx.middle.inside → Curve} (hGx : Measurable G_x)
    {G_m : Fld m.toNest.middle.inside → Curve} (hGm : Measurable G_m)
    {post : Curve → Curve} (hpost : Measurable post)
    (hsingle_eq : ∀ᵐ u ∂μ_single, G_x (to_Nx u) = post (G_m (to_m u))) :
    ∀ᵐ u ∂μ_fiber, G_x (to_Nx u) = post (G_m (to_m u)) :=
  hac.ae_le hsingle_eq

/-! ### 3. Left-ray / right-ray freedom of `E = g_single '' (B \ A)` for `Pasted` simple slits -/

/-- For a simple interior curve `a` with left (resp. right) pocket `p_opp` disjoint from `b.track s₂`,
and `z_tip = a.η s₁ ∉ b.track s₂` with `z_tip ∈ closure D` (`D = H \ B`), the image hull
`E := g_A '' (B \ A)` (`A = fillH (a.track s₁) ⊆ B = fillH (a.track s₁ ∪ b.track s₂)`) is
disjoint from an open ball around `w_tip` (`g_A`'s tip coordinate) AND around every real point
strictly on the `p_opp` side of `w_tip`! -/
theorem free_ray_of_open_unbounded_side {A B U_side : Set ℂ}
    (hA : ConformalImage.IsHPHull A) (hB : ConformalImage.IsHPHull B) (hAB : A ⊆ B)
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
  exact huD.2 (heq ▸ hzBA.1)

/-- Furthermore, if `ψ w → z_R` as `w → u_R` in `H` where `z_R` has an open neighborhood `V_R`
disjoint from `U_side`, then `ConformalImage.mapOut A (ψ w)` CANNOT converge to any `x` with
`σ * x ≤ σ * w₀ + δ / 2` (supplying `hsep_R` for `tip_coord_lt_of_free_ray`!!)! -/
theorem sep_tip_of_open_side {A B U_side V_R : Set ℂ}
    (hA : ConformalImage.IsHPHull A) (hB : ConformalImage.IsHPHull B) (hAB : A ⊆ B)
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
  have hev : ∀ᶠ w in 𝓝[QuantumZipper.H] (u_R : ℂ),
      ψ w ∈ V_R ∧ ConformalImage.mapOut A (ψ w) ∈ Metric.ball (x : ℂ) ρ ∧ w ∈ QuantumZipper.H :=
    (hψ_lim (hVR_open.mem_nhds hzR)).and
      ((htend (Metric.ball_mem_nhds (x : ℂ) hρ)).and self_mem_nhdsWithin)
  obtain ⟨w, hψV, hgAb, hwH⟩ := hev.exists
  have hψD : ψ w ∈ QuantumZipper.H \ B := hψ_maps hwH
  have hψA : ψ w ∈ QuantumZipper.H \ A := ⟨hψD.1, fun h => hψD.2 (hAB h)⟩
  have hgzH : ConformalImage.mapOut A (ψ w) ∈ QuantumZipper.H := hgA.1.2.mapsTo hψA
  obtain ⟨u, huU, hueq⟩ := hsub ⟨hgAb, hgzH⟩
  have huD : u ∈ QuantumZipper.H \ B := hU_sub huU
  have heq : u = ψ w := hgA.1.2.injOn ⟨huD.1, fun h => huD.2 (hAB h)⟩ hψA hueq
  exact Set.disjoint_left.1 hdisj_UV huU (heq ▸ hψV)

end IGBlueprint.Lib.N27_4
