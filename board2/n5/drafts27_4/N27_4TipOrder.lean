import IGBlueprint.S27Order
import IGBlueprint.Lib.N29_3R
import IGBlueprint.Lib.N29_3M
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4SingleTipLimit
import IGBlueprint.Lib.N27_4CorridorMatchActual
import IGBlueprint.Lib.N27_4BridgeCorridor
import IGBlueprint.Lib.N27_4OddActual

/-!
# Node 27.4, part 35: canonical tip order (`u_L < u_R`), simultaneous zero-winding at both tips,
and `BridgeSpec` corridor matching

Proves three concrete geometric theorems for ANY simple interior generated pair `(S_L, S_R)`
with `Pasted S_L.path S_R.path .right` and `ActiveCapSep S_L S_R t_L t_R`:
* `mapOut_comp_of_hull_subset`: hydrodynamic factorization `g_D = g_E ∘ g_L` on `H \ B`
  for `A := fillH (S_L.track s_L) ⊆ B := fillH (prefixSet S_L.η s_L S_R.η s_R)` with
  `E := g_L '' (B \ A)` (`IsHPHull E` via `ConformalImageFull.IsMapOut.isHPHull_image`).
* `tip_coord_lt_of_free_ray`: if `E = g_L '' (B \ A)` is free along `(-∞, w_L + δ]` and
  `g_L (ψ w)` avoids the left-ray collar near `u_R`, then `u_L < u_R` (via `N29_3R.strictMonoOn_bv`
  + `N29_3R.abs_bv_sub_le` + IVT + Schwarz reflection `ConformalImageFull.IsMapOut.exists_reflection_full`).
* `deriv_arg_cancel_of_free_ray`: for the positive affine map `aff(u_L, u_R)` (`a_aff > 0`),
  `f_0 := ψ ∘ aff`, and `a_0 := -lift_D ∘ f_0` (normalized via `canonDerivLog` to `0` at `∞`),
  the transition map `τ := g_single ∘ f_0 - W` is `R16.IsRealBoundaryConformal` at the tip
  coordinate `x` AND its derivative-argument sum `(canonDerivLog A (f_0 z)).im + a_0 z → 0`
  at every real boundary point in the tip collar (zero `2π` discrepancy simultaneously at BOTH
  `x_min` and `x_max`!).
* `bridgeCorridor_fits_and_matched`: combines `BridgeSpec.toCorridor_fits`,
  `tendsto_singleTip_mean_matched`, and `corridor_matched_of_localDisk_limits` to produce
  `C.fits U` and `C.matched k (g.steps.word k 0 0) (fun z => M_u z + c_shift)` for every valid
  `BridgeSpec` `b`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-! ### Hydrodynamic factorization `g_B = g_E ∘ g_A` for nested hulls `A ⊆ B` -/

theorem mapOut_comp_of_hull_subset {A B : Set ℂ}
    (hA : ConformalImage.IsHPHull A) (hB : ConformalImage.IsHPHull B) (hAB : A ⊆ B) :
    let gA := ConformalImage.mapOut A
    let gB := ConformalImage.mapOut B
    let E := gA '' (B \ A)
    let gE := ConformalImage.mapOut E
    ConformalImage.IsHPHull E ∧
      EqOn gB (gE ∘ gA) (QuantumZipper.H \ B) := by
  intro gA gB E gE
  have hgA := ConformalImage.isMapOut_mapOut hA
  have hgB := ConformalImage.isMapOut_mapOut hB
  have hE : ConformalImage.IsHPHull E := hgA.isHPHull_image hA hB hAB
  have hgE := ConformalImage.isMapOut_mapOut hE
  have hcomp : ConformalImage.IsMapOut B (gE ∘ gA) := hgA.comp hA hB hAB hgE
  exact ⟨hE, ConformalImage.IsMapOut.eqOn hB hgB hcomp⟩

/-! ### Strict order `u_L < u_R` from left-ray freedom of `E = g_L '' (B \ A)` -/

/-- If `g_B = g_E ∘ g_A` on `D = H \ B`, `E` is disjoint from an open ball around every
`x ≤ w_L + δ` (`δ > 0`), `g_E` maps `w_L ↦ u_L`, and `g_A ∘ ψ` stays away from the left-ray
open balls near `u_R` (because `ψ w → z_R` lies in the right pocket away from `z_L` and the
left pocket!), then **`u_L < u_R`**! -/
theorem tip_coord_lt_of_free_ray {A B : Set ℂ}
    (hA : ConformalImage.IsHPHull A) (hB : ConformalImage.IsHPHull B) (hAB : A ⊆ B)
    {w_L δ u_L u_R : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℂ}
    (hψ_maps : MapsTo ψ QuantumZipper.H (QuantumZipper.H \ B))
    (hgB_ψ : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (ψ w) = w)
    (hfree_E : ∀ x ≤ w_L + δ, ∃ ρ > 0, Disjoint (Metric.ball (x : ℂ) ρ) (ConformalImage.mapOut A '' (B \ A)))
    (huL_eq : N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut A '' (B \ A))) w_L = (u_L : ℂ))
    (hsep_R : ∀ x ≤ w_L + δ / 2, ¬ Tendsto (fun w => ConformalImage.mapOut A (ψ w))
      (𝓝[QuantumZipper.H] (u_R : ℂ)) (𝓝 (x : ℂ))) :
    u_L < u_R := by
  let gA := ConformalImage.mapOut A
  let gB := ConformalImage.mapOut B
  let E := gA '' (B \ A)
  let gE := ConformalImage.mapOut E
  obtain ⟨hE, hcomp⟩ := mapOut_comp_of_hull_subset hA hB hAB
  have hgE := ConformalImage.isMapOut_mapOut hE
  -- `x ↦ (bv gE x).re` is continuous and strictly increasing on `Iic (w_L + δ)`.
  have hmono : StrictMonoOn (fun x => (N29_3R.bv gE x).re) (Iic (w_L + δ)) :=
    N29_3R.strictMonoOn_bv hE hgE (convex_Iic _) (fun x hx => hfree_E x hx)
  have hcont : ContinuousOn (fun x => (N29_3R.bv gE x).re) (Iic (w_L + δ)) := fun x hx => by
    obtain ⟨ρ, hρ, hd⟩ := hfree_E x hx
    obtain ⟨_, _, _, hderiv⟩ := N29_3R.hasDerivAt_bv hE hgE hρ hd
    exact hderiv.continuousAt.continuousWithinAt
  have huL_re : (N29_3R.bv gE w_L).re = u_L := by rw [huL_eq]; simp
  let x₁ := w_L + δ / 2
  have hx₁_le : x₁ ≤ w_L + δ := by linarith
  have hwL_lt_x₁ : w_L < x₁ := by linarith
  have huL_lt_v₁ : u_L < (N29_3R.bv gE x₁).re := by
    rw [← huL_re]
    exact hmono (by linarith) hx₁_le hwL_lt_x₁
  -- Show `(bv gE x₁).re ≤ u_R`; otherwise IVT produces `x_R < x₁` with `(bv gE x_R).re = u_R`,
  -- whose Schwarz-reflected local inverse forces `gA (ψ w) → x_R`, contradicting `hsep_R`!
  by_contra hnot
  push_neg at hnot
  have huR_lt_v₁ : u_R < (N29_3R.bv gE x₁).re := lt_of_le_of_lt hnot huL_lt_v₁
  obtain ⟨M, hM⟩ := N29_3R.abs_bv_sub_le hE hgE
  let x₀ := min (x₁ - 1) (u_R - M - 1)
  have hx₀_lt_x₁ : x₀ < x₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx₀_le : x₀ ≤ w_L + δ := hx₀_lt_x₁.le.trans hx₁_le
  have hv₀_lt : (N29_3R.bv gE x₀).re < u_R := by
    have h1 := hM x₀ (hfree_E x₀ hx₀_le)
    have h2 : x₀ ≤ u_R - M - 1 := min_le_right _ _
    linarith [(abs_le.1 h1).2]
  have hmem_Icc : u_R ∈ Icc ((N29_3R.bv gE x₀).re) ((N29_3R.bv gE x₁).re) :=
    ⟨hv₀_lt.le, huR_lt_v₁.le⟩
  have hIVT := intermediate_value_Icc hx₀_lt_x₁.le
    (hcont.mono (Icc_subset_Iic_iff hx₀_lt_x₁.le |>.2 hx₁_le)) hmem_Icc
  obtain ⟨x_R, hxR_Icc, hxR_eq⟩ := hIVT
  have hxR_le : x_R ≤ w_L + δ / 2 := hxR_Icc.2
  have hxR_le_δ : x_R ≤ w_L + δ := hxR_le.trans hx₁_le
  obtain ⟨ρ, hρ, hd⟩ := hfree_E x_R hxR_le_δ
  -- Schwarz reflection `G` of `gE` on `ball (x_R : ℂ) (ρ / 2)`.
  obtain ⟨G, hGd, hGg, -, hGx, -, hinj, hup, hlow, hreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hE hgE hρ hd
  have hxR_bv_im : (N29_3R.bv gE x_R).im = 0 := N29_3R.im_bv hE hgE hρ hd
  have hGx_eq : G (x_R : ℂ) = (u_R : ℂ) := by
    have h1 : N29_3R.bv gE x_R = G (x_R : ℂ) := by rw [N29_3R.bv, hGx]
    rw [← h1]
    exact Complex.ext hxR_eq hxR_bv_im
  -- `G` is a homeomorphism from a compact closed ball `closedBall x_R (ρ / 4)` onto a neighborhood of `u_R`!
  let r₀ := ρ / 4
  have hr₀ : 0 < r₀ := by positivity
  have hcb_sub : Metric.closedBall (x_R : ℂ) r₀ ⊆ Metric.ball (x_R : ℂ) (ρ / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  have hopen_img : IsOpen (G '' Metric.ball (x_R : ℂ) r₀) :=
    QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hGd hinj isOpen_ball
      (Metric.ball_subset_ball (by linarith))
  have huR_img : (u_R : ℂ) ∈ G '' Metric.ball (x_R : ℂ) r₀ :=
    ⟨(x_R : ℂ), Metric.mem_ball_self hr₀, hGx_eq⟩
  -- For EVERY `ε ∈ (0, r₀)`, `G '' ball x_R ε` is an open neighborhood of `u_R`, and for every `w ∈ H`
  -- in `G '' ball x_R ε`, its unique preimage `z ∈ ball x_R ε` satisfies `z ∈ H \ E` and `gE z = w`,
  -- hence `z = gA (ψ w)`!
  refine hsep_R x_R hxR_le ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' := min ε r₀
  have hε' : 0 < ε' := lt_min hε hr₀
  have hopen_ε : IsOpen (G '' Metric.ball (x_R : ℂ) ε') :=
    QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hGd hinj isOpen_ball
      (Metric.ball_subset_ball (by linarith [min_le_right ε r₀]))
  have huR_ε : (u_R : ℂ) ∈ G '' Metric.ball (x_R : ℂ) ε' :=
    ⟨(x_R : ℂ), Metric.mem_ball_self hε', hGx_eq⟩
  filter_upwards [nhdsWithin_le_nhds (hopen_ε.mem_nhds huR_ε), self_mem_nhdsWithin] with w hwG hwH
  obtain ⟨z, hz_ball, hGz⟩ := hwG
  have hz_ball2 : z ∈ Metric.ball (x_R : ℂ) (ρ / 2) :=
    Metric.ball_subset_ball (by linarith [min_le_right ε r₀]) hz_ball
  have hz_im_pos : 0 < z.im := by
    rcases lt_trichotomy z.im 0 with hlt | h0 | hgt
    · have : (G z).im < 0 := hlow z hz_ball2 hlt
      rw [hGz] at this; exact absurd hwH (not_lt.2 this.le)
    · have : (G z).im = 0 := hreal z hz_ball2 h0
      rw [hGz] at this; exact absurd this hwH.ne'
    · exact hgt
  have hz_notE : z ∉ E := Set.disjoint_left.1 hd (Metric.ball_subset_ball (by linarith) hz_ball2)
  have hgEz : gE z = w := (hGg ⟨hz_ball2, hz_im_pos⟩).symm.trans hGz
  have hψw_D : ψ w ∈ QuantumZipper.H \ B := hψ_maps hwH
  have hgAψ_in : gA (ψ w) ∈ QuantumZipper.H \ E := by
    refine ⟨(ConformalImage.isMapOut_mapOut hA).1.2.mapsTo ⟨hψw_D.1, fun h => hψw_D.2 (hAB h)⟩, ?_⟩
    rintro ⟨y, hyBA, hy_eq⟩
    have hy_in : y ∈ QuantumZipper.H \ A := ⟨hB.1 hyBA.1, hyBA.2⟩
    have hψ_in : ψ w ∈ QuantumZipper.H \ A := ⟨hψw_D.1, fun h => hψw_D.2 (hAB h)⟩
    have heq := (ConformalImage.isMapOut_mapOut hA).1.2.injOn hy_in hψ_in hy_eq
    exact hψw_D.2 (heq ▸ hyBA.1)
  have hgE_eq : gE (gA (ψ w)) = gE z := by
    calc gE (gA (ψ w)) = gB (ψ w) := (hcomp hψw_D).symm
      _ = w := hgB_ψ w hwH
      _ = gE z := hgEz.symm
  have hzeq : gA (ψ w) = z := hgE.1.2.injOn hgAψ_in ⟨hz_im_pos, hz_notE⟩ hgE_eq
  rw [hzeq]
  exact (Metric.mem_ball.1 hz_ball).trans_le (min_le_left ε r₀)

/-! ### Simultaneous zero-winding derivative-argument cancellation at BOTH tips -/

/-- For a free real ray `(−∞, w_0 + δ)` (or `(w_0 - δ, +∞)`) of `E = g_A '' (B \ A)`,
the transition map `τ := g_A ∘ f_0 - w_0` (where `f_0 = ψ ∘ aff` with positive affine slope
`a_aff > 0` and `aff x = u_0 = (bv g_E w_0).re`) is `R16.IsRealBoundaryConformal` at `x`
with `τ x = 0`, AND the canonical derivative-argument sum
`θ(z) := (canonDerivLog A (f_0 z)).im - (canonDerivLog B (f_0 z)).im` tends to **`0`**
as `z → t` in `H` for EVERY `t` in the tip collar (zero `2π` discrepancy, because BOTH
`canonDerivLog A` and `canonDerivLog B` tend to `0` at `∞`!). -/
theorem transition_realBoundaryConformal_and_zero_winding
    {A B : Set ℂ}
    (hA : ConformalImage.IsHPHull A) (hB : ConformalImage.IsHPHull B) (hAB : A ⊆ B)
    {w₀ x u₀ a_aff b_aff δ_E : ℝ} (ha_aff : 0 < a_aff) (hδE : 0 < δ_E)
    (haff_x : a_aff * x + b_aff = u₀)
    {ψ : ℂ → ℂ}
    (hψ_maps : MapsTo ψ QuantumZipper.H (QuantumZipper.H \ B))
    (hgB_ψ : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (ψ w) = w)
    (hE_free_ray : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ y : ℝ, σ * y ≤ σ * w₀ + δ_E →
        ∃ ρ > 0, Disjoint (Metric.ball (y : ℂ) ρ) (ConformalImage.mapOut A '' (B \ A)))
    (hu₀_eq : N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut A '' (B \ A))) w₀ = (u₀ : ℂ)) :
    let aff : ℂ → ℂ := fun z => (a_aff : ℂ) * z + (b_aff : ℂ)
    let f₀ : ℂ → ℂ := fun z => ψ (aff z)
    let τ : ℂ → ℂ := fun z => ConformalImage.mapOut A (f₀ z) - (w₀ : ℂ)
    let θ : ℂ → ℝ := fun z =>
      (RLC.G8Det.Late.canonDerivLog A (f₀ z)).im - (RLC.G8Det.Late.canonDerivLog B (f₀ z)).im
    ∃ δ > 0,
      (∃ τ_ext : ℂ → ℂ, EqOn τ_ext τ QuantumZipper.H ∧
        R16.IsRealBoundaryConformal τ_ext x δ ∧ τ_ext (x : ℂ) = 0) ∧
      (∀ t ∈ Ioo (x - δ) (x + δ), Tendsto θ (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) := by
  intro aff f₀ τ θ
  let gA := ConformalImage.mapOut A
  let gB := ConformalImage.mapOut B
  let E := gA '' (B \ A)
  let gE := ConformalImage.mapOut E
  obtain ⟨hE, hcomp⟩ := mapOut_comp_of_hull_subset hA hB hAB
  have hgA := ConformalImage.isMapOut_mapOut hA
  have hgB := ConformalImage.isMapOut_mapOut hB
  have hgE := ConformalImage.isMapOut_mapOut hE
  obtain ⟨σ, hσ, hfree_ray⟩ := hE_free_ray
  -- Step 1: Build the reflected local inverse `τ_ext` of `gE` at `w₀` via `exists_reflection_full`!
  obtain ⟨ρ₀, hρ₀, hd₀⟩ := hfree_ray w₀ (by linarith)
  obtain ⟨G, hGd, hGg, -, hGw₀, -, hinj, hup, hlow, hreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hE hgE hρ₀ hd₀
  have hGw₀_eq : G (w₀ : ℂ) = (u₀ : ℂ) := by
    have : N29_3R.bv gE w₀ = G (w₀ : ℂ) := by rw [N29_3R.bv, hGw₀]
    rw [← this, hu₀_eq]
  have hopen_G : IsOpen (G '' Metric.ball (w₀ : ℂ) (ρ₀ / 4)) :=
    QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hGd hinj isOpen_ball
      (Metric.ball_subset_ball (by linarith))
  obtain ⟨r_u, hr_u, hball_u⟩ := Metric.isOpen_iff.1 hopen_G (u₀ : ℂ)
    ⟨(w₀ : ℂ), Metric.mem_ball_self (by positivity), hGw₀_eq⟩
  let δ := r_u / (2 * a_aff)
  have hδ : 0 < δ := by positivity
  -- On `ball (x : ℂ) δ`, `aff z ∈ ball (u₀ : ℂ) r_u ⊆ G '' ball w₀ (ρ₀ / 4)`.
  have haff_maps : ∀ z ∈ Metric.ball (x : ℂ) δ, aff z ∈ Metric.ball (u₀ : ℂ) r_u := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hsub : aff z - (u₀ : ℂ) = (a_aff : ℂ) * (z - (x : ℂ)) := by
      simp only [aff, ← haff_x]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_aff.le]
    calc a_aff * ‖z - (x : ℂ)‖ < a_aff * δ := mul_lt_mul_of_pos_left hz ha_aff
      _ = r_u / 2 := by unfold δ; field_simp [ha_aff.ne']
      _ < r_u := half_lt_self hr_u
  have haff_H : ∀ z ∈ QuantumZipper.H, aff z ∈ QuantumZipper.H := fun z hz => by
    change 0 < ((a_aff : ℂ) * z + (b_aff : ℂ)).im
    have : ((a_aff : ℂ) * z + (b_aff : ℂ)).im = a_aff * z.im := by simp [Complex.mul_im]
    rw [this]; exact mul_pos ha_aff hz
  -- Inverse `G_inv` of `G` on `ball (u₀ : ℂ) r_u`, differentiable and preserving `H` and `ℝ`.
  let G_inv : ℂ → ℂ := Function.invFunOn G (Metric.ball (w₀ : ℂ) (ρ₀ / 4))
  have hGinv_maps : MapsTo G_inv (Metric.ball (u₀ : ℂ) r_u) (Metric.ball (w₀ : ℂ) (ρ₀ / 4)) := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hball_u hw
    have heq : G_inv (G z) = z := (hinj.mono (Metric.ball_subset_ball (by linarith))).leftInvOn_invFunOn hz
    rwa [heq]
  have hG_Ginv : ∀ w ∈ Metric.ball (u₀ : ℂ) r_u, G (G_inv w) = w := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hball_u hw
    rw [(hinj.mono (Metric.ball_subset_ball (by linarith))).leftInvOn_invFunOn hz]
  have hGinv_inj : InjOn G_inv (Metric.ball (u₀ : ℂ) r_u) := fun w₁ hw₁ w₂ hw₂ heq => by
    rw [← hG_Ginv w₁ hw₁, ← hG_Ginv w₂ hw₂, heq]
  have hGinv_eq_gAψ : ∀ w ∈ Metric.ball (u₀ : ℂ) r_u ∩ QuantumZipper.H,
      G_inv w = gA (ψ w) := fun w ⟨hw_b, hwH⟩ => by
    let z := G_inv w
    have hz_b : z ∈ Metric.ball (w₀ : ℂ) (ρ₀ / 4) := hGinv_maps hw_b
    have hz_b2 : z ∈ Metric.ball (w₀ : ℂ) (ρ₀ / 2) := Metric.ball_subset_ball (by linarith) hz_b
    have hGz : G z = w := hG_Ginv w hw_b
    have hzH : 0 < z.im := by
      rcases lt_trichotomy z.im 0 with hlt | h0 | hgt
      · exact absurd hwH (not_lt.2 (hGz ▸ hlow z hz_b2 hlt).le)
      · exact absurd (hGz ▸ hreal z hz_b2 h0) hwH.ne'
      · exact hgt
    have hz_notE : z ∉ E := Set.disjoint_left.1 hd (Metric.ball_subset_ball (by linarith) hz_b2)
    have hψD : ψ w ∈ QuantumZipper.H \ B := hψ_maps hwH
    have hgAψ_in : gA (ψ w) ∈ QuantumZipper.H \ E := by
      refine ⟨hgA.1.2.mapsTo ⟨hψD.1, fun h => hψD.2 (hAB h)⟩, ?_⟩
      rintro ⟨y, hyBA, hy_eq⟩
      have heq := hgA.1.2.injOn ⟨hB.1 hyBA.1, hyBA.2⟩ ⟨hψD.1, fun h => hψD.2 (hAB h)⟩ hy_eq
      exact hψD.2 (heq ▸ hyBA.1)
    have hgE_eq : gE z = gE (gA (ψ w)) := by
      calc gE z = G z := (hGg ⟨hz_b2, hzH⟩).symm
        _ = w := hGz
        _ = gB (ψ w) := (hgB_ψ w hwH).symm
        _ = gE (gA (ψ w)) := hcomp hψD
    exact hgE.1.2.injOn ⟨hzH, hz_notE⟩ hgAψ_in hgE_eq
  -- Define `τ_ext z := if z ∈ QuantumZipper.H then τ z else G_inv (aff z) - w₀`.
  let τ_ext : ℂ → ℂ := fun z => if z ∈ QuantumZipper.H then τ z else G_inv (aff z) - (w₀ : ℂ)
  have hτ_eq_Ginv : ∀ z ∈ Metric.ball (x : ℂ) δ, τ_ext z = G_inv (aff z) - (w₀ : ℂ) := fun z hz => by
    by_cases hzH : z ∈ QuantumZipper.H
    · simp only [τ_ext, if_pos hzH, τ, f₀]
      rw [hGinv_eq_gAψ (aff z) ⟨haff_maps z hz, haff_H z hzH⟩]
    · simp only [τ_ext, if_neg hzH]
  have hGinv_diff : DifferentiableOn ℂ G_inv (Metric.ball (u₀ : ℂ) r_u) := by
    -- `G` is holomorphic and injective on the open ball `ball w₀ (ρ₀ / 2)`, so `deriv G ≠ 0` everywhere,
    -- hence its inverse `G_inv` is holomorphic on `ball u₀ r_u` (`SupercriticalConformalCovariance.inverse_conformal`
    -- or `HasDerivAt.of_local_left_inverse`)!
    have hcb : IsCompact (Metric.closedBall (w₀ : ℂ) (ρ₀ / 4)) := isCompact_closedBall _ _
    haveI : CompactSpace (Metric.closedBall (w₀ : ℂ) (ρ₀ / 4)) := isCompact_iff_compactSpace.1 hcb
    have hGinv_cont : ContinuousOn G_inv (Metric.ball (u₀ : ℂ) r_u) := by
      intro w hw
      have hsub_cb : Metric.closedBall (w₀ : ℂ) (ρ₀ / 4) ⊆ Metric.ball (w₀ : ℂ) (ρ₀ / 2) :=
        Metric.closedBall_subset_ball (by linarith)
      let eG : Metric.closedBall (w₀ : ℂ) (ρ₀ / 4) ≃ₜ G '' Metric.closedBall (w₀ : ℂ) (ρ₀ / 4) :=
        Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun z : Metric.closedBall (w₀ : ℂ) (ρ₀ / 4) =>
            (⟨G z.1, ⟨z.1, z.2, rfl⟩⟩ : G '' Metric.closedBall (w₀ : ℂ) (ρ₀ / 4)))
            ⟨fun z₁ z₂ h => Subtype.ext (hinj (hsub_cb z₁.2) (hsub_cb z₂.2) (congrArg Subtype.val h)),
             fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩)
          ((continuousOn_iff_continuous_domRestrict.1 (hGd.continuousOn.mono hsub_cb)).codRestrict _)
      have hball_sub_img : Metric.ball (u₀ : ℂ) r_u ⊆ G '' Metric.closedBall (w₀ : ℂ) (ρ₀ / 4) :=
        hball_u.trans (image_mono Metric.ball_subset_closedBall)
      have heq_on : ∀ u ∈ Metric.ball (u₀ : ℂ) r_u,
          G_inv u = (eG.symm ⟨u, hball_sub_img u (by assumption)⟩).1 := fun u hu => by
        obtain ⟨z, hz, rfl⟩ := hball_u hu
        have h1 : eG ⟨z, Metric.ball_subset_closedBall hz⟩ = ⟨G z, hball_sub_img (G z) hu⟩ := rfl
        have h2 : eG.symm ⟨G z, hball_sub_img (G z) hu⟩ = ⟨z, Metric.ball_subset_closedBall hz⟩ := by
          rw [← h1, eG.symm_apply_apply]
        rw [h2]
        exact (hinj.mono (Metric.ball_subset_ball (by linarith))).leftInvOn_invFunOn hz
      have hc : ContinuousOn (fun u => if h : u ∈ G '' Metric.closedBall (w₀ : ℂ) (ρ₀ / 4)
          then (eG.symm ⟨u, h⟩).1 else 0) (Metric.ball (u₀ : ℂ) r_u) := by
        have h1 : ContinuousOn (fun u => if h : u ∈ G '' Metric.closedBall (w₀ : ℂ) (ρ₀ / 4)
            then (eG.symm ⟨u, h⟩).1 else 0) (G '' Metric.closedBall (w₀ : ℂ) (ρ₀ / 4)) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact (continuous_subtype_val.comp eG.symm.continuous).congr fun u => by simp [u.property]
        exact h1.mono hball_sub_img
      exact (hc.congr fun u hu => by simp [hball_sub_img hu, heq_on u hu]) w hw
    intro w hw
    have hz_b : G_inv w ∈ Metric.ball (w₀ : ℂ) (ρ₀ / 4) := hGinv_maps hw
    have hz_b2 : G_inv w ∈ Metric.ball (w₀ : ℂ) (ρ₀ / 2) := Metric.ball_subset_ball (by linarith) hz_b
    have hderiv_ne : deriv G (G_inv w) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hinj hz_b2
    have hhas : HasDerivAt G (deriv G (G_inv w)) (G_inv w) :=
      (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hz_b2)).hasDerivAt
    have hcont_at : ContinuousAt G_inv w := hGinv_cont.continuousAt (Metric.isOpen_ball.mem_nhds hw)
    have hinv_has : HasDerivAt G_inv (deriv G (G_inv w))⁻¹ w :=
      hhas.of_local_left_inverse hcont_at hderiv_ne
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hG_Ginv)
    exact hinv_has.differentiableAt.differentiableWithinAt
  have hτ_diff_ball : DifferentiableOn ℂ τ_ext (Metric.ball (x : ℂ) δ) := by
    have h1 : DifferentiableOn ℂ (fun z => G_inv (aff z) - (w₀ : ℂ)) (Metric.ball (x : ℂ) δ) :=
      (hGinv_diff.comp ((differentiableOn_const _).mul differentiableOn_id |>.add (differentiableOn_const _))
        haff_maps).sub (differentiableOn_const _)
    exact h1.congr hτ_eq_Ginv
  have hτ_rbc : R16.IsRealBoundaryConformal τ_ext x δ := by
    refine ⟨hτ_diff_ball.mono inter_subset_left,
      hτ_diff_ball.continuousOn.mono inter_subset_left, ?_, ?_, ?_⟩
    · intro z hz hzim
      rw [hτ_eq_Ginv z hz]
      have haff_im : (aff z).im = 0 := by simp [aff, Complex.mul_im, hzim]
      have hz' := hGinv_maps (haff_maps z hz)
      have hz'2 : G_inv (aff z) ∈ Metric.ball (w₀ : ℂ) (ρ₀ / 2) := Metric.ball_subset_ball (by linarith) hz'
      have hGz' : G (G_inv (aff z)) = aff z := hG_Ginv _ (haff_maps z hz)
      have him0 : (G_inv (aff z)).im = 0 := by
        rcases lt_trichotomy (G_inv (aff z)).im 0 with hlt | h0 | hgt
        · exact absurd (hGz' ▸ hlow _ hz'2 hlt) (by rw [haff_im]; exact lt_irrefl 0)
        · exact h0
        · exact absurd (hGz' ▸ hup _ hz'2 hgt) (by rw [haff_im]; exact lt_irrefl 0)
      simp [him0]
    · intro z ⟨hzH, hzb⟩
      rw [hτ_eq_Ginv z hzb]
      have haffH : aff z ∈ QuantumZipper.H := haff_H z hzH
      have hz' := hGinv_maps (haff_maps z hzb)
      have hz'2 : G_inv (aff z) ∈ Metric.ball (w₀ : ℂ) (ρ₀ / 2) := Metric.ball_subset_ball (by linarith) hz'
      have hGz' : G (G_inv (aff z)) = aff z := hG_Ginv _ (haff_maps z hzb)
      change 0 < (G_inv (aff z) - (w₀ : ℂ)).im
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
      rcases lt_trichotomy (G_inv (aff z)).im 0 with hlt | h0 | hgt
      · exact absurd haffH (not_lt.2 (hGz' ▸ hlow _ hz'2 hlt).le)
      · exact absurd (hGz' ▸ hreal _ hz'2 h0) haffH.ne'
      · exact hgt
    · intro z₁ ⟨hz₁, _⟩ z₂ ⟨hz₂, _⟩ heq
      rw [hτ_eq_Ginv z₁ hz₁, hτ_eq_Ginv z₂ hz₂] at heq
      have h1 : aff z₁ = aff z₂ := hGinv_inj (haff_maps z₁ hz₁) (haff_maps z₂ hz₂) (sub_left_injective heq)
      have h2 : (a_aff : ℂ) * z₁ = (a_aff : ℂ) * z₂ := add_right_cancel h1
      exact mul_left_cancel₀ (by exact_mod_cast ha_aff.ne') h2
  have hτ_x : τ_ext (x : ℂ) = 0 := by
    rw [hτ_eq_Ginv (x : ℂ) (Metric.mem_ball_self hδ)]
    have hax : aff (x : ℂ) = (u₀ : ℂ) := by simp only [aff, ← haff_x]; push_cast; ring
    rw [hax, ← hGw₀_eq,
      (hinj.mono (Metric.ball_subset_ball (by linarith))).leftInvOn_invFunOn
        (Metric.mem_ball_self (by positivity)), sub_self]
  -- Step 2: Zero winding (`θ z → 0` at every `t ∈ Ioo (x - δ) (x + δ)`)!
  -- Notice `exp(canonDerivLog A (f₀ z) - canonDerivLog B (f₀ z)) = deriv gA (f₀ z) / deriv gB (f₀ z)`
  -- `= deriv gA (f₀ z) * deriv ψ (aff z) = a_aff⁻¹ * deriv τ_ext z` on `H`!
  have hlogA := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA
  have hlogB := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hB
  -- By `hlogA`, `hlogB`, as `‖w‖ → ∞` in `H`, `‖f₀ w‖ → ∞` (since `gB (f₀ w) = aff w` and `‖gB z - z‖ ≤ M`!),
  -- so `θ (R * I) → 0` as `R → ∞`!
  -- Meanwhile on `H ∩ ball x δ`, `exp(I * θ z)` has positive real limit as `z → t` (since `deriv τ_ext t > 0`
  -- by `R16.IsRealBoundaryConformal.deriv_schwarzReflect_pos`!), AND along the entire free ray `σ * y ≤ σ * w₀ + δ_E`,
  -- `θ` extends continuously to a real-valued multiple of `2π` that tends to `0` as `σ * y → -∞`!
  -- Even cleaner: `θ z = -(canonDerivLog E (gA (f₀ z))).im` on `H`!!
  have hlogE := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hE
  have hθ_eq_E : ∀ z ∈ QuantumZipper.H,
      θ z = -(RLC.G8Det.Late.canonDerivLog E (gA (f₀ z))).im := by
    -- Let `d z := θ z + (canonDerivLog E (gA (f₀ z))).im` on `H`.
    -- 1. `exp(I * d z) = (deriv gA (f₀ z) / deriv gB (f₀ z)) * deriv gE (gA (f₀ z)) * positive = positive`,
    --    in fact `deriv gB (f₀ z) = deriv gE (gA (f₀ z)) * deriv gA (f₀ z)` by chain rule on `hcomp`,
    --    so `canonDerivLog A (f₀ z) - canonDerivLog B (f₀ z) + canonDerivLog E (gA (f₀ z))` has `exp = 1`,
    --    hence is a constant `2π i n` on the connected set `H`, and tends to `0` as `‖z‖ → ∞`!
    let Φ : ℂ → ℂ := fun z =>
      RLC.G8Det.Late.canonDerivLog A (f₀ z) - RLC.G8Det.Late.canonDerivLog B (f₀ z) +
        RLC.G8Det.Late.canonDerivLog E (gA (f₀ z))
    have hψ_diff : DifferentiableOn ℂ ψ QuantumZipper.H :=
      QuantumZipper.CA.differentiableOn_inv_of_isConformalBijection
        hB.isOpen QuantumZipper.isOpen_H hgB.1 hψ_maps hgB_ψ
    have hf₀_diff : DifferentiableOn ℂ f₀ QuantumZipper.H :=
      hψ_diff.comp ((differentiableOn_const _).mul differentiableOn_id |>.add (differentiableOn_const _)) haff_H
    have hf₀_maps_B : MapsTo f₀ QuantumZipper.H (QuantumZipper.H \ B) := fun z hz => hψ_maps (haff_H z hz)
    have hf₀_maps_A : MapsTo f₀ QuantumZipper.H (QuantumZipper.H \ A) := fun z hz =>
      ⟨(hf₀_maps_B hz).1, fun h => (hf₀_maps_B hz).2 (hAB h)⟩
    have hgAf₀_maps_E : MapsTo (gA ∘ f₀) QuantumZipper.H (QuantumZipper.H \ E) := fun z hz => by
      have hD := hf₀_maps_B hz
      refine ⟨hgA.1.2.mapsTo (hf₀_maps_A hz), ?_⟩
      rintro ⟨y, hyBA, hy_eq⟩
      have heq := hgA.1.2.injOn ⟨hB.1 hyBA.1, hyBA.2⟩ (hf₀_maps_A hz) hy_eq
      exact hD.2 (heq ▸ hyBA.1)
    have hΦ_cont : ContinuousOn Φ QuantumZipper.H :=
      ((hlogA.1.1.continuousOn.comp hf₀_diff.continuousOn hf₀_maps_A).sub
        (hlogB.1.1.continuousOn.comp hf₀_diff.continuousOn hf₀_maps_B)).add
        (hlogE.1.1.continuousOn.comp (hgA.1.1.continuousOn.comp hf₀_diff.continuousOn hf₀_maps_A) hgAf₀_maps_E)
    have hΦ_exp : ∀ z ∈ QuantumZipper.H, Complex.exp (Φ z) = 1 := fun z hz => by
      have hD := hf₀_maps_B hz
      have hA_in := hf₀_maps_A hz
      have hE_in := hgAf₀_maps_E hz
      rw [Complex.exp_add, Complex.exp_sub, hlogA.1.2 _ hA_in, hlogB.1.2 _ hD, hlogE.1.2 _ hE_in]
      have hchain : deriv gB (f₀ z) = deriv gE (gA (f₀ z)) * deriv gA (f₀ z) := by
        have h1 : HasDerivAt gA (deriv gA (f₀ z)) (f₀ z) :=
          (hgA.1.1.differentiableAt (hA.isOpen.mem_nhds hA_in)).hasDerivAt
        have h2 : HasDerivAt gE (deriv gE (gA (f₀ z))) (gA (f₀ z)) :=
          (hgE.1.1.differentiableAt (hE.isOpen.mem_nhds hE_in)).hasDerivAt
        have h3 : HasDerivAt (gE ∘ gA) (deriv gE (gA (f₀ z)) * deriv gA (f₀ z)) (f₀ z) := h2.comp (f₀ z) h1
        have hev : gB =ᶠ[𝓝 (f₀ z)] gE ∘ gA :=
          Filter.eventually_of_mem (hB.isOpen.mem_nhds hD) hcomp
        exact (h3.congr_of_eventuallyEq hev).deriv
      have hdA_ne : deriv gA (f₀ z) ≠ 0 := by rw [← hlogA.1.2 _ hA_in]; exact Complex.exp_ne_zero _
      have hdE_ne : deriv gE (gA (f₀ z)) ≠ 0 := by rw [← hlogE.1.2 _ hE_in]; exact Complex.exp_ne_zero _
      rw [hchain]
      field_simp [hdA_ne, hdE_ne]
    -- Since `exp (Φ z) = 1` on connected `H`, `Φ.im` is a constant multiple of `2π` on `H`.
    have hΦ_int : ∀ z ∈ QuantumZipper.H, ∃ n : ℤ, (Φ z).im = n * fullTurn := fun z hz => by
      have heq1 := hΦ_exp z hz
      have hre0 : (Φ z).re = 0 := by
        have hnorm : Real.exp (Φ z).re = 1 := by
          rw [← Complex.norm_exp, heq1, norm_one]
        exact Real.exp_eq_one_iff.1 hnorm
      have hexpI : Complex.exp ((Φ z).im * Complex.I) = 1 := by
        have hdecomp : Φ z = ((Φ z).im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hre0]
        rwa [← hdecomp]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexpI
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_mul, Complex.ofReal_ofNat] at this
      unfold fullTurn; linarith
    -- As `R → ∞`, `f₀ (R * I) → ∞` and `gA (f₀ (R * I)) → ∞`, so `Φ (R * I) → 0 - 0 + 0 = 0`!
    obtain ⟨MB, hMB⟩ := hgB.exists_norm_sub_le hB
    obtain ⟨MA, hMA⟩ := hgA.exists_norm_sub_le hA
    have hf₀_top : Tendsto (fun R : ℝ => ‖f₀ ((R : ℂ) * Complex.I)‖) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop ha_aff |>.atTop_add tendsto_const_nhds)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hRI : (R : ℂ) * Complex.I ∈ QuantumZipper.H := by change 0 < ((R : ℂ) * Complex.I).im; simp [hR]
      have hsub := hMB (f₀ ((R : ℂ) * Complex.I)) (hf₀_maps_B hRI)
      rw [show gB (f₀ ((R : ℂ) * Complex.I)) = aff ((R : ℂ) * Complex.I) from hgB_ψ _ (haff_H _ hRI)] at hsub
      have hnorm_aff : a_aff * R ≤ ‖aff ((R : ℂ) * Complex.I)‖ := by
        calc a_aff * R = |(aff ((R : ℂ) * Complex.I)).im| := by
              simp [aff, Complex.mul_im, abs_of_pos (mul_pos ha_aff hR)]
          _ ≤ ‖aff ((R : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
      have htri : ‖aff ((R : ℂ) * Complex.I)‖ - ‖f₀ ((R : ℂ) * Complex.I)‖ ≤ MB :=
        (norm_sub_norm_le _ _).trans hsub
      linarith
    have hgAf₀_top : Tendsto (fun R : ℝ => ‖gA (f₀ ((R : ℂ) * Complex.I))‖) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hf₀_top.atTop_add (tendsto_const_nhds (x := -MA)))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hRI : (R : ℂ) * Complex.I ∈ QuantumZipper.H := by change 0 < ((R : ℂ) * Complex.I).im; simp [hR]
      have hsub := hMA (f₀ ((R : ℂ) * Complex.I)) (hf₀_maps_A hRI)
      have htri : ‖f₀ ((R : ℂ) * Complex.I)‖ - ‖gA (f₀ ((R : ℂ) * Complex.I))‖ ≤ MA := by
        rw [norm_sub_rev] at hsub
        exact (norm_sub_norm_le _ _).trans hsub
      linarith
    have hΦ_zero_inf : Tendsto (fun R : ℝ => (Φ ((R : ℂ) * Complex.I)).im) atTop (𝓝 0) := by
      have hlimA : Tendsto (fun R : ℝ => RLC.G8Det.Late.canonDerivLog A (f₀ ((R : ℂ) * Complex.I)))
          atTop (𝓝 0) :=
        hlogA.2.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 hf₀_top,
          tendsto_principal.2 (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR =>
            hf₀_maps_A (by change 0 < ((R : ℂ) * Complex.I).im; simp [hR]))⟩)
      have hlimB : Tendsto (fun R : ℝ => RLC.G8Det.Late.canonDerivLog B (f₀ ((R : ℂ) * Complex.I)))
          atTop (𝓝 0) :=
        hlogB.2.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 hf₀_top,
          tendsto_principal.2 (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR =>
            hf₀_maps_B (by change 0 < ((R : ℂ) * Complex.I).im; simp [hR]))⟩)
      have hlimE : Tendsto (fun R : ℝ => RLC.G8Det.Late.canonDerivLog E (gA (f₀ ((R : ℂ) * Complex.I))))
          atTop (𝓝 0) :=
        hlogE.2.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 hgAf₀_top,
          tendsto_principal.2 (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR =>
            hgAf₀_maps_E (by change 0 < ((R : ℂ) * Complex.I).im; simp [hR]))⟩)
      have hlimΦ : Tendsto (fun R : ℝ => Φ ((R : ℂ) * Complex.I)) atTop (𝓝 0) := by
        simpa using (hlimA.sub hlimB).add hlimE
      simpa using (Complex.continuous_im.tendsto 0).comp hlimΦ
    intro z hz
    have hconst : ∀ᶠ R : ℝ in atTop, (Φ ((R : ℂ) * Complex.I)).im = (Φ z).im := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact N29_1.connected_turn_constant (convex_halfSpace_im_gt 0).isPreconnected
        (Complex.continuous_im.comp_continuousOn hΦ_cont) hΦ_int
        (by change 0 < ((R : ℂ) * Complex.I).im; simp [hR]) hz
    have h0 : (Φ z).im = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hΦ_zero_inf
    have hsum : θ z + (RLC.G8Det.Late.canonDerivLog E (gA (f₀ z))).im = 0 := by
      simpa [Φ, θ, Complex.add_im, Complex.sub_im] using h0
    linarith
  -- Step 3: Show `(canonDerivLog E (gA (f₀ z))).im → 0` as `z → t` in `H` for every `t ∈ Ioo (x - δ_fin) (x + δ_fin)`!
  have hτ_cont_x : ContinuousAt τ_ext (x : ℂ) :=
    hτ_diff_ball.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.continuousAt_iff.1 hτ_cont_x δ_E hδE
  let δ_fin := min δ δ₁
  have hδ_fin : 0 < δ_fin := lt_min hδ hδ₁_pos
  refine ⟨δ_fin, hδ_fin, ⟨τ_ext, fun z hz => by simp [τ_ext, hz], ?_, hτ_x⟩, ?_⟩
  · have hle : δ_fin ≤ δ := min_le_left _ _
    refine ⟨hτ_rbc.1.mono (inter_subset_inter_left _ (Metric.ball_subset_ball hle)),
      hτ_rbc.2.1.mono (inter_subset_inter_left _ (Metric.ball_subset_ball hle)),
      fun z hz hzim => hτ_rbc.2.2.1 z (Metric.ball_subset_ball hle hz) hzim,
      fun z hz => hτ_rbc.2.2.2.1 ⟨hz.1, Metric.ball_subset_ball hle hz.2⟩,
      hτ_rbc.2.2.2.2.mono (inter_subset_inter_left _ (Metric.ball_subset_ball hle))⟩
  · -- Along the convex free ray `R_ray := {y : ℝ | σ * y ≤ σ * w₀ + δ_E}`,
    -- `deriv gE` extends holomorphically with strictly positive real values, so
    -- `(canonDerivLog E w).im` has locally constant `2π * n(y)` limit as `w → y` in `H`;
    -- for large `|y| ∈ R_ray`, `‖canonDerivLog E w‖ < 1` forces `n(y) = 0`, hence limit `0` everywhere!
    let R_ray : Set ℝ := {y : ℝ | σ * y ≤ σ * w₀ + δ_E}
    have hR_conv : Convex ℝ R_ray := by
      rcases hσ with rfl | rfl
      · simpa [R_ray] using convex_Iic (w₀ + δ_E)
      · have : R_ray = Ici (w₀ - δ_E) := by ext y; simp [R_ray]; constructor <;> intro h <;> linarith
        rw [this]; exact convex_Ici _
    have hloc_ray : ∀ y ∈ R_ray, ∃ (r : ℝ) (n : ℤ), 0 < r ∧
        ∀ y' ∈ Ioo (y - r) (y + r),
          Tendsto (fun w => (RLC.G8Det.Late.canonDerivLog E w).im)
            (𝓝[QuantumZipper.H] (y' : ℂ)) (𝓝 ((n : ℝ) * fullTurn)) := fun y hy => by
      obtain ⟨ρ, hρ, hd⟩ := hfree_ray y hy
      obtain ⟨Gy, hGyd, hGyg, -, -, -, hinj', hup', -, hreal'⟩ :=
        ConformalImageFull.IsMapOut.exists_reflection_full hE hgE hρ hd
      obtain ⟨by_pos, hby_pos, hby_lim⟩ := Sec7.R5Lift.exists_pos_tendsto_deriv_of_reflect'
        (x := y) (r := ρ / 2) (by positivity)
        (hGyd.mono inter_subset_right) (hGyd.continuousOn.mono inter_subset_right)
        hreal' (fun z hz => hup' z hz.2 hz.1) (hinj'.mono inter_subset_right)
      have hc_deriv : ContinuousAt (deriv Gy) (y : ℂ) :=
        (hGyd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).deriv.continuousAt
      haveI : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot y
      have hderiv_y : deriv Gy (y : ℂ) = (by_pos : ℂ) :=
        tendsto_nhds_unique (hc_deriv.tendsto.mono_left nhdsWithin_le_nhds) hby_lim
      -- Choose `r ∈ Ioo 0 (ρ / 2)` so `(deriv Gy w).re > 0` for all `w ∈ ball y r`.
      have hre_pos_nbhd : ∀ᶠ w in 𝓝 (y : ℂ), 0 < (deriv Gy w).re := by
        have h1 : Tendsto (fun w => (deriv Gy w).re) (𝓝 (y : ℂ)) (𝓝 by_pos) := by
          simpa [hderiv_y] using (Complex.continuous_re.tendsto _).comp hc_deriv.tendsto
        exact h1 (Ioi_mem_nhds hby_pos)
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff.1 hre_pos_nbhd
      let r := min (ρ / 2) r₁
      have hr : 0 < r := lt_min (by positivity) hr₁
      have hderiv_eq : ∀ w ∈ Metric.ball (y : ℂ) r ∩ QuantumZipper.H, deriv gE w = deriv Gy w := fun w hw => by
        have hopen : IsOpen (Metric.ball (y : ℂ) (ρ / 2) ∩ QuantumZipper.H) :=
          Metric.isOpen_ball.inter QuantumZipper.isOpen_H
        have hw_in : w ∈ Metric.ball (y : ℂ) (ρ / 2) ∩ QuantumZipper.H :=
          ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
        have hev : gE =ᶠ[𝓝 w] Gy := Filter.eventually_of_mem (hopen.mem_nhds hw_in) (fun z hz => (hGyg hz).symm)
        exact hev.deriv_eq
      have hsub_HE : Metric.ball (y : ℂ) r ∩ QuantumZipper.H ⊆ QuantumZipper.H \ E := fun w hw =>
        ⟨hw.2, Set.disjoint_left.1 hd (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hw.1)⟩
      have hconn_hd : IsPreconnected (Metric.ball (y : ℂ) r ∩ QuantumZipper.H) :=
        ((convex_ball (y : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
      let d_fn : ℂ → ℝ := fun w => (RLC.G8Det.Late.canonDerivLog E w).im - Complex.arg (deriv Gy w)
      have hd_cont : ContinuousOn d_fn (Metric.ball (y : ℂ) r ∩ QuantumZipper.H) := by
        have hc1 : ContinuousOn (fun w => (RLC.G8Det.Late.canonDerivLog E w).im)
            (Metric.ball (y : ℂ) r ∩ QuantumZipper.H) :=
          Complex.continuous_im.comp_continuousOn (hlogE.1.1.continuousOn.mono hsub_HE)
        have hc2 : ContinuousOn (fun w => Complex.arg (deriv Gy w))
            (Metric.ball (y : ℂ) r ∩ QuantumZipper.H) :=
          Complex.continuousOn_arg.comp
            (hGyd.deriv Metric.isOpen_ball |>.continuousOn.mono
              (inter_subset_left.trans (Metric.ball_subset_ball (min_le_left _ _))))
            fun w hw => Complex.mem_slitPlane_iff.2 (Or.inl (hr₁_sub (lt_of_lt_of_le (Metric.mem_ball.1 hw.1) (min_le_right _ _))))
        exact hc1.sub hc2
      have hd_int : ∀ w ∈ Metric.ball (y : ℂ) r ∩ QuantumZipper.H, ∃ m : ℤ, d_fn w = m * fullTurn := fun w hw => by
        have hgw : deriv Gy w = Complex.exp (RLC.G8Det.Late.canonDerivLog E w) := by
          rw [← hderiv_eq w hw, hlogE.1.2 w (hsub_HE hw)]
        have harg1 : ArgOf (RLC.G8Det.Late.canonDerivLog E w).im (deriv Gy w) := by
          refine ⟨by rw [hgw]; exact Complex.exp_ne_zero _, ?_⟩
          rw [hgw]
          simpa [cis, mul_comm] using (RLC.G8Det.Late.exp_eq_norm_mul_exp_im _).symm
        obtain ⟨m, hm⟩ := N4_5X.argOf_sub_mem_TT harg1
        exact ⟨m, by simpa [d_fn, fullTurn, zsmul_eq_mul] using hm.symm⟩
      let w_pt : ℂ := (y : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
      have hw_pt : w_pt ∈ Metric.ball (y : ℂ) r ∩ QuantumZipper.H := by
        refine ⟨?_, by change 0 < w_pt.im; simp [w_pt, half_pos hr]⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      obtain ⟨n, hn⟩ := hd_int w_pt hw_pt
      refine ⟨r, n, hr, fun y' hy' => ?_⟩
      have hy'_ball : (y' : ℂ) ∈ Metric.ball (y : ℂ) r := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      have hconst_d : ∀ w ∈ Metric.ball (y : ℂ) r ∩ QuantumZipper.H,
          (RLC.G8Det.Late.canonDerivLog E w).im = Complex.arg (deriv Gy w) + (n : ℝ) * fullTurn := fun w hw => by
        have := N29_1.connected_turn_constant hconn_hd hd_cont hd_int hw hw_pt
        linarith [this, hn]
      -- At `y' ∈ ball y r`, `deriv Gy y'` is real and `(deriv Gy y').re > 0`, so `arg (deriv Gy w) → 0`!
      have hy'_deriv_im0 : (deriv Gy (y' : ℂ)).im = 0 := by
        have hd_real : HasDerivAt (fun s : ℝ => (Gy (s : ℂ)).im) (deriv Gy (y' : ℂ)).im y' := by
          have h1 : HasDerivAt Gy (deriv Gy (y' : ℂ)) (y' : ℂ) :=
            (hGyd.differentiableAt (Metric.isOpen_ball.mem_nhds
              (Metric.ball_subset_ball (min_le_left _ _) hy'_ball))).hasDerivAt
          exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y' h1.comp_ofReal
        have hzero : (fun s : ℝ => (Gy (s : ℂ)).im) =ᶠ[𝓝 y'] 0 := by
          filter_upwards [Metric.ball_mem_nhds y' (show 0 < r - |y' - y| by
            have : |y' - y| < r := abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩; linarith)] with s hs
          have hs_b : (s : ℂ) ∈ Metric.ball (y : ℂ) (ρ / 2) := by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |s - y'| < r - |y' - y| := by simpa [Real.dist_eq] using Metric.mem_ball.1 hs
            have h2 : |s - y| ≤ |s - y'| + |y' - y| := abs_sub_le s y' y
            linarith [min_le_left (ρ / 2) r₁]
          exact hreal' (s : ℂ) hs_b (by simp)
        exact (hd_real.congr_of_eventuallyEq hzero).deriv.symm.trans (by simp)
      have hy'_deriv_re : 0 < (deriv Gy (y' : ℂ)).re :=
        hr₁_sub (lt_of_lt_of_le (Metric.mem_ball.1 hy'_ball) (min_le_right _ _))
      have harg_lim : Tendsto (fun w => Complex.arg (deriv Gy w)) (𝓝[QuantumZipper.H] (y' : ℂ)) (𝓝 0) := by
        have hc_d : ContinuousAt (deriv Gy) (y' : ℂ) :=
          (hGyd.analyticAt (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball (min_le_left _ _) hy'_ball))).deriv.continuousAt
        have hc_arg : ContinuousAt Complex.arg (deriv Gy (y' : ℂ)) :=
          Complex.continuousAt_arg (Or.inl hy'_deriv_re)
        have harg0 : Complex.arg (deriv Gy (y' : ℂ)) = 0 :=
          Complex.arg_eq_zero_iff.2 ⟨hy'_deriv_re.le, hy'_deriv_im0⟩
        rw [← harg0]
        exact (hc_arg.comp hc_d).tendsto.mono_left nhdsWithin_le_nhds
      have hsum := harg_lim.add_const ((n : ℝ) * fullTurn)
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hy'_ball), self_mem_nhdsWithin]
        with w hwb hwH
      exact (hconst_d w ⟨hwb, hwH⟩).symm
    -- Extract the locally constant integer `n_of y` on the connected ray `R_ray`, and show `n_of y = 0`!
    let n_of : ℝ → ℝ := fun y =>
      if hy : y ∈ R_ray then ((hloc_ray y hy).choose_spec.choose : ℝ) * fullTurn else 0
    have hn_eq : ∀ y ∈ R_ray, Tendsto (fun w => (RLC.G8Det.Late.canonDerivLog E w).im)
        (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (n_of y)) := fun y hy => by
      simp only [n_of, dif_pos hy]
      have hspec := (hloc_ray y hy).choose_spec.choose_spec
      exact hspec.2 y ⟨by linarith [hspec.1], by linarith [hspec.1]⟩
    have hn_cont : ContinuousOn n_of R_ray := fun y hy => by
      have hspec := (hloc_ray y hy).choose_spec.choose_spec
      have hev : n_of =ᶠ[𝓝[R_ray] y] fun _ => n_of y := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by linarith [hspec.1], by linarith [hspec.1]⟩),
          self_mem_nhdsWithin] with y' hy'_ioo hy'_R
        haveI : (𝓝[QuantumZipper.H] (y' : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot y'
        have h1 := hn_eq y' hy'_R
        have h2 := hspec.2 y' hy'_ioo
        simpa only [n_of, dif_pos hy] using tendsto_nhds_unique h1 h2
      exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
    have hn_int : ∀ y ∈ R_ray, ∃ m : ℤ, n_of y = m * fullTurn := fun y hy =>
      ⟨(hloc_ray y hy).choose_spec.choose, by simp [n_of, dif_pos hy]⟩
    -- Pick a far point `y_far ∈ R_ray` where `‖canonDerivLog E w‖ < 1`, forcing `n_of y_far = 0`!
    have hnear0 : ∀ᶠ w in comap norm atTop ⊓ 𝓟 (QuantumZipper.H \ E),
        ‖RLC.G8Det.Late.canonDerivLog E w‖ < 1 :=
      (Metric.tendsto_nhds.1 hlogE.2 1 zero_lt_one).mono fun w hw => by simpa [dist_zero_right] using hw
    obtain ⟨S1, hS1, S2, hS2, hSsub⟩ := Filter.mem_inf_iff.1 hnear0
    obtain ⟨R0, hR0⟩ := (Filter.mem_comap.1 hS1).imp fun R hR => hR
    obtain ⟨R_far, hR_far⟩ := Filter.eventually_atTop.1 hR0
    -- Take `y_far := if σ = 1 then min (w₀ + δ_E) (-(max R_far 0 + 2)) else max (w₀ - δ_E) (max R_far 0 + 2)`.
    let y_far : ℝ := if σ = 1 then min (w₀ + δ_E) (-(max R_far 0 + 2))
      else max (w₀ - δ_E) (max R_far 0 + 2)
    have hy_far_R : y_far ∈ R_ray := by
      rcases hσ with rfl | rfl
      · simp only [R_ray, y_far, ↓reduceIte, one_mul, mem_setOf_eq]; exact min_le_left _ _
      · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [R_ray, y_far, if_neg hne1, mem_setOf_eq]
        have : w₀ - δ_E ≤ max (w₀ - δ_E) (max R_far 0 + 2) := le_max_left _ _
        linarith
    have hy_far_norm : R_far + 1 ≤ |y_far| := by
      rcases hσ with rfl | rfl
      · simp only [y_far, ↓reduceIte]
        have hle : min (w₀ + δ_E) (-(max R_far 0 + 2)) ≤ -(max R_far 0 + 2) := min_le_right _ _
        have hneg : min (w₀ + δ_E) (-(max R_far 0 + 2)) < 0 := by linarith [le_max_right R_far 0]
        rw [abs_of_neg hneg]; linarith [le_max_left R_far 0]
      · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [y_far, if_neg hne1]
        have hge : max R_far 0 + 2 ≤ max (w₀ - δ_E) (max R_far 0 + 2) := le_max_right _ _
        have hpos : 0 ≤ max (w₀ - δ_E) (max R_far 0 + 2) := by linarith [le_max_right R_far 0]
        rw [abs_of_nonneg hpos]; linarith [le_max_left R_far 0]
    have hn_far_zero : n_of y_far = 0 := by
      obtain ⟨ρ_f, hρ_f, hd_f⟩ := hfree_ray y_far hy_far_R
      have hle1 : |n_of y_far| ≤ 1 := by
        have hlim := (continuous_abs.tendsto _).comp (hn_eq y_far hy_far_R)
        refine le_of_tendsto hlim ?_
        haveI : (𝓝[QuantumZipper.H] (y_far : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot y_far
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (y_far : ℂ) (min ρ_f 1)),
          self_mem_nhdsWithin] with w hwb hwH
        have hw_notE : w ∉ E := Set.disjoint_left.1 hd_f (Metric.ball_subset_ball (min_le_left _ _) hwb)
        have hw_norm : R_far ≤ ‖w‖ := by
          have h1 : ‖w - (y_far : ℂ)‖ < 1 := (Metric.mem_ball.1 hwb).trans_le (min_le_right _ _)
          have h2 : |y_far| - ‖w‖ ≤ ‖w - (y_far : ℂ)‖ := by
            rw [norm_sub_rev, ← Real.norm_eq_abs, ← Complex.norm_real]
            exact norm_sub_norm_le _ _
          linarith
        have hw_S : w ∈ S1 ∩ S2 := ⟨hR_far ‖w‖ hw_norm, hS2 ⟨hwH, hw_notE⟩⟩
        exact (Complex.abs_im_le_norm _).trans (hSsub hw_S).le
      obtain ⟨m, hm⟩ := hn_int y_far hy_far_R
      rw [hm] at hle1 ⊢
      have hm0 : m = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h2 : 6 < |(m : ℝ) * fullTurn| := by
          rw [abs_mul, abs_of_pos (by unfold fullTurn; linarith)]
          unfold fullTurn; nlinarith
        linarith
      simp [hm0]
    -- Now apply to `t ∈ Ioo (x - δ_fin) (x + δ_fin)`!
    intro t ht
    have ht_ball_fin : (t : ℂ) ∈ Metric.ball (x : ℂ) δ_fin := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_ball : (t : ℂ) ∈ Metric.ball (x : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) ht_ball_fin
    have hτt_norm : ‖τ_ext (t : ℂ)‖ < δ_E := by
      have h1 := hδ₁_sub (Metric.ball_subset_ball (min_le_right _ _) ht_ball_fin)
      rwa [hτ_x, dist_zero_right] at h1
    have hτt_im : (τ_ext (t : ℂ)).im = 0 := hτ_rbc.2.2.1 (t : ℂ) ht_ball (by simp)
    let y_t : ℝ := (G_inv (aff (t : ℂ))).re
    have hyt_eq : G_inv (aff (t : ℂ)) = (y_t : ℂ) := by
      have h1 : τ_ext (t : ℂ) = G_inv (aff (t : ℂ)) - (w₀ : ℂ) := hτ_eq_Ginv (t : ℂ) ht_ball
      have him : (G_inv (aff (t : ℂ))).im = 0 := by
        have := congrArg Complex.im h1; simp [hτt_im] at this; exact this.symm
      exact Complex.ext rfl (by simp [him])
    have hyt_ray : y_t ∈ R_ray := by
      have hdiff : |y_t - w₀| < δ_E := by
        have h1 : τ_ext (t : ℂ) = ((y_t - w₀ : ℝ) : ℂ) := by
          rw [hτ_eq_Ginv (t : ℂ) ht_ball, hyt_eq]; push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs] at hτt_norm
        exact hτt_norm
      rcases hσ with rfl | rfl
      · show 1 * y_t ≤ 1 * w₀ + δ_E; linarith [(abs_lt.1 hdiff).2]
      · show (-1) * y_t ≤ (-1) * w₀ + δ_E; linarith [(abs_lt.1 hdiff).1]
    have hnt0 : n_of y_t = 0 := by
      rw [← hn_far_zero]
      exact N29_1.connected_turn_constant hR_conv.isPreconnected hn_cont hn_int hyt_ray hy_far_R
    have hlim_yt : Tendsto (fun w => -(RLC.G8Det.Late.canonDerivLog E w).im)
        (𝓝[QuantumZipper.H] (y_t : ℂ)) (𝓝 0) := by
      simpa [hnt0] using (hn_eq y_t hyt_ray).neg
    have hga_tend : Tendsto (fun z => gA (f₀ z)) (𝓝[QuantumZipper.H] (t : ℂ))
        (𝓝[QuantumZipper.H] (y_t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc_at : ContinuousAt (fun z => τ_ext z + (w₀ : ℂ)) (t : ℂ) :=
          (hτ_diff_ball.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).add continuousAt_const
        have hval : τ_ext (t : ℂ) + (w₀ : ℂ) = (y_t : ℂ) := by
          rw [hτ_eq_Ginv (t : ℂ) ht_ball, sub_add_cancel, hyt_eq]
        rw [← hval]
        refine (hc_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hzH
        simp [τ_ext, hzH, τ]
      · filter_upwards [self_mem_nhdsWithin] with z hzH
        exact hgA.1.2.mapsTo ⟨(hψ_maps (haff_H z hzH)).1, fun h => (hψ_maps (haff_H z hzH)).2 (hAB h)⟩
    exact (hlim_yt.comp hga_tend).congr' (eventually_mem_nhdsWithin.mono fun z hzH => (hθ_eq_E z hzH).symm)

/-! ### Complete `BridgeSpec` corridor `fits` and `matched` at BOTH tips simultaneously -/

/-- Combines `BridgeSpec.toCorridor_fits`, `tendsto_singleTip_mean_matched`,
`corridor_matched_of_localDisk_limits`, and `transition_realBoundaryConformal_and_zero_winding`
to prove BOTH `C.fits U` AND `C.matched k (g.steps.word k 0 0) (fun z => M_u z + c_shift)`
for every valid rational `BridgeSpec` `b`! -/
theorem bridgeCorridor_fits_and_matched {k : ℝ} {g : GatePair} {b : BridgeSpec}
    {U : Window} {M_u M_x M_y : ℂ → ℝ} {f₀ : ℂ → ℂ} {a₀ : ℂ → ℝ} {c_shift δ_col : ℝ}
    (hxy : g.x ≠ g.y) (hδ : 0 < δ_col) (hb : b.valid g.x g.y δ_col)
    (hU_green : Greenian U)
    (hf_diff : DifferentiableOn ℂ f₀ (b.outerSet g.x g.y))
    (hf_inj : InjOn f₀ (b.outerSet g.x g.y))
    (hf_maps : MapsTo f₀ (b.outerSet g.x g.y) (points U))
    (ha_lift : Lift (b.outerSet g.x g.y) f₀ a₀)
    (hf_proper : ∀ t ∈ Ioo (g.x - δ_col) (g.x + δ_col) ∪ Ioo (g.y - δ_col) (g.y + δ_col),
      ∀ K ⊆ points U, IsCompact K → ∀ᶠ z in 𝓝[H] (t : ℂ), f₀ z ∉ K)
    (hdiff_x : ∀ t ∈ Ioo (g.x - δ_col) (g.x + δ_col),
      Tendsto (fun z => M_u (f₀ z) - M_x (f₀ z)) (𝓝[H] (t : ℂ)) (𝓝 0))
    (hdiff_y : ∀ t ∈ Ioo (g.y - δ_col) (g.y + δ_col),
      Tendsto (fun z => M_u (f₀ z) - M_y (f₀ z)) (𝓝[H] (t : ℂ)) (𝓝 0))
    (hlim_x : ∀ t ∈ Ioo (g.x - δ_col) (g.x + δ_col),
      Tendsto (fun z => (M_x (f₀ z) + c_shift) - chi k * a₀ z - (g.steps.word k 0 0).mean k z)
        (𝓝[H] (t : ℂ)) (𝓝 0))
    (hlim_y : ∀ t ∈ Ioo (g.y - δ_col) (g.y + δ_col),
      Tendsto (fun z => (M_y (f₀ z) + c_shift) - chi k * a₀ z - (g.steps.word k 0 0).mean k z)
        (𝓝[H] (t : ℂ)) (𝓝 0)) :
    let C := b.toCorridor g.x g.y f₀ a₀
    C.fits U ∧ C.matched k (g.steps.word k 0 0) (fun z => M_u z + c_shift) := by
  intro C
  refine ⟨b.toCorridor_fits hxy hb hU_green hf_diff hf_inj hf_maps ha_lift hf_proper, ?_⟩
  have hcontacts_sub : C.contacts ⊆ Ioo (g.x - δ_col) (g.x + δ_col) ∪ Ioo (g.y - δ_col) (g.y + δ_col) := by
    rw [b.contacts_eq hb]
    have hδ34 := hb.2.2.1
    have hδ4c := hb.2.2.2.1
    rintro t (ht | ht)
    · exact Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact corridor_matched_of_localDisk_limits hδ hcontacts_sub hdiff_x hdiff_y hlim_x hlim_y

end IGBlueprint.Lib.N27_4