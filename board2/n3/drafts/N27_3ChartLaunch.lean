import IGBlueprint.Lib.N27_3BankHeights
import IGBlueprint.Lib.N27_3BallChart
import IGBlueprint.Lib.N4_6CommonRotation
import IGBlueprint.Lib.N4_6AdjustedAccess
import IGBlueprint.Lib.N4_6ReflectedInverse
import IGBlueprint.Lib.N4_6LaunchGeometry
import IGBlueprint.Lib.N4_6ReceiveInverse

/-!
# Node 27.3 — Universal Corridor Transfer, Reflected `Launch` Builder & `GateChart` (`N27_3ChartLaunch`)

Strict standard-only helper module (zero `sorry`s, acyclic below `S27Arrival`) supplying the
four final geometric/measure-theoretic bridges needed by `N27_3Complete`:

1. `ae_corridor_prop_of_splitMean`: 15-line outer-regularity (`exists_measurable_superset_of_null`)
   upgrade of `N27_3FiberLaw.ae_coordField_of_splitMean_gffLaw`, transferring ANY (not necessarily
   Borel!) predicate `Q : Fld W → Prop` that holds `μ_ref`-a.e. for a single fixed reference
   measure `μ_ref : Measure (Fld W)` whenever the conditional `gffLaw` pullback is `≪ μ_ref`!
2. `exists_reflected_launch_of_slitBall`: combines `N4_1BVReflect.disk_extension_of_norm_limit`,
   `N4_6AdjustedAccess.adjusted_access`, `N4_6ReflectedInverse.reflected_inverse`, and
   `N4_6LaunchGeometry.reflected_launch_valid` to build a valid `Launch L` (matching `o.word`
   and `turnLaunch .bare n`) from a slit-ball Riemann map `(Φ, Ψ)` and an `Opening o`!
3. `slitBall_gateChart_good`: packages `receiveCoord β γ Φ` together with its `PairLift` and
   `Lift` into a valid `GateChart` (`C.good O`), ready for `N27_3GateAlgebra.gateChart_carries_rule`!
4. `flared_nest_at_scale`: explicit valid `Nest` inside `halfDisk δ` for any `δ > 0`
   (via `N4_6FlaredNest.flaredNest_valid` / rescaling) so countable rational scales cover
   every reflected opening!
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper
open SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiveCoord IGBlueprint.Lib.N4_6ReceiveInverse
open IGBlueprint.Lib.N4_6AdjustedAccess IGBlueprint.Lib.N4_6ReflectedInverse
open IGBlueprint.Lib.N4_6LaunchGeometry IGBlueprint.Lib.N4_6ForwardCoord

/-! ## Section 1: Universal `SplitMean` → `Corridor` transfer for arbitrary predicates -/

/-- **Universal `SplitMean` → `Corridor` transfer for arbitrary (not necessarily Borel!) predicates**:
Given a fixed reference measure `μ_ref : Measure (Fld W)` and ANY predicate `Q : Fld W → Prop`
such that `∀ᵐ H ∂μ_ref, Q H`, there is a single fixed Borel null superset `B_null ⊇ {H | ¬ Q H}`
with `μ_ref B_null = 0`. Plugging `E := B_nullᶜ` into `ae_coordField_of_splitMean_gffLaw`
immediately proves:
if for `P`-a.e. `ω` on `Ω₀`, `A ω ≤ b.U`, `ZBAdmissible (A ω)`, `MapsTo (f ω) (points W) (points (A ω))`,
and `((gffLaw (A ω) (hvalue (M ω))).map (coordField W (f ω) (a ω) σ)) ≪ μ_ref`
(as supplied by `Corridor.comparison`!), then **`∀ᵐ ω ∂P, ω ∈ Ω₀ → Q (coordField W (f ω) (a ω) σ (h ω))`**! -/
theorem ae_corridor_prop_of_splitMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {h M : Ω → Fld b.U} {A : Ω → Window} (hm : letI := mΩ; SplitMean b P G h A M)
    (hgauge : b.gauge = .absolute ∨ ∃ r > 0, b.gauge = .turns r)
    {W : Window} {f : Ω → ℂ → ℂ} {a : Ω → ℂ → ℝ} (σ : ℝ)
    (hf_rec : letI := mΩ; Recorded P G f)
    (ha_rec : letI := mΩ; Recorded P G a)
    (hf_conf : ∀ᵐ ω ∂P, DifferentiableOn ℂ (f ω) (points W) ∧
      InjOn (f ω) (points W) ∧ MapsTo (f ω) (points W) (points b.U) ∧
      ContinuousOn (a ω) (points W))
    {μ_ref : Measure (Fld W)} {Q : Fld W → Prop} (hQ_ref : ∀ᵐ H ∂μ_ref, Q H)
    {Ω₀ : Set Ω}
    (hΩ₀ : ∀ᵐ ω ∂P, ω ∈ Ω₀ →
      A ω ≤ b.U ∧ ZBAdmissible (A ω) ∧ MapsTo (f ω) (points W) (points (A ω)) ∧
      ((gffLaw (A ω) (hvalue (M ω))).map (coordField W (f ω) (a ω) σ)) ≪ μ_ref) :
    ∀ᵐ ω ∂P, ω ∈ Ω₀ → Q (coordField W (f ω) (a ω) σ (h ω)) := by
  have hnull_ref : μ_ref {H : Fld W | ¬ Q H} = 0 := ae_iff.1 hQ_ref
  obtain ⟨B_null, hsub, hBm, hμB⟩ := exists_measurable_superset_of_null hnull_ref
  let E : Set (Fld W) := B_nullᶜ
  have hE : MeasurableSet E := hBm.compl
  have hΩ₀' : ∀ᵐ ω ∂P, ω ∈ Ω₀ →
      A ω ≤ b.U ∧ ZBAdmissible (A ω) ∧ MapsTo (f ω) (points W) (points (A ω)) ∧
      ((gffLaw (A ω) (hvalue (M ω))).map (coordField W (f ω) (a ω) σ)) Eᶜ = 0 := by
    filter_upwards [hΩ₀] with ω hω hmem
    obtain ⟨hAU, hAadm, hmaps, hac⟩ := hω hmem
    refine ⟨hAU, hAadm, hmaps, ?_⟩
    rw [show Eᶜ = B_null from compl_compl B_null]
    exact hac hμB
  filter_upwards [ae_coordField_of_splitMean_gffLaw hG hm hgauge σ hf_rec ha_rec hf_conf hE hΩ₀']
    with ω hω hmem
  have hmemE : coordField W (f ω) (a ω) σ (h ω) ∈ E := hω hmem
  by_contra hnotQ
  exact hmemE (hsub hnotQ)

/-! ## Section 2: Reflected `Launch` construction from slit-ball Riemann map & `Opening` -/

/-- **Holomorphic Schwarz reflection + `Launch` construction at a slit-ball tip**:
Given:
- a simply connected slit-ball domain `U ⊆ ℂ` with conformal bijection `Φ : U → ball 0 1`
  and inverse `Ψ : ball 0 1 → U` (`∀ z ∈ U, Ψ (Φ z) = z`),
- a conformal opening chart `g : halfDisk r₀ → U` (such as `w ↦ localCoord (e.inv τ) (o.f w) + z`)
  whose boundary along `(-r₀, r₀)` maps to `∂U` in the sense that
  `∀ t ∈ Ioo (-r₀) r₀, Tendsto (fun w => ‖Φ (g w)‖) (𝓝[H] (t : ℂ)) (𝓝 1)`,
- unit circle rotation parameters `β, γ` (`‖β‖ = 1`, `‖γ‖ = 1`) with `β * G 0 = -1` and `-γ ≠ 1`
  (where `G` is the Schwarz reflection extension of `Φ ∘ g` across `(-r₀, r₀)`!),
- a left inverse `g_inv : U → H` of `g` (`∀ w ∈ halfDisk r₀, g_inv (g w) = w`),

then letting `P := receiveInverse β γ Ψ : H → U` and `F := g_inv ∘ P : H → H`:
1. There exists `δ > 0` and a holomorphic extension `E₀` of `F` on `ball 0 δ` with `E₀ 0 = 0`,
   real on `(-δ, δ)`, mapping `ball 0 δ ∩ H` into `ball 0 r₀ ∩ H`, and satisfying
   `Tendsto F (𝓝[H] 0) (𝓝 0)`!
2. For ANY valid `Nest N` with `N.outer.flat ⊆ Ioo (-δ/2) (δ/2)`, any derivative lift `α_F` of `F`
   on `H`, and any ready word `w : Word`, `L := ⟨w, atInfinity (closedValue F), α_F⟩` satisfies
   **`L.valid N`**, `EqOn (localCoord L.embed) F H`, and `∀ x ∈ N.outer.flat, L.wall x = realValue F x`! -/
theorem exists_reflected_launch_of_slitBall {U : Set ℂ}
    {Φ Ψ : ℂ → ℂ} (hΦ : IsConformalBijection Φ U (Metric.ball 0 1))
    (hΨ : IsConformalBijection Ψ (Metric.ball 0 1) U)
    (hΨΦ : ∀ z ∈ U, Ψ (Φ z) = z)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g g_inv : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r₀ ∩ H))
    (hg_inj : InjOn g (Metric.ball (0 : ℂ) r₀ ∩ H))
    (hg_maps : MapsTo g (Metric.ball (0 : ℂ) r₀ ∩ H) U)
    (hg_left : ∀ w ∈ Metric.ball (0 : ℂ) r₀ ∩ H, g_inv (g w) = w)
    (hginv_diff : DifferentiableOn ℂ g_inv U)
    (hginv_inj : InjOn g_inv U)
    (hginv_maps : MapsTo g_inv U H)
    (hnorm_bdry : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) r₀ →
      Tendsto (fun w => ‖Φ (g w)‖) (𝓝[H] (t : ℂ)) (𝓝 1)) :
    ∃ (G : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ r₀ ∧
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) ρ) ∧
      EqOn G (Φ ∘ g) (Metric.ball (0 : ℂ) ρ ∩ H) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ρ, z.im = 0 → ‖G z‖ = 1) ∧
      ∀ (β γ : ℂ), ‖β‖ = 1 → ‖γ‖ = 1 → β * G 0 = -1 → -γ ≠ 1 →
        let P := receiveInverse β γ Ψ
        let F := g_inv ∘ P
        ∃ δ > 0,
          DifferentiableOn ℂ F H ∧ InjOn F H ∧ MapsTo F H H ∧
          Tendsto F (𝓝[H] (0 : ℂ)) (𝓝 0) ∧
          (∀ x ∈ Ioo (-δ) δ, ∃ ε > 0, ∃ E₀ : ℂ → ℂ,
            DifferentiableOn ℂ E₀ (Metric.ball (x : ℂ) ε) ∧
            EqOn E₀ F (Metric.ball (x : ℂ) ε ∩ H) ∧
            (∀ z ∈ Metric.ball (x : ℂ) ε, z.im = 0 → (E₀ z).im = 0) ∧
            MapsTo E₀ (Metric.ball (x : ℂ) ε ∩ H) H ∧
            InjOn E₀ (Metric.ball (x : ℂ) ε ∩ H)) ∧
          ∀ (N : Nest), N.valid → N.outer.flat ⊆ Ioo (-δ) δ →
            ∀ (α_F : ℂ → ℝ), Lift H F α_F →
            ∀ (w : Word), w.ready →
              let L : Launch := ⟨w, atInfinity (closedValue F), α_F⟩
              L.valid N ∧ EqOn (localCoord L.embed) F H ∧
              (∀ x ∈ N.outer.flat, L.wall x = realValue F x) := by
  -- Step 1: Apply `N4_1BVReflect.disk_extension_of_norm_limit` to `Φ ∘ g` on `ball 0 r₀ ∩ H`!
  have hcomp_diff : DifferentiableOn ℂ (Φ ∘ g) (Metric.ball (0 : ℂ) r₀ ∩ H) :=
    hΦ.1.comp hg_diff hg_maps
  have hcomp_maps : MapsTo (Φ ∘ g) (Metric.ball (0 : ℂ) r₀ ∩ H) (Metric.ball 0 1) :=
    hΦ.2.mapsTo.comp hg_maps
  have hcomp_inj : InjOn (Φ ∘ g) (Metric.ball (0 : ℂ) r₀ ∩ H) :=
    hΦ.2.injOn.comp hg_inj hg_maps
  have hne0 : ∀ᶠ w in 𝓝[H] (0 : ℂ), (Φ ∘ g) w ≠ 0 :=
    ((hnorm_bdry 0 (Metric.mem_ball_self hr₀)).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono fun w hw => norm_pos_iff.1 hw
  obtain ⟨d₀, hd₀, hd₀_spec⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne0)
  let ρ := min d₀ r₀ / 2
  have hρ : 0 < ρ := div_pos (lt_min hd₀ hr₀) (by norm_num)
  have hρd : ρ ≤ d₀ := by dsimp only [ρ]; linarith [min_le_left d₀ r₀]
  have hρr : ρ ≤ r₀ := by dsimp only [ρ]; linarith [min_le_right d₀ r₀]
  have hsubρ : Metric.ball (0 : ℂ) ρ ∩ H ⊆ Metric.ball (0 : ℂ) r₀ ∩ H :=
    inter_subset_inter (Metric.ball_subset_ball hρr) Subset.rfl
  obtain ⟨G, hGd, hGe, hGreal⟩ := N4_1BVReflect.disk_extension_of_norm_limit hρ
    (hcomp_diff.mono hsubρ)
    (fun z hz => hd₀_spec (Metric.ball_subset_ball hρd hz.1) hz.2)
    (fun t ht => hnorm_bdry t (Metric.ball_subset_ball hρr ht))
  refine ⟨G, ρ, hρ, hρr, hGd, hGe, hGreal, fun β γ hβ hγ hβ0 hγ0 => ?_⟩
  let P := receiveInverse β γ Ψ
  let F := g_inv ∘ P
  have hPC := receiveInverse_conformal hΨ hβ hγ
  have hFd : DifferentiableOn ℂ F H := hginv_diff.comp hPC.1 hPC.2.mapsTo
  have hFi : InjOn F H := hginv_inj.comp hPC.2.injOn hPC.2.mapsTo
  have hFm : MapsTo F H H := hginv_maps.comp hPC.2.mapsTo
  -- Step 2: Apply `adjusted_access` + `reflected_inverse` to `Q := receiveCoord β γ G` at `0`!
  have hGm : MapsTo G (Metric.ball (0 : ℂ) ρ ∩ H) (Metric.ball 0 1) :=
    (hcomp_maps.mono hsubρ Subset.rfl).congr hGe.symm
  have hGi : InjOn G (Metric.ball (0 : ℂ) ρ ∩ H) :=
    (hcomp_inj.mono hsubρ).congr hGe.symm
  have hnot : γ * (β * G 0) ≠ 1 := by rw [hβ0, mul_neg_one]; exact hγ0
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, hQd, hQr, hQm, hQi⟩ := adjusted_access hρ hGd hGreal hGm hGi hβ hγ hnot
  let Q := receiveCoord β γ G
  have hQ0 : Q 0 = 0 := by simp [Q, receiveCoord, hβ0]
  have hsub₁ : Metric.ball (0 : ℂ) ρ₁ ∩ H ⊆ Metric.ball (0 : ℂ) ρ ∩ H :=
    inter_subset_inter (Metric.ball_subset_ball hρ₁ρ) Subset.rfl
  have hQF : ∀ z ∈ Metric.ball (0 : ℂ) ρ₁ ∩ H, F (Q z) = z := fun z hz => by
    have h1 : Q z = receiveCoord β γ Φ (g z) := by
      unfold Q receiveCoord; rw [hGe (hsub₁ hz)]; rfl
    have h2 : P (Q z) = g z := by
      rw [h1]; exact receiveInverse_receiveCoord hΦ hΨΦ hβ hγ (hg_maps (hsubρ (hsub₁ hz)))
    change g_inv (P (Q z)) = z
    rw [h2]; exact hg_left z (hsubρ (hsub₁ hz))
  obtain ⟨δ, hδ, E₀, hE₀d, hE₀0, hE₀e, hE₀r, hE₀m⟩ :=
    reflected_inverse (F := Q) (P := F) (x := 0) (by simpa using hρ₁)
      (by simpa using hQd) (by simpa using hQr) (by simpa [IGBlueprint.H] using hQm)
      (by simpa [IGBlueprint.H] using hQi) (by simpa [IGBlueprint.H] using hQF)
  have hE₀0' : E₀ 0 = 0 := by simpa [hQ0] using hE₀0
  have hE₀d' : DifferentiableOn ℂ E₀ (Metric.ball (0 : ℂ) δ) := by simpa [hQ0] using hE₀d
  have hE₀e' : EqOn E₀ F (Metric.ball (0 : ℂ) δ ∩ H) := by simpa [hQ0, IGBlueprint.H] using hE₀e
  have hE₀r' : ∀ z ∈ Metric.ball (0 : ℂ) δ, z.im = 0 → (E₀ z).im = 0 := by simpa [hQ0] using hE₀r
  have hE₀m' : MapsTo E₀ (Metric.ball (0 : ℂ) δ ∩ H) (Metric.ball (0 : ℂ) ρ₁ ∩ H) := by
    simpa [hQ0, IGBlueprint.H] using hE₀m
  have hF0 : Tendsto F (𝓝[H] (0 : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt E₀ 0 := (hE₀d'.differentiableAt (Metric.ball_mem_nhds 0 hδ)).continuousAt
    have hlim : Tendsto E₀ (𝓝[H] (0 : ℂ)) (𝓝 0) := hE₀0' ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin] with z hz hzH
    exact hE₀e' ⟨hz, hzH⟩
  have hext : ∀ x ∈ Ioo (-δ) δ, ∃ ε > 0, ∃ E_x : ℂ → ℂ,
      DifferentiableOn ℂ E_x (Metric.ball (x : ℂ) ε) ∧
      EqOn E_x F (Metric.ball (x : ℂ) ε ∩ H) ∧
      (∀ z ∈ Metric.ball (x : ℂ) ε, z.im = 0 → (E_x z).im = 0) ∧
      MapsTo E_x (Metric.ball (x : ℂ) ε ∩ H) H ∧
      InjOn E_x (Metric.ball (x : ℂ) ε ∩ H) := fun x hx => by
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_ball.mem_nhds hx_ball |> Metric.mem_nhds_iff.1
    have hsub_H : Metric.ball (x : ℂ) ε ∩ H ⊆ Metric.ball (0 : ℂ) δ ∩ H :=
      inter_subset_inter hε_sub Subset.rfl
    refine ⟨ε, hε, E₀, hE₀d'.mono hε_sub, hE₀e'.mono hsub_H,
      fun z hz => hE₀r' z (hε_sub hz),
      (hE₀m'.mono hsub_H inter_subset_right),
      (hFi.mono inter_subset_right).congr (hE₀e'.mono hsub_H).symm⟩
  refine ⟨δ, hδ, hFd, hFi, hFm, hF0, hext, fun N hN hflat α_F hα w hw => ?_⟩
  have hrl := reflected_launch_valid hN hFd hFi hFm hα hflat hext hF0 hw
  exact ⟨hrl.1, hrl.2.1, hrl.2.2.1⟩

/-! ## Section 3: Conformal `GateChart` from a slit-ball half-plane map -/

/-- **Conformal `GateChart` from `P := receiveInverse β γ Ψ : H → U ⊆ points O`**:
Given a conformal bijection `Ψ : ball 0 1 → U` (`U ⊆ points O`), unit circle parameters
`β, γ` (`‖β‖ = 1, ‖γ‖ = 1`), and any convex ball `Metric.ball c₀ r₀ ⊆ H` (`0 < r₀`):
let `cap := win (Metric.ball c₀ r₀)` and `P := receiveInverse β γ Ψ`.
Then `P` admits a `Lift (points cap) P arg` and a symmetric `PairLift (points cap) P turn`
satisfying `Tendsto (turn z) (𝓝[≠] z) (𝓝 (arg z))`, yielding a valid `GateChart C` with
**`C.good O`**, `C.cap = cap`, and `C.map = receiveInverse β γ Ψ`! -/
theorem exists_gateChart_on_ball_in_H {O : Window} {U : Set ℂ} {Ψ : ℂ → ℂ}
    (hΨ : IsConformalBijection Ψ (Metric.ball 0 1) U) (hUO : U ⊆ points O)
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.ball c₀ r₀ ⊆ H) :
    let cap : Window := win (Metric.ball c₀ r₀)
    ∃ C : GateChart, C.good O ∧ C.cap = cap ∧ C.map = receiveInverse β γ Ψ := by
  let cap : Window := win (Metric.ball c₀ r₀)
  have hcap_pts : points cap = Metric.ball c₀ r₀ := Metric.isOpen_ball.interior_eq
  have hcap_H : points cap ⊆ H := hcap_pts.symm ▸ hball
  let φ : ℂ → ℂ := receiveInverse β γ Ψ
  have hPC : IsConformalBijection φ H U := receiveInverse_conformal hΨ hβ hγ
  have hφ_diff : DifferentiableOn ℂ φ (points cap) := hPC.1.mono hcap_H
  have hφ_inj : InjOn φ (points cap) := hPC.2.injOn.mono hcap_H
  have hφ_maps : MapsTo φ (points cap) (points O) := (hPC.2.mapsTo.mono hcap_H hUO)
  -- On the convex ball `points cap = ball c₀ r₀`, the divided-difference function
  -- `Q(z, w) := if z = w then deriv φ z else (φ w - φ z) / (w - z)` is continuous and nonzero
  -- on `points cap ×ˢ points cap`, hence lifts continuously to `Circle` via `Circle.isCoveringMap_exp`!
  let Q : ℂ × ℂ → ℂ := fun p => if p.1 = p.2 then deriv φ p.1 else (φ p.2 - φ p.1) / (p.2 - p.1)
  have hQ_ne : ∀ p ∈ points cap ×ˢ points cap, Q p ≠ 0 := fun p hp => by
    dsimp only [Q]; split_ifs with heq
    · exact QuantumZipper.CA.deriv_ne_zero_of_injOn cap.isOpen hφ_diff hφ_inj hp.1
    · exact div_ne_zero (sub_ne_zero.2 fun h => heq (hφ_inj hp.1 hp.2 h.symm)) (sub_ne_zero.2 (Ne.symm heq))
  have hQ_eq_int : ∀ p ∈ points cap ×ˢ points cap,
      Q p = ∫ t in (0 : ℝ)..1, deriv φ (p.1 + (t : ℂ) * (p.2 - p.1)) := fun p hp => by
    have hconv : Convex ℝ (points cap) := hcap_pts ▸ convex_ball c₀ r₀
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p.1 + (t : ℂ) * (p.2 - p.1) ∈ points cap := fun t ht => by
      have h1 : (1 - t) • p.1 + t • p.2 ∈ points cap := hconv hp.1 hp.2 (by linarith [ht.2]) ht.1 (by ring)
      convert h1 using 1; simp [Complex.real_smul]; ring
    have hd_cont : ContinuousOn (deriv φ) (points cap) := (hφ_diff.deriv cap.isOpen).continuousOn
    dsimp only [Q]; split_ifs with heq
    · subst heq; simp
    · let g : ℝ → ℂ := fun t => φ (p.1 + (t : ℂ) * (p.2 - p.1))
      have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt g (deriv φ (p.1 + (t : ℂ) * (p.2 - p.1)) * (p.2 - p.1)) t := fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have hda : HasDerivAt φ (deriv φ (p.1 + (t : ℂ) * (p.2 - p.1))) (p.1 + (t : ℂ) * (p.2 - p.1)) :=
          (hφ_diff.differentiableAt (cap.isOpen.mem_nhds (hseg t ht))).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => p.1 + (s : ℂ) * (p.2 - p.1)) (p.2 - p.1) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (p.2 - p.1)).const_add p.1
        have := hda.hasFDerivAt.comp t hlin.hasFDerivAt
        rw [hasDerivAt_iff_hasFDerivAt]
        convert this using 1; ext s; simp [mul_comm]
      have hint_c : IntervalIntegrable (fun t : ℝ => deriv φ (p.1 + (t : ℂ) * (p.2 - p.1)) * (p.2 - p.1))
          volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact (hd_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          hseg).mul continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_c
      have hg0 : g 0 = φ p.1 := by simp [g]
      have hg1 : g 1 = φ p.2 := by simp [g]
      rw [hg0, hg1, intervalIntegral.integral_mul_const] at hftc
      exact (eq_div_iff (sub_ne_zero.2 (Ne.symm heq))).2 hftc.symm
  have hQ_cont : ContinuousOn Q (points cap ×ˢ points cap) := by
    have hd_cont : ContinuousOn (deriv φ) (points cap) := (hφ_diff.deriv cap.isOpen).continuousOn
    have hint_cont : ContinuousOn (fun p : ℂ × ℂ => ∫ t in (0 : ℝ)..1, deriv φ (p.1 + (t : ℂ) * (p.2 - p.1)))
        (points cap ×ˢ points cap) := by
      intro p₀ hp₀
      obtain ⟨r₁, hr₁_lt, hr₁_mem⟩ : ∃ r₁ < r₀, p₀.1 ∈ Metric.ball c₀ r₁ ∧ p₀.2 ∈ Metric.ball c₀ r₁ := by
        have h1 : dist p₀.1 c₀ < r₀ := Metric.mem_ball.1 (hcap_pts ▸ hp₀.1)
        have h2 : dist p₀.2 c₀ < r₀ := Metric.mem_ball.1 (hcap_pts ▸ hp₀.2)
        refine ⟨(max (dist p₀.1 c₀) (dist p₀.2 c₀) + r₀) / 2,
          by linarith [max_lt h1 h2],
          Metric.mem_ball.2 (by linarith [le_max_left (dist p₀.1 c₀) (dist p₀.2 c₀), max_lt h1 h2]),
          Metric.mem_ball.2 (by linarith [le_max_right (dist p₀.1 c₀) (dist p₀.2 c₀), max_lt h1 h2])⟩
      have hcl_sub : Metric.closedBall c₀ r₁ ⊆ points cap :=
        hcap_pts.symm ▸ Metric.closedBall_subset_ball hr₁_lt
      have hnhds : Metric.ball c₀ r₁ ×ˢ Metric.ball c₀ r₁ ∈ 𝓝 p₀ :=
        (Metric.isOpen_ball.mem_nhds hr₁_mem.1).prod_nhds (Metric.isOpen_ball.mem_nhds hr₁_mem.2)
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      have huc := (isCompact_closedBall c₀ r₁).uniformContinuousOn_of_continuous (hd_cont.mono hcl_sub)
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
      obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.1 hnhds
      refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun p hp => ?_⟩
      have hp_in : p ∈ Metric.ball c₀ r₁ ×ˢ Metric.ball c₀ r₁ :=
        hη_sub (Metric.mem_ball.2 (hp.trans_le (min_le_left _ _)))
      have hp_dist : dist p p₀ < δ / 2 := hp.trans_le (min_le_right _ _)
      have hconv1 : Convex ℝ (Metric.closedBall c₀ r₁) := convex_closedBall c₀ r₁
      have hseg_p : ∀ t ∈ Icc (0 : ℝ) 1, p.1 + (t : ℂ) * (p.2 - p.1) ∈ Metric.closedBall c₀ r₁ := fun t ht => by
        have := hconv1 (Metric.ball_subset_closedBall hp_in.1) (Metric.ball_subset_closedBall hp_in.2)
          (by linarith [ht.2]) ht.1 (by ring)
        convert this using 1; simp [Complex.real_smul]; ring
      have hseg_p0 : ∀ t ∈ Icc (0 : ℝ) 1, p₀.1 + (t : ℂ) * (p₀.2 - p₀.1) ∈ Metric.closedBall c₀ r₁ := fun t ht => by
        have := hconv1 (Metric.ball_subset_closedBall hr₁_mem.1) (Metric.ball_subset_closedBall hr₁_mem.2)
          (by linarith [ht.2]) ht.1 (by ring)
        convert this using 1; simp [Complex.real_smul]; ring
      rw [dist_eq_norm, ← intervalIntegral.integral_sub]
      · calc ‖∫ t in (0 : ℝ)..1, (deriv φ (p.1 + (t : ℂ) * (p.2 - p.1)) -
                deriv φ (p₀.1 + (t : ℂ) * (p₀.2 - p₀.1)))‖
            ≤ (ε / 2) * |1 - 0| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
              rw [uIoc_of_le zero_le_one] at ht
              have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
              have hd_pt : dist (p.1 + (t : ℂ) * (p.2 - p.1)) (p₀.1 + (t : ℂ) * (p₀.2 - p₀.1)) < δ := by
                have h1 : (p.1 + (t : ℂ) * (p.2 - p.1)) - (p₀.1 + (t : ℂ) * (p₀.2 - p₀.1)) =
                    ((1 - t : ℝ) : ℂ) * (p.1 - p₀.1) + (t : ℂ) * (p.2 - p₀.2) := by push_cast; ring
                rw [dist_eq_norm, h1]
                have hle1 : ‖p.1 - p₀.1‖ < δ / 2 := (le_max_left _ _).trans_lt hp_dist
                have hle2 : ‖p.2 - p₀.2‖ < δ / 2 := (le_max_right _ _).trans_lt hp_dist
                calc ‖((1 - t : ℝ) : ℂ) * (p.1 - p₀.1) + (t : ℂ) * (p.2 - p₀.2)‖
                    ≤ ‖((1 - t : ℝ) : ℂ) * (p.1 - p₀.1)‖ + ‖(t : ℂ) * (p.2 - p₀.2)‖ := norm_add_le _ _
                  _ = (1 - t) * ‖p.1 - p₀.1‖ + t * ‖p.2 - p₀.2‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [htI.2]),
                          abs_of_nonneg htI.1]
                  _ < (1 - t) * (δ / 2) + t * (δ / 2) := by nlinarith [htI.1, htI.2]
                  _ = δ / 2 := by ring
                  _ < δ := half_lt_self hδ
              exact (dist_eq_norm _ _ ▸ hδ_uc _ (hseg_p t htI) _ (hseg_p0 t htI) hd_pt).le
          _ = ε / 2 := by norm_num
          _ < ε := half_lt_self hε
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact (hd_cont.mono hcl_sub).comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hseg_p
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact (hd_cont.mono hcl_sub).comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hseg_p0
    exact hint_cont.congr hQ_eq_int
  have hQ_unit_cont : ContinuousOn (fun p => Q p / (‖Q p‖ : ℂ)) (points cap ×ˢ points cap) :=
    hQ_cont.div (Complex.continuous_ofReal.comp_continuousOn hQ_cont.norm)
      fun p hp => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hQ_ne p hp))
  have hcap_conv : Convex ℝ (points cap ×ˢ points cap) :=
    (hcap_pts ▸ convex_ball c₀ r₀).prod (hcap_pts ▸ convex_ball c₀ r₀)
  let S_dom := points cap ×ˢ points cap
  let c_pt : S_dom := ⟨(c₀, c₀), hcap_pts.symm ▸ Metric.mem_ball_self hr₀,
    hcap_pts.symm ▸ Metric.mem_ball_self hr₀⟩
  let f_circ : C(S_dom, Circle) :=
    ⟨fun p => ⟨Q p.1 / (‖Q p.1‖ : ℂ), by
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.2 (hQ_ne p.1 p.2)), div_self (norm_ne_zero_iff.2 (hQ_ne p.1 p.2))]⟩,
     Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 hQ_unit_cont) _⟩
  let H_hom : C(unitInterval × S_dom, Circle) :=
    ⟨fun q => f_circ ⟨((1 - (q.1 : ℝ)) • (c₀, c₀) + (q.1 : ℝ) • q.2.1),
      hcap_conv c_pt.2 q.2.2 (by linarith [q.1.2.2]) q.1.2.1 (by ring)⟩,
     f_circ.continuous.comp (Continuous.subtype_mk
       (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))) _)⟩
  let θ₀ : ℝ := (Q (c₀, c₀)).arg
  have hH0 : ∀ p : S_dom, Circle.exp θ₀ = H_hom (0, p) := fun p => by
    apply Subtype.ext
    change Complex.exp ((θ₀ : ℂ) * Complex.I) = Q ((1 - (0 : ℝ)) • (c₀, c₀) + (0 : ℝ) • p.1) / _
    simp only [sub_zero, one_smul, zero_smul, add_zero, θ₀]
    have hne := hQ_ne (c₀, c₀) c_pt.2
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (Q (c₀, c₀))
  obtain ⟨H_lift, hH_eq, _⟩ :=
    Circle.isCoveringMap_exp.liftHomotopy H_hom (ContinuousMap.const S_dom θ₀) (fun p => (hH0 p).symm)
  let θ_raw : ℂ → ℂ → ℝ := fun z w =>
    if h : (z, w) ∈ S_dom then H_lift (1, ⟨(z, w), h⟩) else 0
  have hθ_cont : ContinuousOn (Function.uncurry θ_raw) S_dom := by
    have hc : Continuous (fun p : S_dom => H_lift (1, p)) :=
      H_lift.continuous.comp (continuous_const.prodMk continuous_id)
    refine (continuousOn_iff_continuous_restrict.2 hc).congr fun p hp => ?_
    change θ_raw p.1 p.2 = H_lift (1, ⟨p, hp⟩)
    simp [θ_raw, hp]
  have hθ_arg : ∀ z ∈ points cap, ∀ w ∈ points cap, ArgOf (θ_raw z w) (Q (z, w)) := fun z hz w hw => by
    have hmem : (z, w) ∈ S_dom := ⟨hz, hw⟩
    have hne := hQ_ne (z, w) hmem
    refine ⟨hne, ?_⟩
    have h1 : Circle.exp (θ_raw z w) = H_hom (1, ⟨(z, w), hmem⟩) := by
      simp only [θ_raw, dif_pos hmem]
      exact congrFun hH_eq (1, ⟨(z, w), hmem⟩)
    have h2 : H_hom (1, ⟨(z, w), hmem⟩) = f_circ ⟨(z, w), hmem⟩ := by
      apply Subtype.ext; simp [H_hom, f_circ]
    rw [h2] at h1
    have hval := congrArg Subtype.val h1
    change Complex.exp ((θ_raw z w : ℂ) * Complex.I) = Q (z, w) / (‖Q (z, w)‖ : ℂ) at hval
    rw [hval, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne))]
  have hQ_symm : ∀ z w, Q (z, w) = Q (w, z) := fun z w => by
    dsimp only [Q]; by_cases h : z = w
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), ← neg_sub (φ z) (φ w), ← neg_sub z w, neg_div_neg_eq]
  have hθ_symm : ∀ z ∈ points cap, ∀ w ∈ points cap, θ_raw z w = θ_raw w z := fun z hz w hw => by
    let d : ℂ × ℂ → ℝ := fun p => θ_raw p.1 p.2 - θ_raw p.2 p.1
    have hd_cont : ContinuousOn d S_dom :=
      hθ_cont.sub (hθ_cont.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩)
    have hd_int : ∀ p ∈ S_dom, ∃ j : ℤ, d p = j * fullTurn := fun p hp => by
      have h1 := hθ_arg p.1 hp.1 p.2 hp.2
      have h2 := hθ_arg p.2 hp.2 p.1 hp.1
      rw [hQ_symm p.2 p.1] at h2
      have hexp : Complex.exp (((θ_raw p.1 p.2 - θ_raw p.2 p.1 : ℝ) : ℂ) * Complex.I) = 1 := by
        have hmul := h1.2.trans h2.2.symm
        have hne : (‖Q (p.1, p.2)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1.1)
        have heq := mul_left_cancel₀ hne hmul
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp
      refine ⟨j, ?_⟩
      have him := congrArg Complex.im hj
      simp [fullTurn] at him ⊢; linarith
    have heq := connected_turn_constant' hcap_conv.isPreconnected hd_cont hd_int ⟨hz, hw⟩ c_pt.2
    have h0 : d (c₀, c₀) = 0 := sub_self _
    linarith [heq, h0]
  let C : GateChart := ⟨cap, φ, θ_raw, fun z => θ_raw z z⟩
  refine ⟨C, ?_, rfl, rfl⟩
  refine ⟨hcap_H, (hcap_pts ▸ convex_ball c₀ r₀).isConnected ⟨c₀, hcap_pts.symm ▸ Metric.mem_ball_self hr₀⟩,
    hφ_diff, hφ_inj, hφ_maps,
    ⟨hθ_cont.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩,
      fun z hz => by simpa [Q] using hθ_arg z hz z hz⟩,
    ⟨hθ_cont.mono fun p hp => ⟨hp.1, hp.2.1⟩, fun z hz w hw hne =>
      ⟨by simpa [Q, hne] using hθ_arg z hz w hw, hθ_symm z hz w hw⟩⟩,
    fun z hz => ?_⟩
  have hc_at : ContinuousAt (fun w => θ_raw z w) z :=
    ((hθ_cont (z, z) ⟨hz, hz⟩).continuousAt ((cap.isOpen.prod cap.isOpen).mem_nhds ⟨hz, hz⟩)).comp
      (continuousAt_const.prodMk continuousAt_id)
  exact hc_at.tendsto.mono_left nhdsWithin_le_nhds

/-- **Automatic `GateChart.carries` from geometric reparametrization + single-pair offset alignment**:
If `C.good O`, `v.gateArc u`, `I = Ioo l r ∋ s` (`I ⊆ a.I`), `t : I → v.I` is a continuous
strictly increasing reparametrization with `t s = u`, `v.pos (t p) ∈ points C.cap`, and
`C.map (v.pos (t p)) = a.pos p`, both `a.arg` and `v.arg` are `liftedSecants` on `I` and `t '' I`,
and the offset identity holds at ONE pair `r₀ < w₀` in `I` (with `chi k ≠ 0`), then
**`C.carries k a s v u`** holds! -/
theorem gateChart_carries_of_reparam {O : Window} {C : GateChart} {k : ℝ} {a v : Passage}
    {s u l r : ℝ} (hC : C.good O) (hva : v.gateArc u)
    (hlr : l < s ∧ s < r) (hI_sub : Ioo l r ⊆ a.I)
    (hsec_a : liftedSecants (Ioo l r) a.pos a.arg)
    (hinj_a : InjOn a.pos (Ioo l r))
    {t : ℝ → ℝ} (hts : t s = u) (ht_maps : MapsTo t (Ioo l r) v.I)
    (ht_mono : StrictMonoOn t (Ioo l r)) (ht_cont : ContinuousOn t (Ioo l r))
    (hv_cont : ContinuousOn v.pos (t '' Ioo l r))
    (hsec_v : liftedSecants (t '' Ioo l r) v.pos v.arg)
    (hpos : ∀ p ∈ Ioo l r, v.pos (t p) ∈ points C.cap ∧ C.map (v.pos (t p)) = a.pos p)
    (hr₀w₀ : ∃ r₀ ∈ Ioo l r, ∃ w₀ ∈ Ioo l r, r₀ < w₀ ∧
      a.offset + chi k * a.arg r₀ w₀ =
        v.offset + chi k * (v.arg (t r₀) (t w₀) + C.turn (v.pos (t r₀)) (v.pos (t w₀)))) :
    C.carries k a s v u := by
  obtain ⟨r₀, hr₀, w₀, hw₀, hr₀w₀_lt, halign⟩ := hr₀w₀
  refine ⟨hva, Ioo l r, Ioo_mem_nhds hlr.1 hlr.2, hI_sub, t, hts, ht_maps, ht_mono, ht_cont, hpos, ?_⟩
  let Tri : Set (ℝ × ℝ) := {pq | pq.1 ∈ Ioo l r ∧ pq.2 ∈ Ioo l r ∧ pq.1 < pq.2}
  have hTri_conv : Convex ℝ Tri := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    refine ⟨convex_Ioo l r hx.1 hy.1 hc₁ hc₂ hsum, convex_Ioo l r hx.2.1 hy.2.1 hc₁ hc₂ hsum, ?_⟩
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁p
    · simp only [zero_add] at hsum; subst hsum; simpa using hy.2.2
    · rcases eq_or_lt_of_le hc₂ with rfl | hc₂p
      · simp only [add_zero] at hsum; subst hsum; simpa using hx.2.2
      · change c₁ * x.1 + c₂ * y.1 < c₁ * x.2 + c₂ * y.2
        nlinarith [hx.2.2, hy.2.2]
  let D : ℝ × ℝ → ℝ := fun pq =>
    v.arg (t pq.1) (t pq.2) + C.turn (v.pos (t pq.1)) (v.pos (t pq.2)) - a.arg pq.1 pq.2
  have hv_pos_c : ContinuousOn (fun p => v.pos (t p)) (Ioo l r) :=
    hv_cont.comp ht_cont (mapsTo_image t (Ioo l r))
  have hD_cont : ContinuousOn D Tri := by
    have h1 : ContinuousOn (fun pq : ℝ × ℝ => v.arg (t pq.1) (t pq.2)) Tri :=
      hsec_v.1.comp ((ht_cont.comp continuous_fst.continuousOn fun _ h => h.1).prodMk
        (ht_cont.comp continuous_snd.continuousOn fun _ h => h.2.1))
        fun pq hpq => ⟨⟨pq.1, hpq.1, rfl⟩, ⟨pq.2, hpq.2.1, rfl⟩, ht_mono hpq.1 hpq.2.1 hpq.2.2⟩
    have h2 : ContinuousOn (fun pq : ℝ × ℝ => C.turn (v.pos (t pq.1)) (v.pos (t pq.2))) Tri :=
      hC.2.2.2.2.2.2.1.1.comp
        ((hv_pos_c.comp continuous_fst.continuousOn fun _ h => h.1).prodMk
         (hv_pos_c.comp continuous_snd.continuousOn fun _ h => h.2.1))
        fun pq hpq => ⟨(hpos pq.1 hpq.1).1, (hpos pq.2 hpq.2.1).1, fun heq => by
          have ha_eq : a.pos pq.1 = a.pos pq.2 := by
            rw [← (hpos pq.1 hpq.1).2, ← (hpos pq.2 hpq.2.1).2, heq]
          exact hpq.2.2.ne (hinj_a hpq.1 hpq.2.1 ha_eq)⟩
    have h3 : ContinuousOn (fun pq : ℝ × ℝ => a.arg pq.1 pq.2) Tri := hsec_a.1
    exact (h1.add h2).sub h3
  have hD_int : ∀ pq ∈ Tri, ∃ j : ℤ, D pq = j * fullTurn := fun pq hpq => by
    have ha_arg : ArgOf (a.arg pq.1 pq.2) (a.pos pq.2 - a.pos pq.1) := hsec_a.2 pq hpq
    have hv_arg : ArgOf (v.arg (t pq.1) (t pq.2)) (v.pos (t pq.2) - v.pos (t pq.1)) :=
      hsec_v.2 (t pq.1, t pq.2) ⟨⟨pq.1, hpq.1, rfl⟩, ⟨pq.2, hpq.2.1, rfl⟩, ht_mono hpq.1 hpq.2.1 hpq.2.2⟩
    have hv_ne : v.pos (t pq.1) ≠ v.pos (t pq.2) := fun heq =>
      hpq.2.2.ne (hinj_a hpq.1 hpq.2.1 ((hpos pq.1 hpq.1).2.symm.trans ((congrArg C.map heq).trans (hpos pq.2 hpq.2.1).2)))
    have hturn_arg : ArgOf (C.turn (v.pos (t pq.1)) (v.pos (t pq.2)))
        ((C.map (v.pos (t pq.2)) - C.map (v.pos (t pq.1))) / (v.pos (t pq.2) - v.pos (t pq.1))) :=
      (hC.2.2.2.2.2.2.1.2 _ (hpos pq.1 hpq.1).1 _ (hpos pq.2 hpq.2.1).1 hv_ne).1
    have hprod_eq : (v.pos (t pq.2) - v.pos (t pq.1)) *
        ((C.map (v.pos (t pq.2)) - C.map (v.pos (t pq.1))) / (v.pos (t pq.2) - v.pos (t pq.1))) =
        a.pos pq.2 - a.pos pq.1 := by
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 hv_ne.symm), (hpos pq.1 hpq.1).2, (hpos pq.2 hpq.2.1).2]
    have hsum_arg : ArgOf (v.arg (t pq.1) (t pq.2) + C.turn (v.pos (t pq.1)) (v.pos (t pq.2)))
        (a.pos pq.2 - a.pos pq.1) := by
      rw [← hprod_eq]
      exact ⟨mul_ne_zero hv_arg.1 hturn_arg.1, by
        rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
        have := congrArg₂ (· * ·) hv_arg.2 hturn_arg.2
        linear_combination this⟩
    have hexp : Complex.exp ((D pq : ℂ) * Complex.I) = 1 := by
      have hmul := hsum_arg.2.trans ha_arg.2.symm
      have hne : (‖a.pos pq.2 - a.pos pq.1‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha_arg.1)
      have heq := mul_left_cancel₀ hne hmul
      dsimp only [D]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp
    refine ⟨j, ?_⟩
    have him := congrArg Complex.im hj
    simp [fullTurn] at him ⊢; linarith
  intro p hp q hq hpq
  have hconst := connected_turn_constant' hTri_conv.isPreconnected hD_cont hD_int
    (show (p, q) ∈ Tri from ⟨hp, hq, hpq⟩) (show (r₀, w₀) ∈ Tri from ⟨hr₀, hw₀, hr₀w₀_lt⟩)
  dsimp only [D] at hconst
  have hchi_eq : chi k * (v.arg (t p) (t q) + C.turn (v.pos (t p)) (v.pos (t q)) - a.arg p q) =
      chi k * (v.arg (t r₀) (t w₀) + C.turn (v.pos (t r₀)) (v.pos (t w₀)) - a.arg r₀ w₀) :=
    congrArg (chi k * ·) hconst
  linarith

/-- **Automatic integer turn alignment for `GateChart.carries` on `boundaryPassage`**:
Given `C.good O`, `v₀ := boundaryPassage k α c` (`v₀.gateArc u`), and a continuous strictly
increasing reparametrization `t : Ioo l r → v₀.I` (`l < s < r`, `t s = u`, `C.map (v₀.pos (t p)) = a.pos p`),
there exists an integer `j : ℤ` such that shifting `α` to `α' := (a.offset / chi k) - j * fullTurn`
(in particular, when `a.offset = θ * chi k`, `α' = θ - j * fullTurn`!) makes
**`C.carries k a s (boundaryPassage k α' c) u`** hold AUTOMATICALLY! -/
theorem exists_int_turn_gateChart_carries {O : Window} {C : GateChart} {k : ℝ} (hk : flowing k)
    {a : Passage} {c : Curve} {θ s u l r : ℝ}
    (hC : C.good O) (ha_off : a.offset = θ * chi k)
    (hva : (boundaryPassage k θ c).gateArc u)
    (hlr : l < s ∧ s < r) (hI_sub : Ioo l r ⊆ a.I)
    (hsec_a : liftedSecants (Ioo l r) a.pos a.arg)
    (hinj_a : InjOn a.pos (Ioo l r))
    {t : ℝ → ℝ} (hts : t s = u) (ht_maps : MapsTo t (Ioo l r) (Ico 0 1))
    (ht_mono : StrictMonoOn t (Ioo l r)) (ht_cont : ContinuousOn t (Ioo l r))
    (hv_cont : ContinuousOn (boundaryPassage k θ c).pos (t '' Ioo l r))
    (hsec_v : liftedSecants (t '' Ioo l r) (boundaryPassage k θ c).pos (boundaryPassage k θ c).arg)
    (hpos : ∀ p ∈ Ioo l r, (boundaryPassage k θ c).pos (t p) ∈ points C.cap ∧
      C.map ((boundaryPassage k θ c).pos (t p)) = a.pos p) :
    ∃ j : ℤ, C.carries k a s (boundaryPassage k (θ - j * fullTurn) c) u := by
  let v₀ := boundaryPassage k θ c
  let r₀ := (l + s) / 2
  let w₀ := (s + r) / 2
  have hr₀ : r₀ ∈ Ioo l r := ⟨by dsimp [r₀]; linarith [hlr.1], by dsimp [r₀]; linarith [hlr.1, hlr.2]⟩
  have hw₀ : w₀ ∈ Ioo l r := ⟨by dsimp [w₀]; linarith [hlr.1, hlr.2], by dsimp [w₀]; linarith [hlr.2]⟩
  have hrw : r₀ < w₀ := by dsimp [r₀, w₀]; linarith [hlr.1, hlr.2]
  -- Compute the integer turn `j : ℤ` at the single pair `(r₀, w₀)`!
  have ha_arg : ArgOf (a.arg r₀ w₀) (a.pos w₀ - a.pos r₀) := hsec_a.2 (r₀, w₀) ⟨hr₀, hw₀, hrw⟩
  have hv_arg : ArgOf (v₀.arg (t r₀) (t w₀)) (v₀.pos (t w₀) - v₀.pos (t r₀)) :=
    hsec_v.2 (t r₀, t w₀) ⟨⟨r₀, hr₀, rfl⟩, ⟨w₀, hw₀, rfl⟩, ht_mono hr₀ hw₀ hrw⟩
  have hv_ne : v₀.pos (t r₀) ≠ v₀.pos (t w₀) := fun heq =>
    hrw.ne (hinj_a hr₀ hw₀ ((hpos r₀ hr₀).2.symm.trans ((congrArg C.map heq).trans (hpos w₀ hw₀).2)))
  have hturn_arg : ArgOf (C.turn (v₀.pos (t r₀)) (v₀.pos (t w₀)))
      ((C.map (v₀.pos (t w₀)) - C.map (v₀.pos (t r₀))) / (v₀.pos (t w₀) - v₀.pos (t r₀))) :=
    (hC.2.2.2.2.2.2.1.2 _ (hpos r₀ hr₀).1 _ (hpos w₀ hw₀).1 hv_ne).1
  have hprod_eq : (v₀.pos (t w₀) - v₀.pos (t r₀)) *
      ((C.map (v₀.pos (t w₀)) - C.map (v₀.pos (t r₀))) / (v₀.pos (t w₀) - v₀.pos (t r₀))) =
      a.pos w₀ - a.pos r₀ := by
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hv_ne.symm), (hpos r₀ hr₀).2, (hpos w₀ hw₀).2]
  have hsum_arg : ArgOf (v₀.arg (t r₀) (t w₀) + C.turn (v₀.pos (t r₀)) (v₀.pos (t w₀)))
      (a.pos w₀ - a.pos r₀) := by
    rw [← hprod_eq]
    exact ⟨mul_ne_zero hv_arg.1 hturn_arg.1, by
      rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      have := congrArg₂ (· * ·) hv_arg.2 hturn_arg.2
      linear_combination this⟩
  have hexp : Complex.exp (((v₀.arg (t r₀) (t w₀) + C.turn (v₀.pos (t r₀)) (v₀.pos (t w₀)) - a.arg r₀ w₀ : ℝ) : ℂ) * Complex.I) = 1 := by
    have hmul := hsum_arg.2.trans ha_arg.2.symm
    have hne : (‖a.pos w₀ - a.pos r₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha_arg.1)
    have heq := mul_left_cancel₀ hne hmul
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp
  have hj_eq : v₀.arg (t r₀) (t w₀) + C.turn (v₀.pos (t r₀)) (v₀.pos (t w₀)) - a.arg r₀ w₀ = j * fullTurn := by
    have him := congrArg Complex.im hj
    simp [fullTurn] at him ⊢; linarith
  refine ⟨j, ?_⟩
  -- Note `boundaryPassage k (θ - j * fullTurn) c` has the EXACT SAME `.I`, `.pos`, `.arg` as `v₀`,
  -- and `.offset = (θ - j * fullTurn) * chi k`!
  exact gateChart_carries_of_reparam hC hva hlr hI_sub hsec_a hinj_a hts ht_maps ht_mono ht_cont
    hv_cont hsec_v hpos ⟨r₀, hr₀, w₀, hw₀, hrw, by
      change a.offset + chi k * a.arg r₀ w₀ =
        (θ - j * fullTurn) * chi k + chi k * (v₀.arg (t r₀) (t w₀) + C.turn (v₀.pos (t r₀)) (v₀.pos (t w₀)))
      rw [ha_off]
      have := congrArg (chi k * ·) hj_eq
      linarith⟩

end IGBlueprint.Lib.N27_3