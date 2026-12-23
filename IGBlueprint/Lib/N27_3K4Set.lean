import IGBlueprint.Lib.N27_3K4Tip
import IGBlueprint.Lib.N27_3K4Sec
import IGBlueprint.Lib.N22_1FinCongr

/-!
# Node 27.3, piece K4: the tip chart of an anchored gate chart

`exists_setup`: a gate chart which is anchored at the tip of the past of a ray at the root `x` is, after the
translation of `x` to the origin, a tip chart, and its argument is `aC` up to one number `m` of turns.
`Setup.heights`: the mean of the field off the past, read in the chart, has the heights of a flow line with
the offset `-θ χ + m` periods. `Setup.value`: the chart takes the value of the tip at the root.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3K4

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N27_3Fin (Tip Anchored hul bank tipOf ownMean heights Rcd)

/-- The gate chart read as a tip chart. -/
structure Setup (e : PlaneRay) (s₀ : ℝ) (z : ℂ) (C : GateChart) (x : ℝ) (G k₀ : ℂ → ℂ) (δ : ℝ)
    (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (m : ℤ) : Prop where
  tip : Tip (e.trace s₀) (op (-e.U s₀)) G k₀ δ
  logs : Logs (op (-e.U s₀)) G k₀ δ ℓ₁ ℓ₂ ℓ₃
  eq : ∀ u ∈ H, phys (e.trace s₀) (op (-e.U s₀)) (G u) = C.map (u + x) - z
  arg : ∀ u ∈ H, aC (e.trace s₀) ℓ₁ ℓ₂ ℓ₃ u = C.arg (u + x) + m * fullTurn

theorem add_mem {u : ℂ} (x : ℝ) : u + x ∈ H ↔ u ∈ H := by simp [mem_H]

theorem sub_mem {u : ℂ} (x : ℝ) : u - x ∈ H ↔ u ∈ H := by simp [mem_H]

theorem trace_abs (e : PlaneRay) (s : ℝ) : (e.absolute s).trace s = e.trace s :=
  ((N22_1Fin.SamePast.absolute e s).trace le_rfl).symm

theorem mem_hul {e : PlaneRay} {s : ℝ} {z w : ℂ} : w ∈ hul z (s, e.absolute s) ↔ w - z ∈ e.trace s := by
  unfold hul
  rw [show ((s, e.absolute s) : Rcd).2.trace ((s, e.absolute s) : Rcd).1 = e.trace s from trace_abs e s]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · exact fun h => ⟨_, h, sub_add_cancel _ _⟩

theorem exists_setup {e : PlaneRay} {T s₀ : ℝ} (hg : e.geometricTo T) (hs : s₀ ≤ T) {z : ℂ} {C : GateChart}
    (dC : DifferentiableOn ℂ C.map H) (iC : InjOn C.map H)
    (hoff : MapsTo C.map H (hul z (s₀, e.absolute s₀))ᶜ) {x : ℝ}
    (hA : Anchored C.map z (s₀, e.absolute s₀) x) (hL : Lift H C.map C.arg) :
    ∃ (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (m : ℤ), Setup e s₀ z C x G k₀ δ ℓ₁ ℓ₂ ℓ₃ m := by
  obtain ⟨κ, δ₀, hδ₀, hκ, hκx, heq⟩ := hA
  have hb : ∀ u ∈ ball (0 : ℂ) δ₀, u + x ∈ ball (x : ℂ) δ₀ := fun u hu => by
    rw [mem_ball_zero_iff] at hu; rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hu
  have ha : Continuous fun u : ℂ => u + x := by fun_prop
  have hU : (e.absolute s₀).U s₀ = e.U s₀ := by show e.U (min s₀ s₀) = _; rw [min_self]
  obtain ⟨G, k₀, δ, hC, hG⟩ := exists_tip hg hs (Φ := fun u => C.map (u + x) - z)
    ((dC.comp (by fun_prop) fun u hu => (add_mem x).2 hu).sub_const z)
    (fun u hu w hw h => add_right_cancel (iC ((add_mem x).2 hu) ((add_mem x).2 hw) (sub_left_injective h)))
    (fun u hu h => hoff ((add_mem x).2 hu) (mem_hul.2 h)) (κ := fun u => κ (u + x)) hδ₀
    (hκ.diff.continuousOn.comp ha.continuousOn hb)
    (fun u hu => hκ.up _ (hb u hu.2) ((add_mem x).2 hu.1))
    (fun t ht => hκ.real _ (hb _ ht) (by simp)) (by rw [zero_add]; exact hκx) (fun u hu => by
      have h1 := heq ⟨(add_mem x).2 hu.1, hb u hu.2⟩
      show C.map (u + x) - z = _
      rw [h1]
      show F ((e.absolute s₀).trace s₀) (E (κ (u + x) - ((e.absolute s₀).U s₀ : ℂ))) + z - z = _
      rw [trace_abs, hU, add_sub_cancel_right])
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, L⟩ := hC.logs
  have hlift := hC.aC_lift L
  have hder : ∀ u ∈ H, deriv (fun u => phys (e.trace s₀) (op (-e.U s₀)) (G u)) u = deriv C.map (u + x) := by
    intro u hu
    rw [(eventuallyEq_of_mem (isOpen_H.mem_nhds hu) hG).deriv_eq, deriv_sub_const,
      deriv_comp_add_const]
  have hc : ContinuousOn (fun u => aC (e.trace s₀) ℓ₁ ℓ₂ ℓ₃ u - C.arg (u + x)) H :=
    hlift.1.sub (hL.1.comp ha.continuousOn fun u hu => (add_mem x).2 hu)
  have hint : ∀ u ∈ H, ∃ j : ℤ, aC (e.trace s₀) ℓ₁ ℓ₂ ℓ₃ u - C.arg (u + x) = j * fullTurn := fun u hu =>
    N27_1Fin.argOf_diff (hlift.2 u hu) (by rw [hder u hu]; exact hL.2 _ ((add_mem x).2 hu))
  have hI : Complex.I ∈ H := by rw [mem_H]; simp
  obtain ⟨m, hm⟩ := hint _ hI
  refine ⟨G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, m, hC, L, hG, fun u hu => ?_⟩
  have h1 := connected_turn_constant convex_H.isPreconnected hc hint hu hI
  beta_reduce at h1
  rw [hm] at h1
  linarith

variable {e : PlaneRay} {T s₀ : ℝ} {z : ℂ} {C : GateChart} {x : ℝ} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}
  {m : ℤ}

theorem Setup.eq' (S : Setup e s₀ z C x G k₀ δ ℓ₁ ℓ₂ ℓ₃ m) {u : ℂ} (hu : u ∈ H) :
    C.map u = phys (e.trace s₀) (op (-e.U s₀)) (G (u - x)) + z := by
  rw [S.eq _ ((sub_mem x).2 hu), sub_add_cancel, sub_add_cancel]

/-- **The heights at the root.** -/
theorem Setup.heights (S : Setup e s₀ z C x G k₀ δ ℓ₁ ℓ₂ ℓ₃ m) (hg : e.geometricTo T) (hs : s₀ ≤ T)
    (hX : e.X s₀ ∈ Ioo 0 (2 * π)) {k : ℝ} (hk : flowing k) (θ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε → Tendsto (fun u => ownMean k θ z (s₀, e.absolute s₀) (C.map u) -
      chi k * C.arg u - N27_3Fin.heights k (-θ * chi k + m * period k) x u) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨ε, hε, -, h⟩ := S.tip.tip_lim hg hs S.logs (p := .flow k 0 0) (flat_flow hk.1) rfl hX
  refine ⟨ε, hε, fun t ht => ?_⟩
  have h1 := h (t - x) (abs_lt.1 ht)
  have h2 : Tendsto (fun u : ℂ => u - x) (𝓝[H] (t : ℂ)) (𝓝[H] (((t - x : ℝ)) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu => (sub_mem x).2 hu⟩
    rw [Complex.ofReal_sub]
    exact ((by fun_prop : Continuous fun u : ℂ => u - x).tendsto _).mono_left nhdsWithin_le_nhds
  refine (h1.comp h2).congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
  have hu' := (sub_mem x).2 hu
  have h3 := S.arg _ hu'
  rw [sub_add_cancel] at h3
  simp only [Function.comp]
  unfold ownMean N27_3Fin.heights
  rw [show ((s₀, e.absolute s₀) : Rcd).2.extMean (.flow k 0 0) ((s₀, e.absolute s₀) : Rcd).1 =
    e.extMean (.flow k 0 0) s₀ from ((N22_1Fin.SamePast.absolute e s₀).extMean le_rfl _).symm]
  rw [S.eq' hu, add_sub_cancel_right, h3]
  have hσ : (Seed.flow k 0 0).σ = chi k := rfl
  have hq : (Seed.flow k 0 0).q = k := rfl
  have hl : lam k = π / Real.sqrt k := rfl
  have hp : period k = 2 * π * chi k := rfl
  have hf : fullTurn = 2 * π := rfl
  rw [hσ, hq, hl, hp, hf]
  have := Real.pi_pos
  field_simp
  ring

/-- **The value at the root.** -/
theorem Setup.value (S : Setup e s₀ z C x G k₀ δ ℓ₁ ℓ₂ ℓ₃ m) {y : ℂ}
    (hy : Tendsto (Lg (capOf (e.trace s₀)) (mapOf (e.trace s₀))) (𝓝[H] ((-e.U s₀ : ℝ) : ℂ)) (𝓝 y)) :
    Tendsto C.map (𝓝[H] (x : ℂ)) (𝓝 (Complex.exp y + z)) := by
  have hzet : Tendsto (zet ℓ₁) (𝓝[H] 0) (𝓝[H] ((-e.U s₀ : ℝ) : ℂ)) := by
    have hz0 : zet ℓ₁ 0 = ((-e.U s₀ : ℝ) : ℂ) := by
      unfold zet; rw [S.logs.n1, op_w]; linear_combination (-((-e.U s₀ : ℝ) : ℂ)) * Complex.I_sq
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => S.tip.zet_mem S.logs hz⟩
    have := (contAt_S0 S.logs.zet_diff (zero_mem_S0 S.tip.chart.pos)).tendsto
    rw [hz0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u : ℂ => u - x) (𝓝[H] (x : ℂ)) (𝓝[H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu => (sub_mem x).2 hu⟩
    have := (by fun_prop : Continuous fun u : ℂ => u - x).tendsto (x : ℂ)
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := ((Complex.continuous_exp.tendsto y).comp ((hy.comp hzet).comp h2)).add_const z
  refine h3.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
  rw [S.eq' hu, ← S.tip.exp_phiL S.logs ((sub_mem x).2 hu)]
  rfl

end IGBlueprint.Lib.N27_3K4
