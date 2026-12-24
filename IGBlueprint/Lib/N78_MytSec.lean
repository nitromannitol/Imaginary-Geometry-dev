import IGBlueprint.Lib.N78_MueScx
import IGBlueprint.Lib.N78_MuaPtx

/-!
# Node 78.1: the turn from the secants is unique and fits the walls

`secantStep`: the hypothesis of `N78_Mua.turnStep_of` on the third alternative of `HeldTurn`. `turnFit_of`, `turnFit`: every turn of a chamber fits its walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N79_1RulWal
open IGBlueprint.Lib.N78_Mua (disk_map)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- Two arguments of the divided differences differ by one whole turn, on the closed half plane. -/
theorem lifts_const {f : ℂ → ℂ} (fd : DifferentiableOn ℂ f H) (fi : InjOn f H) {T T' : ℂ → ℂ → ℝ} (hT : PairLift (closure H) f T)
    (hT' : PairLift (closure H) f T') {τ τ' : ℂ → ℝ} (hτ : ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (τ z))) (hτ' : ∀ z ∈ H, Tendsto (T' z) (𝓝[≠] z) (𝓝 (τ' z))) :
    ∃ k : ℤ, (∀ z ∈ H, τ' z = τ z + fullTurn * k) ∧ ∀ x y : ℝ, x ≠ y → T' x y = T x y + fullTurn * k := by
  obtain ⟨S, hS, h1, h2⟩ := dia_unique fd fi (N27_3Fin.pairLift_mono hT (subset_closure (s := H))) hτ
  obtain ⟨S', hS', h1', h2'⟩ := dia_unique fd fi (N27_3Fin.pairLift_mono hT' (subset_closure (s := H))) hτ'
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (H_conn.prod H_conn) ⟨(Complex.I, Complex.I), I_mem, I_mem⟩ hS'.1 hS.1 hS'.2 hS.2
  refine ⟨k, fun z hz => by rw [← h2 z hz, ← h2' z hz]; exact hk _ ⟨hz, hz⟩, fun x y hxy => ?_⟩
  -- the two real points are approached from above
  set g : ℝ → ℂ × ℂ := fun r => ((x : ℂ) + r * Complex.I, (y : ℂ) + r * Complex.I) with hg
  have gc : Continuous g := by fun_prop
  have g0 : g 0 = ((x : ℂ), (y : ℂ)) := by simp [hg]
  have gm : ∀ r : ℝ, 0 < r → (g r).1 ∈ H ∧ (g r).2 ∈ H := fun r hr =>
    ⟨show 0 < ((x : ℂ) + r * Complex.I).im by simpa using hr, show 0 < ((y : ℂ) + r * Complex.I).im by simpa using hr⟩
  have gn : ∀ r, (g r).1 ≠ (g r).2 := fun r h => hxy (by
    have := congrArg Complex.re h; simpa [hg] using this)
  have lim : ∀ {U : ℂ → ℂ → ℝ}, PairLift (closure H) f U → Tendsto (fun r => U (g r).1 (g r).2) (𝓝[>] 0) (𝓝 (U x y)) := fun {U} hU => by
    have h3 := hU.1 ((x : ℂ), (y : ℂ)) ⟨real_cl x, real_cl y, fun h => hxy (Complex.ofReal_injective h)⟩
    refine h3.tendsto.comp (f := g) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← g0]; exact gc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨subset_closure (gm r hr).1, subset_closure (gm r hr).2, gn r⟩
  refine tendsto_nhds_unique (lim hT') (((lim hT).add_const (fullTurn * (k : ℝ))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨m1, m2⟩ := gm r hr
  rw [← h1 _ m1 _ m2 (gn r), ← h1' _ m1 _ m2 (gn r)]
  exact (hk (g r) ⟨m1, m2⟩).symm

/-- **The turn from the secants is unique.** -/
theorem secant_unique (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) {τ τ' : ℂ → ℝ}
    (h : SecantTurn I (I.pieces A second).1 D τ) (h' : SecantTurn I (I.pieces A second).1 D τ') : EqOn τ τ' QuantumZipper.H := by
  obtain ⟨-, x, y, hx, hxy, s, hs, t, ht, -, e1, e2⟩ := secant_core hI hA hD
  obtain ⟨-, T, a1, a2, a3⟩ := h
  obtain ⟨-, T', b1, b2, b3⟩ := h'
  have hU : D.U ⊆ I.strip := by
    obtain ⟨w, -, e⟩ := hD.1
    exact fun y hy => (connectedComponentIn_subset _ _ (e ▸ hy)).1
  obtain ⟨d1, d2, -⟩ := disk_map hD.2.1 hU
  obtain ⟨k, h1, h2⟩ := lifts_const d1 d2 a1 b1 a2 b2
  have h3 := h2 x y hxy.ne
  rw [← a3 x y hx hxy s hs t ht e1 e2, ← b3 x y hx hxy s hs t ht e1 e2] at h3
  have h4 : fullTurn * (k : ℝ) = 0 := by linarith
  intro z hz
  rw [h1 z hz, h4, add_zero]

/-- A turn which fits, changed off the half plane. -/
theorem fitsWalls_congr {τ τ' : ℂ → ℝ} (h : EqOn τ τ' H) (hF : FitsWalls I A second D τ) : FitsWalls I A second D τ' := by
  obtain ⟨T, ⟨a1, a2, a3⟩, b1, b2, b3, b4, b5, E, b6⟩ := hF
  have c : ∀ {x : ℝ} {c : ℝ}, Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 c) → Tendsto τ' (𝓝[H] (x : ℂ)) (𝓝 c) := fun h1 =>
    h1.congr' (eventually_nhdsWithin_of_forall fun z hz => h hz)
  refine ⟨T, ⟨a1, fun z hz => h hz ▸ a2 z hz, a3⟩, b1, b2, b3, b4, b5, E, fun e x hx hxE => ?_⟩
  rcases b6 e x hx hxE with h1 | ⟨y, h1, h2, h3, h4⟩ | ⟨y, h1, h2, h3⟩
  · exact .inl h1
  · exact .inr (.inl ⟨y, h1, h2, c h3, h4⟩)
  · exact .inr (.inr ⟨y, h1, c h2, h3⟩)

/-- **The turn from the secants fits the walls.** -/
theorem secant_fits (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) {τ : ℂ → ℝ}
    (h : SecantTurn I (I.pieces A second).1 D τ) : FitsWalls I A second D τ := by
  obtain ⟨⟨τ₀, h0, hF, -⟩, -⟩ := secant_core hI hA hD
  exact fitsWalls_congr (secant_unique hI hA hD h0 h) hF

/-- **The uniqueness of the third alternative**, as `N78_Mua.turnStep_of` uses it. -/
theorem secantStep : N78_Mua.SecantStep := fun _ hI _ _ hA _ hD _ _ h h' => secant_unique hI hA hD h h'

/-- **`TurnFit`** from the side charts. -/
theorem turnFit_of (h : ChartFitStep) : TurnFit := fun I hI A second hA hb D hD τ hτ => by
  rcases hτ with hτ | ⟨-, hτ⟩ | ⟨-, -, hτ⟩
  · exact h I hI A second hA hb D hD τ hτ
  · exact fit_of_pocketTurn hI hA hb hD hτ
  · exact secant_fits hI hA hD hτ

/-- **The turn of every chamber fits its walls.** -/
theorem turnFit : TurnFit := turnFit_of chartFitStep

end IGBlueprint.Lib.N78_Mue
