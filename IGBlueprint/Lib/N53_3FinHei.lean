import IGBlueprint.Lib.N53_3FinDefs
import IGBlueprint.Lib.N66_3FinCir
import IGBlueprint.Lib.N41_1FinDefs

/-!
# Node 53.3: the two heights of the harmonic function of the marks

`mean_low`, `mean_high`: the values on the two arcs of the circle. `heightStep : HeightStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {p : Seed}

theorem harm_eq (w v ρ q C : ℝ) (ζ : ℂ) : (CircleWord.reciprocal w v ρ).harmonic q C ζ =
    C - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - ζ * cis (-w)).arg - ρ / Real.sqrt q * (1 - ζ * cis (-v)).arg := by
  have e1 : ∀ f : (CircleWord.reciprocal w v ρ).Idx → ℝ, ∑ i, f i = f ⟨0, Nat.zero_lt_one⟩ := fun f =>
    Fin.sum_univ_one (fun i : Fin 1 => f i)
  unfold CircleWord.harmonic
  rw [e1, e1]
  rfl

theorem arg_turn {x w : ℝ} (h : x - w ∈ Ioo 0 (2 * π)) : (1 - cis x * cis (-w)).arg = (x - w) / 2 - π / 2 := by
  rw [← N21_2.cis_add, ← sub_eq_add_neg, N66_3Fin.arg_one_cis h]

theorem arg_turn' {x w : ℝ} (h : x - w ∈ Ioo (-(2 * π)) 0) : (1 - cis x * cis (-w)).arg = (x - w) / 2 + π / 2 := by
  rw [← N21_2.cis_add, ← sub_eq_add_neg, N66_3Fin.arg_one_cis' h]

/-- The constants of the exterior seed. -/
theorem ext_const (hK : narrow K) (hp : p.sector K) :
    0 < Real.sqrt K ∧ (p.exteriorSeed K).q = K ∧ (p.exteriorSeed K).ρ = p.r * Real.sqrt K / π - 2 ∧ lam p.q = π * Real.sqrt K / 4 ∧
    p.σ = Real.sqrt K / 2 - 2 / Real.sqrt K ∧ period p.q = 2 * π * (Real.sqrt K / 2 - 2 / Real.sqrt K) ∧
    p.A = p.r / (2 * π) - (Real.sqrt K / 2 - 2 / Real.sqrt K) ∧
    (p.exteriorSeed K).C + (p.exteriorSeed K).P =
      π * (Real.sqrt K / 2 - 2 / Real.sqrt K) * (3 / 2) - (p.r * Real.sqrt K / π - 2) * π / (2 * Real.sqrt K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hs := Real.sqrt_pos.2 hK0
  have hq : p.q = dual K := hp.2.1
  have hσ : p.σ = Real.sqrt K / 2 - 2 / Real.sqrt K := by
    show chi p.q = _
    rw [hq, N41_1Fin.chi_dual hK0]
    unfold chi QuantumZipper.chiC; ring
  have hρ : (p.exteriorSeed K).ρ = p.r * Real.sqrt K / π - 2 := by
    show p.r / lam K - 2 = _
    unfold lam InteractingSLE.sleLambda
    field_simp
  refine ⟨hs, rfl, hρ, by rw [hq, N41_1Fin.lam_dual hK0], hσ, by rw [hq, N41_1Fin.period_dual hK0], ?_, ?_⟩
  · show p.r / fullTurn - p.σ = _
    rw [hσ]; rfl
  · unfold Seed.C Seed.P
    rw [hρ]
    show π * chi K / 2 - _ + period (dual K) = _
    rw [N41_1Fin.period_dual hK0]
    unfold chi QuantumZipper.chiC
    show π * (2 / Real.sqrt K - Real.sqrt K / 2) / 2 - (p.r * Real.sqrt K / π - 2) * π / (2 * Real.sqrt K) + _ = _
    ring

/-- **The height before the driver.** -/
theorem mean_low (hK : narrow K) (hp : p.sector K) {o : OuterView} (ho : o.w - o.v ∈ Icc 0 fullTurn) {x : ℝ} (hx : x ∈ Ioo o.v o.w) :
    o.mean (p.exteriorSeed K) (cis x) + p.A * x = -p.σ * x - lam p.q + period p.q := by
  obtain ⟨hs, e1, e2, e3, e4, e5, e6, e7⟩ := ext_const hK hp
  have hf : fullTurn = 2 * π := rfl
  rw [hf] at ho
  unfold OuterView.mean
  rw [harm_eq, arg_turn' ⟨by linarith [ho.2, hx.1], by linarith [hx.2]⟩, arg_turn ⟨by linarith [hx.1], by linarith [ho.2, hx.2]⟩,
    e7, e1, e2, e3, e4, e5, e6]
  have := Real.pi_pos
  field_simp
  ring

/-- **The height after the driver.** -/
theorem mean_high (hK : narrow K) (hp : p.sector K) {o : OuterView} (ho : o.w - o.v ∈ Icc 0 fullTurn) {x : ℝ} (hx : x ∈ Ioo o.w (o.v + fullTurn)) :
    o.mean (p.exteriorSeed K) (cis x) + p.A * x = -p.σ * x + lam p.q + period p.q / 2 := by
  obtain ⟨hs, e1, e2, e3, e4, e5, e6, e7⟩ := ext_const hK hp
  have hf : fullTurn = 2 * π := rfl
  rw [hf] at ho hx
  unfold OuterView.mean
  rw [harm_eq, arg_turn ⟨by linarith [hx.1], by linarith [hx.2, ho.1]⟩, arg_turn ⟨by linarith [hx.1, ho.1], by linarith [hx.2]⟩,
    e7, e1, e2, e3, e4, e5, e6]
  have := Real.pi_pos
  field_simp
  ring

/-- **The two heights.** -/
theorem heightStep : HeightStep := fun _ _ hK hp _ ho => ⟨fun _ hx => mean_low hK hp ho hx, fun _ hx => mean_high hK hp ho hx⟩

end IGBlueprint.Lib.N53_3Fin
