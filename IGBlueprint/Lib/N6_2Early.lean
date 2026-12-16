import InteractingSLE.Spec.ZhanGT4.TwoForceRecur
import InteractingSLE.Spec.Sec2.Assembly2Entr

/-!
# Node 6.2: the two-seed gap ratio is small at arbitrarily early times

For the two-seed word (force points `0⁻, 0⁺`, weights `> −2`) the angle `U = L/(L + R)`
(`L = W − V^L`, `R = V^R − W`) in the logarithmic clock `u = log (V^R − V^L)` solves the Jacobi
martingale problem (Leo `Sec2.TwoSeed.isJacobiMP_angleG`). Leo's crossing step
(`ZhanGT4.jmp_crossing`) bounds `P(U ≤ α at N grid points of spacing T after u₀) ≤ θ^N`
uniformly in `u₀`. Taking the grids inside `(−∞, u₁]`:

* `jmp_grid_le`: the grid bound, for every base point `u₀`;
* `jmp_ae_exists_gt_le`: almost surely `U > α` at some `u ≤ u₁` (Leo's `jmp_ae_exists_gt` gives
  `u ≥ u₀` instead);
* `ae_early_ratio_lt`: for every `r > 0`, almost surely `R_t < r L_t` at arbitrarily small
  positive times `t`. Early times are small log-levels, since the separation increases from `0`.

This is the first step of the route for `hrun` in the case `w.cum s.opp 0 ∈ (−2, 0)`: the right
gap becomes small relative to the left gap arbitrarily early, after which the left seed acts as
a remote mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_2Early

open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Sec2.Jacobi

section Jacobi

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {κ a b : ℝ}
  {U : ℝ → Ω → ℝ}

/-- **The grid bound** of Leo's `jmp_ae_exists_gt`, for an arbitrary base point. -/
theorem jmp_grid_le (hU : IsJacobiMP κ a b P U) {α : ℝ} (hα1 : α < 1) {m : ℕ} {T θ : ℝ}
    (hT : 0 ≤ T) (hθ0 : 0 ≤ θ)
    (hcross : ∀ (w : ℝ) (F : Ω → ℝ), F ∈ pastSpan U w → (∀ ω, 0 ≤ F ω) → ∀ x, w + T ≤ x →
      ∫ ω, qTest m α (U x ω) * F ω ∂P ≤ θ * ∫ ω, F ω ∂P)
    (u₀ : ℝ) (N : ℕ) :
    P {ω | ∀ j < N, U (u₀ + ((j : ℝ) + 1) * T) ω ≤ α} ≤ ENNReal.ofReal (θ ^ N) := by
  set s : ℕ → ℝ := fun j => u₀ + ((j : ℝ) + 1) * T with hs
  set G : ℕ → Ω → ℝ := fun N ω => ∏ j ∈ Finset.range N, qTest m α (U (s j) ω) with hG
  have hGsucc : ∀ N, G (N + 1) = fun ω => qTest m α (U (s N) ω) * G N ω := fun N => by
    funext ω; simp only [hG, Finset.prod_range_succ, mul_comm]
  have hsN : ∀ N : ℕ, s N = u₀ + ((N : ℝ) * T) + T := fun N => by simp only [hs]; ring
  have hGmem : ∀ N : ℕ, G N ∈ pastSpan U (u₀ + (N : ℝ) * T) := by
    intro N
    induction N with
    | zero =>
      have : G 0 = fun _ => (1 : ℝ) := by funext ω; simp [hG]
      rw [this]; exact one_mem_pastSpan _
    | succ N ih =>
      rw [hGsucc N]
      have hle : u₀ + (N : ℝ) * T ≤ u₀ + ((N + 1 : ℕ) : ℝ) * T := by push_cast; nlinarith
      refine qTest_mul_mem_pastSpan (le_of_eq ?_) m α (pastSpan_mono hle ih)
      rw [hsN]; push_cast; ring
  have hG0 : ∀ N ω, 0 ≤ G N ω := fun N ω =>
    Finset.prod_nonneg fun j _ => qTest_nonneg hα1 (hU.mem_Icc _ _)
  have hGint : ∀ N, Integrable (G N) P := fun N => by
    obtain ⟨hm, ⟨C, hC⟩, -⟩ := jmp_goodPast_of_mem hU (hGmem N)
    exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  have hGθ : ∀ N, ∫ ω, G N ω ∂P ≤ θ ^ N := by
    intro N
    induction N with
    | zero => simp [hG]
    | succ N ih =>
      rw [hGsucc N]
      calc ∫ ω, qTest m α (U (s N) ω) * G N ω ∂P ≤ θ * ∫ ω, G N ω ∂P :=
            hcross _ (G N) (hGmem N) (hG0 N) (s N) (by rw [hsN])
        _ ≤ θ * θ ^ N := mul_le_mul_of_nonneg_left ih hθ0
        _ = θ ^ (N + 1) := by ring
  have hEG : ∀ N ω, (∀ j < N, U (s j) ω ≤ α) → 1 ≤ G N ω := by
    intro N
    induction N with
    | zero => intro ω _; simp [hG]
    | succ N ih =>
      intro ω hω
      rw [hGsucc N]
      have h1 := one_le_qTest (m := m) hα1 (hU.mem_Icc (s N) ω).1 (hω N (Nat.lt_succ_self N))
      have h2 := ih ω fun j hj => hω j (Nat.lt_succ_of_lt hj)
      nlinarith
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hG0 N)) (hGint N) 1
  rw [one_mul] at h1
  calc P {ω | ∀ j < N, U (u₀ + ((j : ℝ) + 1) * T) ω ≤ α} ≤ P {ω | 1 ≤ G N ω} :=
        measure_mono fun ω h => hEG N ω h
    _ = ENNReal.ofReal (P.real {ω | 1 ≤ G N ω}) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (θ ^ N) := ENNReal.ofReal_le_ofReal (h1.trans (hGθ N))

/-- **The angle exceeds every level before every time.** For a solution of the Jacobi martingale
problem (`κ > 0`, `a > 0`, `b ≥ 0`), every `α ∈ (0, 1)` and every `u₁`, almost surely `U_u > α`
for some `u ≤ u₁`. -/
theorem jmp_ae_exists_gt_le (hU : IsJacobiMP κ a b P U) (hκ : 0 < κ) (ha : 0 < a) (hb : 0 ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (u₁ : ℝ) : ∀ᵐ ω ∂P, ∃ u, u ≤ u₁ ∧ α < U u ω := by
  obtain ⟨m, T, θ, hT, hθ0, hθ1, hcross⟩ := jmp_crossing hU hκ ha hb hα0 hα1
  set A : Set Ω := {ω | ∀ u, u ≤ u₁ → U u ω ≤ α} with hA
  have hAN : ∀ N : ℕ, P A ≤ ENNReal.ofReal (θ ^ N) := by
    intro N
    have hsub : A ⊆ {ω | ∀ j < N, U (u₁ - ((N : ℝ) + 1) * T + ((j : ℝ) + 1) * T) ω ≤ α} := by
      intro ω hω j hj
      have hω' : ∀ u, u ≤ u₁ → U u ω ≤ α := hω
      have hj' : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
      exact hω' _ (by nlinarith)
    exact (measure_mono hsub).trans
      (jmp_grid_le hU hα1 hT hθ0 hcross (u₁ - ((N : ℝ) + 1) * T) N)
  have hnull : P A = 0 := by
    have hlim : Tendsto (fun N => ENNReal.ofReal (θ ^ N)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
    exact le_antisymm (ge_of_tendsto' hlim hAN) bot_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  simp only [hA, mem_ofPred_eq, not_forall, not_le] at hω
  obtain ⟨u, hu, hαu⟩ := hω
  exact ⟨u, hu, hαu⟩

end Jacobi

section TwoSeed

open InteractingSLE.Sec2.TwoSeed

variable {κ : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {ρL ρR : Fin 1 → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

/-- **The right gap is small relative to the left gap at arbitrarily early times**: for a
two-seed evolution with weights `> −2` and every `r > 0`, almost surely for every `δ > 0` there
is `t ∈ (0, δ)` with `V^R_t − W_t < r (W_t − V^L_t)`. -/
theorem ae_early_ratio_lt [IsProbabilityMeasure P] (hκ : 0 < κ) (hρL : -2 < ρL 0)
    (hρR : -2 < ρR 0)
    (hE : IsIntegratedSLEEvolution κ (fun _ => 0) (fun _ => 0) ρL ρR P 𝓕 W VL VR B ζ)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
      VR 0 t ω - W t ω < r * (W t ω - VL 0 t ω) := by
  have hζ : ∀ᵐ ω ∂P, ζ ω = ⊤ := Sec2.Assembly2.ae_lifetime_eq_top_twoSeed hκ hE hρL hρR
  obtain ⟨G, hGm, hGc, hgood⟩ := exists_good hE
  have hJ := isJacobiMP_angleG hE hρL hρR hGm hGc hgood hκ
  set α : ℝ := 1 / (1 + r) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα, div_lt_one (by linarith)]; linarith
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∃ u, u ≤ (q : ℝ) ∧ α < angleG G W VL VR ζ u ω := by
    rw [ae_all_iff]; intro q
    exact jmp_ae_exists_gt_le hJ hκ (by linarith) (by linarith) hα0 hα1 q
  filter_upwards [hrat, hζ, measure_eq_zero_iff_ae_notMem.1 hGc] with ω hq hζω hGω
  have hωG : ω ∈ G := by simpa using hGω
  obtain ⟨hp, -, -⟩ := hgood ω hωG
  intro δ hδ
  set δ' : ℝ≥0 := (δ / 2).toNNReal with hδ'
  have hδ'0 : 0 < δ' := Real.toNNReal_pos.2 (by linarith)
  have hδ'r : (δ' : ℝ) = δ / 2 := Real.coe_toNNReal _ (by linarith)
  have hδ'ζ : (δ' : ℝ≥0∞) < ζ ω := by rw [hζω]; exact ENNReal.coe_lt_top
  have hsep := sepN_pos hp hδ'ζ hδ'0
  obtain ⟨q, hq1⟩ := exists_rat_lt (Real.log (sepN (fun i t => VL i t ω) (fun i t => VR i t ω) δ'))
  obtain ⟨u, huq, hαu⟩ := hq q
  simp only [angleG, hωG, ↓reduceIte] at hαu
  have hexpu : Real.exp u < sepN (fun i t => VL i t ω) (fun i t => VR i t ω) δ' := by
    have h1 : u < Real.log (sepN (fun i t => VL i t ω) (fun i t => VR i t ω) δ') :=
      lt_of_le_of_lt huq hq1
    have h2 := Real.exp_lt_exp.2 h1
    rwa [Real.exp_log hsep] at h2
  obtain ⟨hτle, hτ⟩ := hitTime_spec hp hδ'ζ hexpu.le
  set τ := hitTime (fun i t => VL i t ω) (fun i t => VR i t ω) (ζ ω) u with hτdef
  have hτlt : τ < δ' := by
    rcases hτle.lt_or_eq with h | h
    · exact h
    · rw [h] at hτ; linarith
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, sepN_zero hp] at hτ
    linarith [Real.exp_pos u]
  refine ⟨τ, hτ0, ?_, ?_⟩
  · have : (τ : ℝ) < δ' := by exact_mod_cast hτlt
    linarith
  · have hlog : α < (W τ ω - VL 0 τ ω) / Real.exp u := hαu
    rw [lt_div_iff₀ (Real.exp_pos u), ← hτ] at hlog
    simp only [sepN] at hlog
    have hrα : r * α = 1 - α := by rw [hα]; field_simp; ring
    have h3 := mul_lt_mul_of_pos_left hlog hr
    rw [← mul_assoc, hrα, sub_mul, one_mul] at h3
    linarith

end TwoSeed

end IGBlueprint.Lib.N6_2Early
