import IGBlueprint.Lib.N9_3SideDBound
import IGBlueprint.Lib.N9_3UpdateBound

/-!
# Node 9.3, Module 5: Complete strict assembly of `IGBlueprint.n9_3`

Assembles the exact frozen statement of `IGBlueprint.n9_3` strictly
(`[propext, Classical.choice, Quot.sound]` only — ZERO open upstream nodes required!):
- Combines `N9_3StripCrossing.strip_crossing_bound_open` + `N9_3UpdateBound.stationary_approaches_bound`
  for the uniform approach bound `μ.real (approaches x h) < ε` for all `h ∈ Ioo 0 δ`;
- Applies `N9_3SideDBound.sideD_le_of_not_approaches` at `h₁ = δ / 2` with `M = 4 / h₁`
  to obtain `μ.real {c | M < sideD c x} ≤ μ.real (approaches x h₁) < ε`.

Imports ONLY `S07`/`S08`/`S09`-free modules.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint
open N9_3StripCrossing N9_3SideDBound N9_3UpdateBound

/-- **Complete strict theorem for `IGBlueprint.n9_3`!** -/
theorem n9_3_strict (k : ℝ) (hk : ordinary k) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 →
        (∀ h ∈ Ioo 0 δ, μ.real {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty} < ε) ∧
        μ.real {c | M < sideD c x} < ε := by
  obtain ⟨K₀, c₀, hK₀, hc₀, hstrip⟩ := strip_crossing_bound_open k hk B hB
  let C : ℝ := (2 * (n : ℝ) + 4) * K₀
  have hC : 0 < C := by dsimp only [C]; positivity
  let ρ₀ : ℝ := min (1 / 32 : ℝ) ((ε / (2 * C)) ^ (1 / c₀) / 2)
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (by positivity)
  have hρ₀_lt16 : ρ₀ < 1 / 16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let δ : ℝ := ρ₀ ^ (3 : ℕ)
  have hδ : 0 < δ := pow_pos hρ₀ 3
  have hδ_lt_cut : δ < (1 / 16 : ℝ) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hρ₀_lt16 hρ₀.le (by norm_num)
  have hδ_lt1 : δ < 1 := lt_trans hδ_lt_cut (by norm_num)
  let h₁ : ℝ := δ / 2
  have hh₁_pos : 0 < h₁ := half_pos hδ
  have hh₁_lt_δ : h₁ < δ := half_lt_self hδ
  have hh₁_lt1 : h₁ < 1 := hh₁_lt_δ.trans hδ_lt1
  let M : ℝ := 4 / h₁
  have hM : 0 < M := div_pos (by norm_num) hh₁_pos
  refine ⟨δ, M, hδ, hM, fun p hp hpone hpb μ hstat x hx => ?_⟩
  have hbound : ∀ h ∈ Ioo 0 δ,
      μ.real {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty} < ε := by
    intro h ⟨hh0, hhδ⟩
    have hh_small : h < (1 / 16 : ℝ) ^ (3 : ℕ) := hhδ.trans hδ_lt_cut
    have h1 := stationary_approaches_bound hk n hB hK₀ hc₀ hstrip hp hpone hpb hstat hx hh0 hh_small
    have hρ_lt : h ^ ((1 : ℝ) / 3) < ρ₀ := by
      have hρ₀_eq : ρ₀ = δ ^ ((1 : ℝ) / 3) := by
        dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ₀.le]; norm_num
      rw [hρ₀_eq]; exact Real.rpow_lt_rpow hh0.le hhδ (by norm_num)
    have h2ρ_lt : 2 * h ^ ((1 : ℝ) / 3) < (ε / (2 * C)) ^ (1 / c₀) := by
      have hle : ρ₀ ≤ (ε / (2 * C)) ^ (1 / c₀) / 2 := min_le_right _ _
      linarith
    have hpow_lt : (2 * h ^ ((1 : ℝ) / 3)) ^ c₀ < ε / (2 * C) := by
      calc (2 * h ^ ((1 : ℝ) / 3)) ^ c₀
          < ((ε / (2 * C)) ^ (1 / c₀)) ^ c₀ :=
            Real.rpow_lt_rpow (by positivity) h2ρ_lt hc₀
        _ = ε / (2 * C) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc₀.ne', Real.rpow_one]
    have hC_lt : C * (2 * h ^ ((1 : ℝ) / 3)) ^ c₀ < ε / 2 := by
      calc C * (2 * h ^ ((1 : ℝ) / 3)) ^ c₀
          < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hpow_lt hC
        _ = ε / 2 := by field_simp [hC.ne']
    exact h1.trans_lt (hC_lt.trans (half_lt_self hε))
  refine ⟨hbound, ?_⟩
  -- Part 2: `μ.real {c | M < sideD c x} ≤ μ.real (approaches x h₁) < ε` via `sideD_le_of_not_approaches`!
  obtain ⟨J, ⟨hJprob, _, hμmid, _, hGred⟩, hJnew⟩ := hstat
  haveI : IsProbabilityMeasure J := hJprob
  haveI : IsProbabilityMeasure μ := by
    rw [← hJnew]; exact Measure.isProbabilityMeasure_map hGred.2.1
  have hsub_ae : ∀ᵐ c ∂μ, M < sideD c x →
      (c.finiteTrace ∩ Metric.ball (x : ℂ) (h₁ * |x|)).Nonempty := by
    filter_upwards [hμmid] with c ⟨hhc, hsimp, _, hav⟩ hgt
    by_contra hnot
    let s_x : Side := if x < 0 then .left else .right
    have hx_ray : x ∈ s_x.ray := by
      dsimp only [s_x]; split_ifs with hneg
      · show 0 < (-1 : ℝ) * x; linarith
      · show 0 < (1 : ℝ) * x; push_neg at hneg; linarith [lt_of_le_of_ne hneg hx.symm]
    have hdisj : Disjoint c.trace s_x.physicalRay := hav s_x (Or.inl hpone)
    have hle : sideD c x ≤ 4 / h₁ :=
      sideD_le_of_not_approaches hhc hsimp hx_ray hdisj hh₁_pos hh₁_lt1 hnot
    exact not_le_of_gt hgt hle
  have hle_meas : μ {c | M < sideD c x} ≤
      μ {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h₁ * |x|)).Nonempty} :=
    measure_mono_ae hsub_ae
  have hle_real : μ.real {c | M < sideD c x} ≤
      μ.real {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h₁ * |x|)).Nonempty} := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle_meas
  exact hle_real.trans_lt (hbound h₁ ⟨hh₁_pos, hh₁_lt_δ⟩)

end IGBlueprint.Lib.N9_3
