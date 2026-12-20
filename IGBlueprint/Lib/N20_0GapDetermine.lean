import IGBlueprint.Lib.N20_0Density
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N20_0

/-- A twice continuously differentiable test supported strictly inside the
open sided gap interval. -/
def InteriorTest (g : ℝ → ℝ) : Prop := ContDiff ℝ 2 g ∧
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 2 * π ∧ ∀ x ∉ Ioo a b, g x = 0

theorem InteriorTest.integrable {g : ℝ → ℝ} (hg : InteriorTest g) (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable g ν := by
  obtain ⟨a, b, -, -, -, hs⟩ := hg.2
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx => Ioo_subset_Icc_self (by by_contra hn; exact hx (hs x hn)))
  exact hg.1.continuous.integrable_of_hasCompactSupport hc

theorem InteriorTest.sub_smul {f g : ℝ → ℝ} (hf : InteriorTest f) (hg : InteriorTest g) (c : ℝ) :
    InteriorTest (fun x => f x - c * g x) := by
  obtain ⟨a, b, ha, hab, hb, hs⟩ := hf.2
  obtain ⟨a', b', ha', hab', hb', hs'⟩ := hg.2
  refine ⟨hf.1.sub (contDiff_const.mul hg.1), min a a', max b b', lt_min ha ha',
    (min_le_left _ _).trans_lt (hab.trans_le (le_max_left _ _)), max_lt hb hb', fun x hx => ?_⟩
  change f x - c * g x = 0
  rw [hs x (fun hu => hx ⟨(min_le_left _ _).trans_lt hu.1, hu.2.trans_le (le_max_left _ _)⟩),
    hs' x (fun hu => hx ⟨(min_le_right _ _).trans_lt hu.1, hu.2.trans_le (le_max_right _ _)⟩), mul_zero, sub_zero]

/-- Smooth bounded cutoffs of an interior open interval, with support strictly
inside it, converging pointwise to its indicator including at the endpoints. -/
theorem exists_interior_cutoffs {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, InteriorTest (g n)) ∧
      (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 ((Ioo a b).indicator (fun _ => (1 : ℝ)) x)) := by
  let c := (a + b) / 2
  let R := (b - a) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  let d (n : ℕ) := R / ((n : ℝ) + 3)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hbd (n : ℕ) : 2 * d n < R := by
    dsimp [d]
    have h := (div_lt_iff₀ (show 0 < (n : ℝ) + 3 by positivity)).2
      (show 2 * R < R * ((n : ℝ) + 3) by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    simpa only [mul_div_assoc] using h
  let bump (n : ℕ) : ContDiffBump c := ⟨R - 2 * d n, R - d n, by linarith [hbd n], by linarith [hd n]⟩
  let g (n : ℕ) (x : ℝ) := bump n x
  refine ⟨g, fun n => ?_, fun n x => ⟨(bump n).nonneg, (bump n).le_one⟩, fun x => ?_⟩
  · refine ⟨(bump n).contDiff, a + d n, b - d n, by linarith [hd n], ?_, by linarith [hd n], ?_⟩
    · linarith [hbd n, show R = (b - a) / 2 from rfl]
    · intro x hx
      have hn : x ∉ ball c (bump n).rOut := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        dsimp [bump, c, R]
        rintro ⟨hl, hr⟩
        exact hx ⟨by linarith, by linarith⟩
      change bump n x = 0
      exact Function.notMem_support.mp (by rwa [(bump n).support_eq])
  · by_cases hx : x ∈ Ioo a b
    · have hxc : dist x c < R := by
        rw [Real.dist_eq, abs_lt]
        dsimp [c, R]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hdlim : Tendsto d atTop (𝓝 0) := by
        have h := tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right atTop (3 : ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ))))
        simpa [d, div_eq_mul_inv] using h.const_mul R
      have hlim : Tendsto (fun n => R - 2 * d n) atTop (𝓝 R) := by
        simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hdlim.const_mul 2)
      rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually (Ioi_mem_nhds hxc)] with n hn
      exact ((bump n).one_of_mem_closedBall hn.le).symm
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have hn : x ∉ ball c (bump n).rOut := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        dsimp [bump, c, R]
        rintro ⟨hl, hr⟩
        exact hx ⟨by linarith [hd n], by linarith [hd n]⟩
      exact (Function.notMem_support.mp (by rwa [(bump n).support_eq])).symm

/-- Compactly supported centered smooth tests determine the probability
measure of a gap once it gives full mass to the open sided interval. -/
theorem eq_of_centered_interior_tests {ν ξ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hν : ν (Ioo 0 (2 * π))ᶜ = 0) (hξ : ξ (Ioo 0 (2 * π))ᶜ = 0)
    (h : ∀ g, InteriorTest g → (∫ x, g x ∂ξ) = 0 → (∫ x, g x ∂ν) = 0) : ν = ξ := by
  have hfull (M : Measure ℝ) [IsProbabilityMeasure M] (hM : M (Ioo 0 (2 * π))ᶜ = 0) :
      M (Ioo 0 (2 * π)) = 1 := by
    have he := measure_add_measure_compl (μ := M) (s := Ioo 0 (2 * π)) measurableSet_Ioo
    rw [hM, add_zero, measure_univ] at he
    exact he
  have happrox {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
      ∃ g : ℕ → ℝ → ℝ, (∀ n, InteriorTest (g n)) ∧
        Tendsto (fun n => ∫ x, g n x ∂ν) atTop (𝓝 ((ν (Ioo a b)).toReal)) ∧
        Tendsto (fun n => ∫ x, g n x ∂ξ) atTop (𝓝 ((ξ (Ioo a b)).toReal)) := by
    obtain ⟨g, hg, hgb, hlim⟩ := exists_interior_cutoffs ha hab hb
    have ht (M : Measure ℝ) [IsFiniteMeasure M] : Tendsto (fun n => ∫ x, g n x ∂M) atTop
        (𝓝 ((M (Ioo a b)).toReal)) := by
      have hd := tendsto_integral_of_dominated_convergence (μ := M) (fun _ => (1 : ℝ))
        (fun n => (hg n).1.continuous.measurable.aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hgb n x).1]; exact (hgb n x).2)
        (ae_of_all _ hlim)
      simpa [integral_indicator measurableSet_Ioo, integral_const, measureReal_def] using hd
    exact ⟨g, hg, ht ν, ht ξ⟩
  obtain ⟨g, hg, hgn, hgx⟩ := happrox le_rfl (by linarith [Real.pi_pos]) le_rfl
  rw [hfull ξ hξ, ENNReal.toReal_one] at hgx
  obtain ⟨n, hn⟩ := (hgx.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  let c := (∫ x, g n x ∂ν) / (∫ x, g n x ∂ξ)
  have heq (f : ℝ → ℝ) (hf : InteriorTest f) : (∫ x, f x ∂ν) = c * ∫ x, f x ∂ξ := by
    let k := (∫ x, f x ∂ξ) / (∫ x, g n x ∂ξ)
    have hk : ∫ x, (f x - k * g n x) ∂ξ = 0 := by
      rw [integral_sub (hf.integrable ξ) ((hg n).integrable ξ |>.const_mul k), integral_const_mul]
      dsimp [k]
      field_simp [hn.ne'] <;> ring
    have h0 := h _ (hf.sub_smul (hg n) k) hk
    rw [integral_sub (hf.integrable ν) ((hg n).integrable ν |>.const_mul k), integral_const_mul] at h0
    have h1 := sub_eq_zero.1 h0
    rw [h1]
    dsimp [k, c]
    ring
  have hc : c = 1 := by
    rw [hfull ν hν, ENNReal.toReal_one] at hgn
    have he : (fun m => ∫ x, g m x ∂ν) = fun m => c * ∫ x, g m x ∂ξ := funext fun m => heq _ (hg m)
    rw [he] at hgn
    have h := tendsto_nhds_unique hgn (hgx.const_mul c)
    simpa using h.symm
  have hI (a b : ℝ) : ν (Ioo a b) = ξ (Ioo a b) := by
    let A := max a 0
    let B := min b (2 * π)
    have he : Ioo a b ∩ Ioo 0 (2 * π) = Ioo A B := by ext x; simp [A, B, lt_min_iff, max_lt_iff]; tauto
    have hred (M : Measure ℝ) [IsProbabilityMeasure M] (hM : M (Ioo 0 (2 * π))ᶜ = 0) :
        M (Ioo a b) = M (Ioo A B) := by
      have h' := measure_inter_add_diff (μ := M) (s := Ioo a b) (t := Ioo 0 (2 * π)) measurableSet_Ioo
      have hz : M (Ioo a b \ Ioo 0 (2 * π)) = 0 := measure_mono_null (diff_subset_compl _ _) hM
      rw [he, hz, add_zero] at h'
      exact h'.symm
    rw [hred ν hν, hred ξ hξ]
    by_cases hab : A < B
    · obtain ⟨f, hf, hn, hx⟩ := happrox (le_max_right _ _) hab (min_le_right _ _)
      have he : (fun n => ∫ x, f n x ∂ν) = fun n => ∫ x, f n x ∂ξ := funext fun n => by rw [heq _ (hf n), hc, one_mul]
      rw [he] at hn
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top ξ _)).1 (tendsto_nhds_unique hn hx)
    · rw [Ioo_eq_empty hab, measure_empty, measure_empty]
  refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Ioo_rat Real.isPiSystem_Ioo_rat ?_ (by simp)
  intro S hS
  simp only [mem_iUnion, mem_singleton_iff] at hS
  obtain ⟨a, b, -, rfl⟩ := hS
  exact hI a b

end IGBlueprint.Lib.N20_0
