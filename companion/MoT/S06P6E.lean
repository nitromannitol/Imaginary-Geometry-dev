import MoT.S06P6C
import MoT.S06P6D
import MoT.S03F5B
import MoT.S06P6B
import MoT.Sk06Def

/-!
# P6, part E: the error `eq:outerr` for all modes together, and the coupling of the data

"The total variation bound follows by summing the individual normal errors, then couple the modes independently."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 S03F3 S03F5 Sk06

/-- All modes: value at a section and path after it. -/
abbrev ModeData : Type := ℕ → ℝ × HalfPath

instance (n : ℕ) : IsProbabilityMeasure (mixMode (n + 1)) := (mode_spec n.succ_pos).1

/-- The modes beyond the cut, seen from the distance `u`. -/
def cutModes (α : ℕ → ℝ) (u : ℝ≥0) (a : ℕ → HalfPath) : ModeData := fun n => cutMode (n + 1) (α n) u (a n)

def lawC (α : ℕ → ℝ) (u : ℝ≥0) : Measure ModeData := Measure.infinitePi fun n => (mixMode (n + 1)).map (cutMode (n + 1) (α n) u)

/-- The law of the stationary modes seen from a section. -/
def lawS : Measure ModeData := Measure.infinitePi fun n => (gaussianReal 0 (2 / ((n + 1 : ℕ) : ℝ)).toNNReal).prod (mixMode (n + 1))

theorem measurable_cut1 (n : ℕ) (α : ℝ) (u : ℝ≥0) : Measurable (cutMode n α u) := (measurable_cutMode n α).comp measurable_prodMk_left

instance (α : ℕ → ℝ) (u : ℝ≥0) (n : ℕ) : IsProbabilityMeasure ((mixMode (n + 1)).map (cutMode (n + 1) (α n) u)) := inferInstance

instance (α : ℕ → ℝ) (u : ℝ≥0) : IsProbabilityMeasure (lawC α u) := by unfold lawC; infer_instance
instance : IsProbabilityMeasure lawS := by unfold lawS; infer_instance

theorem map_cutModes (α : ℕ → ℝ) (u : ℝ≥0) : modesLaw.map (cutModes α u) = lawC α u :=
  Measure.infinitePi_map_pi _ fun n => measurable_cut1 (n + 1) (α n) u

theorem measurable_cutModes (α : ℕ → ℝ) : Measurable fun q : ℝ≥0 × (ℕ → HalfPath) => cutModes α q.1 q.2 :=
  measurable_pi_iff.2 fun n => (measurable_cutMode (n + 1) (α n)).comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- One mode: the "individual normal error". -/
theorem tv_one {N : ℕ} (hN : 0 < N) (α : ℝ) {u : ℝ≥0} (hu : 1 ≤ u) [IsProbabilityMeasure (mixMode N)] {B : Set (ℝ × HalfPath)} (hB : MeasurableSet B) :
    (gaussianReal 0 (2 / (N : ℝ)).toNNReal).prod (mixMode N) B ≤ (mixMode N).map (cutMode N α u) B +
      ENNReal.ofReal (3 * (N * |α| * Real.exp (-(N * (u : ℝ)))) + Real.exp (-(2 * N * (u : ℝ)))) := by
  rw [map_cutMode hN]
  refine prod_tv (fun B hB => ?_) hB
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  set s := √(2 / (N : ℝ)) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have s2 : s ^ 2 = 2 / N := Real.sq_sqrt (by positivity)
  set ε := Real.exp (-(2 * N * (u : ℝ))) with hε
  have ε0 : 0 < ε := Real.exp_pos _
  have ε1 : ε ≤ 1 / 2 := by
    have h1 : ε ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have hr : (((1 - ε).toNNReal : ℝ≥0) : ℝ) = 1 - ε := Real.coe_toNNReal _ (by linarith)
  have h := gauss_tv_scale (s := s) (b := α * Real.exp (-(N * (u : ℝ)))) (ρ := (1 - ε).toNNReal) (v := (2 / (N : ℝ)).toNNReal)
    (v' := (2 / N * (1 - ε)).toNNReal) s0 (by rw [← NNReal.coe_le_coe, hr]; push_cast; linarith) (by rw [← NNReal.coe_le_coe, hr]; push_cast; linarith)
    (by rw [s2]; exact Real.coe_toNNReal _ (by positivity))
    (by rw [s2, hr]; exact Real.coe_toNNReal _ (mul_nonneg (by positivity) (by linarith))) hB
  refine h.trans ?_
  gcongr
  · have h1 : 1 / s ≤ N := by
      rw [div_le_iff₀ s0]
      by_contra hc
      have hc : (N : ℝ) * s < 1 := not_le.1 hc
      have h3 : ((N : ℝ) * s) ^ 2 = 2 * N := by rw [mul_pow, s2]; field_simp
      have h4 : ((N : ℝ) * s) ^ 2 < 1 := by have := mul_pos hN0 s0; nlinarith
      linarith
    rw [abs_mul, Real.abs_exp, div_eq_mul_one_div]
    calc |α| * Real.exp (-(N * (u : ℝ))) * (1 / s) ≤ |α| * Real.exp (-(N * (u : ℝ))) * N := by gcongr
      _ = _ := by ring
  · rw [hr]; linarith

theorem exp_cube {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : 1 ≤ u) : N * Real.exp (-(N * u)) ≤ 17 * Real.exp (-u) / (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have h1 := Real.pow_div_factorial_le_exp (N : ℝ) (by linarith) 3
  have h2 : (N : ℝ) ^ 3 ≤ 6 * Real.exp N := by
    have : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this, div_le_iff₀ (by norm_num)] at h1; linarith
  have h3 : Real.exp (N : ℝ) * Real.exp (-(N * u)) ≤ Real.exp 1 * Real.exp (-u) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  rw [le_div_iff₀ (by positivity)]
  have h4 := Real.exp_one_lt_d9
  calc N * Real.exp (-(N * u)) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 * Real.exp (-(N * u)) := by ring
    _ ≤ 6 * Real.exp N * Real.exp (-(N * u)) := by gcongr
    _ = 6 * (Real.exp N * Real.exp (-(N * u))) := by ring
    _ ≤ 6 * (Real.exp 1 * Real.exp (-u)) := by gcongr
    _ ≤ _ := by nlinarith [Real.exp_pos (-u)]

/-- **The sum of the errors.** -/
theorem sum_err (α : ℕ → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    ∑' n : ℕ, ENNReal.ofReal (3 * (((n + 1 : ℕ) : ℝ) * |α n| * Real.exp (-(((n + 1 : ℕ) : ℝ) * u))) + Real.exp (-(2 * ((n + 1 : ℕ) : ℝ) * u))) ≤
      ENNReal.ofReal (51 * Real.exp (-2 * u)) + coefSize α * ENNReal.ofReal (51 * Real.exp (-u)) := by
  have h1 : ∀ n : ℕ, ENNReal.ofReal (3 * (((n + 1 : ℕ) : ℝ) * |α n| * Real.exp (-(((n + 1 : ℕ) : ℝ) * u))) + Real.exp (-(2 * ((n + 1 : ℕ) : ℝ) * u))) ≤
      ENNReal.ofReal (Real.exp (-2 * u)) * ENNReal.ofReal ((1 / 2) ^ n) + ‖α n‖ₑ / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal (51 * Real.exp (-u)) := by
    intro n
    have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have e : ‖α n‖ₑ / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 = ENNReal.ofReal (|α n| / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hp.le, ENNReal.ofReal_natCast, ← Real.enorm_eq_ofReal_abs]
    rw [e, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · have h2 : Real.exp (-2 * u) ≤ 1 / 2 := by
        have h3 : Real.exp (-2 * u) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        have h4 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
        linarith
      have h5 : Real.exp (-(2 * ((n + 1 : ℕ) : ℝ) * u)) = Real.exp (-2 * u) * Real.exp (-2 * u) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h2 n) (Real.exp_pos _).le
    · have h2 := mul_le_mul_of_nonneg_left (exp_cube n.succ_pos hu) (abs_nonneg (α n))
      calc _ = 3 * (|α n| * (((n + 1 : ℕ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * u)))) := by ring
        _ ≤ 3 * (|α n| * (17 * Real.exp (-u) / ((n + 1 : ℕ) : ℝ) ^ 2)) := by gcongr
        _ = _ := by ring
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  gcongr
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two, tsum_geometric_two, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-2 * u)])
  · exact le_rfl

/-- **`eq:outerr`** in total variation: the modes at and after the distance `u = T - l`. -/
theorem tv_modes (α : ℕ → ℝ) (T l : ℝ≥0) {B : Set ModeData} (hB : MeasurableSet B) :
    lawS B ≤ lawC α (T - l) B + outErr 51 (coefSize α) ((T : ℝ) - l) := by
  unfold outErr
  by_cases h : (T : ℝ) - l < 1
  · rw [ite_eq_left h]; exact prob_le_one.trans le_add_self
  rw [ite_eq_right h]
  have h1 := not_lt.1 h
  have e : ((T - l : ℝ≥0) : ℝ) = T - l := NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; linarith)
  have hu : 1 ≤ T - l := by rw [← NNReal.coe_le_coe, e]; exact h1
  rw [← min_add_add_left]
  refine le_min (prob_le_one.trans le_add_self) ?_
  refine (pi_tv (fun n B hB => tv_one n.succ_pos (α n) hu hB) hB).trans ?_
  unfold lawC
  gcongr
  rw [e]
  exact sum_err α h1

theorem measurable_outErr (C : ℝ) (A : ℝ≥0∞) : Measurable (outErr C A) := by
  unfold outErr
  exact Measurable.ite measurableSet_Iio measurable_const (by fun_prop)

/-- The data beyond the cut: radial data, and the modes seen from the point `l` before the hit. -/
def withModes (α : ℕ → ℝ) (l : ℝ≥0) (p : RadData × (ℕ → HalfPath)) : RadData × ModeData := (p.1, cutModes α (p.1.1.1 - l) p.2)

theorem measurable_withModes (α : ℕ → ℝ) (l : ℝ≥0) : Measurable (withModes α l) := by
  have h : Measurable fun p : RadData × (ℕ → HalfPath) => (p.1.1.1 - l, p.2) := (measurable_fst.fst.fst.sub_const l).prodMk measurable_snd
  exact measurable_fst.prodMk ((measurable_cutModes α).comp h)

/-- **The coupling of the data**: the radial data are the same, the modes differ with the probability `outErr`. -/
theorem couple_data (α : ℕ → ℝ) (l : ℝ≥0) (R : Measure RadData) [IsProbabilityMeasure R] :
    ∃ j : Measure ((RadData × ModeData) × (RadData × ModeData)), IsProbabilityMeasure j ∧
      j.map Prod.fst = (R.prod modesLaw).map (withModes α l) ∧ j.map Prod.snd = R.prod lawS ∧
      ∀ B : Set RadData, MeasurableSet B → j {p | p.1.1 ∈ B ∧ ((p.1.1.1.1 : ℝ) - l < 1 ∨ p.1 ≠ p.2)} ≤
        ∫⁻ p in {p | p.1.1 ∈ B}, outErr 51 (coefSize α) ((p.1.1.1.1 : ℝ) - l) ∂j := by
  have mw := measurable_withModes α l
  let K : Kernel RadData ModeData := (Kernel.id ×ₖ Kernel.const RadData modesLaw).map fun p => (withModes α l p).2
  have eK : ∀ e, K e = lawC α (e.1.1 - l) := fun e => by
    have m1 : Measurable fun a : ℕ → HalfPath => (e, a) := measurable_prodMk_left
    show ((Kernel.id ×ₖ Kernel.const RadData modesLaw).map fun p => (withModes α l p).2) e = _
    rw [Kernel.map_apply _ mw.snd, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod, Measure.map_map mw.snd m1, ← map_cutModes]
    rfl
  have : IsMarkovKernel K := ⟨fun e => by rw [eK]; infer_instance⟩
  obtain ⟨θ, hθ, h1, h2, h3⟩ := exists_max_coupling (Kernel.const RadData lawS) K
  have mF : Measurable fun p : RadData × (ModeData × ModeData) => ((p.1, p.2.2), (p.1, p.2.1)) :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk (measurable_fst.prodMk measurable_snd.fst)
  refine ⟨(R ⊗ₘ θ).map fun p => ((p.1, p.2.2), (p.1, p.2.1)), inferInstance, ?_, ?_, fun B hB => ?_⟩
  · rw [Measure.map_map measurable_fst mF]
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have m1 : Measurable fun p : RadData × (ModeData × ModeData) => F (p.1, p.2.2) := hF.comp (measurable_fst.prodMk measurable_snd.snd)
    have m2 : Measurable fun p : RadData × (ℕ → HalfPath) => F (withModes α l p) := hF.comp mw
    rw [lintegral_map hF (measurable_fst.comp mF), lintegral_map hF mw, lintegral_prod _ m2.aemeasurable]
    refine (Measure.lintegral_compProd m1).trans (lintegral_congr fun e => ?_)
    have m3 : Measurable fun y : ModeData => F (e, y) := hF.comp measurable_prodMk_left
    have m4 : Measurable (cutModes α (e.1.1 - l)) := (measurable_cutModes α).comp measurable_prodMk_left
    rw [← lintegral_map (f := fun y => F (e, y)) (g := Prod.snd) m3 measurable_snd, h2, eK, ← map_cutModes, lintegral_map m3 m4]
    rfl
  · rw [Measure.map_map measurable_snd mF]
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have m1 : Measurable fun p : RadData × (ModeData × ModeData) => F (p.1, p.2.1) := hF.comp (measurable_fst.prodMk measurable_snd.fst)
    rw [lintegral_map hF (measurable_snd.comp mF), lintegral_prod _ hF.aemeasurable]
    refine (Measure.lintegral_compProd m1).trans (lintegral_congr fun e => ?_)
    have m3 : Measurable fun y : ModeData => F (e, y) := hF.comp measurable_prodMk_left
    rw [← lintegral_map (f := fun y => F (e, y)) (g := Prod.fst) m3 measurable_fst, h1, Kernel.const_apply]
  · have hd : Measurable fun e : RadData => (e.1.1 : ℝ) - l := (measurable_coe_nnreal_real.comp measurable_fst.fst).sub_const _
    have hT : Measurable fun e : RadData => outErr 51 (coefSize α) ((e.1.1 : ℝ) - l) := (measurable_outErr _ _).comp hd
    have hT' : Measurable fun p : (RadData × ModeData) × (RadData × ModeData) => outErr 51 (coefSize α) ((p.1.1.1.1 : ℝ) - l) :=
      hT.comp measurable_fst.fst
    have hS : MeasurableSet {p : (RadData × ModeData) × (RadData × ModeData) | p.1.1 ∈ B} := measurable_fst.fst hB
    have hS' : MeasurableSet {p : RadData × (ModeData × ModeData) | p.1 ∈ B} := measurable_fst hB
    have hN : MeasurableSet {p : (RadData × ModeData) × (RadData × ModeData) | p.1.1 ∈ B ∧ ((p.1.1.1.1 : ℝ) - l < 1 ∨ p.1 ≠ p.2)} :=
      hS.inter ((measurableSet_lt (hd.comp measurable_fst.fst) measurable_const).union (measurableSet_eq_fun measurable_fst measurable_snd).compl)
    rw [Measure.map_apply mF hN, setLIntegral_map hS hT' mF, Measure.compProd_apply (mF hN)]
    have hI : Measurable fun p : RadData × (ModeData × ModeData) =>
        ({p | p.1 ∈ B} : Set (RadData × (ModeData × ModeData))).indicator (fun p => outErr 51 (coefSize α) ((p.1.1.1 : ℝ) - l)) p :=
      (hT.comp measurable_fst).indicator hS'
    refine le_trans ?_ (((Measure.lintegral_compProd hI).symm.trans (lintegral_indicator hS' _)).le)
    refine lintegral_mono fun e => ?_
    by_cases he : e ∈ B
    · have e1 : ∀ q : ModeData × ModeData, ({p | p.1 ∈ B} : Set (RadData × (ModeData × ModeData))).indicator
          (fun p => outErr 51 (coefSize α) ((p.1.1.1 : ℝ) - l)) (e, q) = outErr 51 (coefSize α) ((e.1.1 : ℝ) - l) := fun q =>
          indicator_of_mem (show (e, q) ∈ ({p | p.1 ∈ B} : Set (RadData × (ModeData × ModeData))) from he) _
      simp only [e1]
      rw [lintegral_const, measure_univ, mul_one]
      by_cases h1 : (e.1.1 : ℝ) - l < 1
      · unfold outErr; rw [ite_eq_left h1]; exact prob_le_one
      refine le_trans (measure_mono fun q hq => ?_) (h3 e _ fun B hB => ?_)
      · exact fun h => (hq.2.resolve_left h1) (Prod.ext rfl h.symm)
      · rw [Kernel.const_apply, eK]; exact tv_modes α _ _ hB
    · refine (measure_mono_null (fun q hq => ?_) measure_empty).le.trans zero_le
      exact he hq.1

end MoT.S06P6
