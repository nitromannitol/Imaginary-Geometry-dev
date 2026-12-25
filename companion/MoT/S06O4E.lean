import MoT.S06O4A
import MoT.S06O4D
import MoT.S03F5F

/-!
# 6.O4, part E: tests to the left of the cut which read the harmonic continuation
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open S06O2 (Ver Hor chi wave prodTest prodTest_apply pt2 rho)
open Anc6 (rightStrip modeTest IsMode GoodModes fresh known decay)

/-! ## The vertical profile -/

/-- `∫ χ_l c_n cos (n y) dy`. -/
def ms (n l : ℕ) : ℝ := ∫ y, chi l y * wave n y

theorem ms_eq (n l : ℕ) : ms n l = (if n = 0 then 1 / π else 2 / π) * S03F5.J l 0 n := by
  rw [← S03F5.J_line, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [wave, S03F5.vCut_eq, Nat.cast_zero, zero_mul, Real.cos_zero, one_mul]; ring

theorem ms_lim (n : ℕ) : Tendsto (ms n) atTop (𝓝 (if n = 0 then 1 else 0)) := by
  have h := (S03F5.J_lim 0 n).const_mul (if n = 0 then 1 / π else 2 / π)
  have hp := Real.pi_pos.ne'
  have e : (if n = 0 then 1 / π else 2 / π) * (if 0 = n then (if n = 0 then π else π / 2) else 0) =
      if n = 0 then 1 else 0 := by
    by_cases h0 : n = 0
    · subst h0; simp [hp]
    · simp [h0, Ne.symm h0]
  rw [e] at h
  exact h.congr fun l => (ms_eq n l).symm

theorem ms_abs (n l : ℕ) : |ms n l| ≤ π := by
  have e : ms n l = ∫ y in Ioo 0 π, chi l y * wave n y := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [← S03F5.vCut_eq, S03F5.vCut_out l hy, zero_mul]
  rw [e, ← Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) π) (C := 1)
    (f := fun y => chi l y * wave n y) (by simp) (fun y _ => S06O2.abs_cut_le n l y)
  simpa [Real.pi_pos.le] using this

theorem ms_zero_pos (l : ℕ) : 0 < ms 0 l := by
  have hc : Continuous fun y => chi l y * wave 0 y := S06O2.cont_cut 0 l
  have h0 : ∀ y, 0 ≤ chi l y * wave 0 y := fun y =>
    mul_nonneg (S06O2.chi_nonneg l y) (by simp [wave, Real.pi_pos.le])
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ h0 (x := π / 2) ?_
  · refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := π)) fun y hy => ?_
    rw [← S03F5.vCut_eq, S03F5.vCut_out l fun h => hy ⟨h.1.le, h.2.le⟩, zero_mul]
  · have h1 : ((1 : ℝ) / 2) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 := Real.pi_gt_three
    have h2 : chi l (π / 2) = 1 := S06O2.chi_one l (by linarith) (by linarith)
    rw [h2]; simp [wave, Real.pi_ne_zero]

/-- The coefficient of the constant mode, corrected so that the total mass is that of `φ`. -/
def c0 (φ : ℂ → ℝ) (N l : ℕ) : ℝ := (cf φ 0 - ∑ n ∈ Finset.range N, cf φ (n + 1) * ms (n + 1) l) / ms 0 l

/-- The vertical profile: a truncation of `swept φ` with the mass of `φ`. -/
def prof (φ : ℂ → ℝ) (N l : ℕ) (y : ℝ) : ℝ :=
  c0 φ N l * (chi l y * wave 0 y) + ∑ n ∈ Finset.range N, cf φ (n + 1) * (chi l y * wave (n + 1) y)

theorem prof_eq (φ : ℂ → ℝ) (N l : ℕ) (y : ℝ) :
    prof φ N l y = chi l y * (c0 φ N l * wave 0 y + ∑ n ∈ Finset.range N, cf φ (n + 1) * wave (n + 1) y) := by
  unfold prof
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun n _ => by ring

theorem prof_ver (φ : ℂ → ℝ) (N l : ℕ) : Ver (prof φ N l) := by
  refine ⟨?_, (1 / 2) ^ (l + 1), by positivity, fun y hy => ?_⟩
  · unfold prof
    exact (contDiff_const.mul (S06O2.ver_chi l 0).smooth).add
      (ContDiff.sum fun n _ => contDiff_const.mul (S06O2.ver_chi l (n + 1)).smooth)
  · rw [prof_eq, S06O2.chi_edge l (hy.imp le_of_lt le_of_lt), zero_mul]

theorem int_cut (n l : ℕ) : Integrable fun y => chi l y * wave n y := by
  refine (S06O2.cont_cut n l).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := π)) fun y hy => ?_
  rw [← S03F5.vCut_eq, S03F5.vCut_out l fun h => hy ⟨h.1.le, h.2.le⟩, zero_mul]

theorem prof_int (φ : ℂ → ℝ) (N l : ℕ) : ∫ y, prof φ N l y = cf φ 0 := by
  unfold prof
  rw [integral_add ((int_cut 0 l).const_mul _) (integrable_finsetSum _ fun n _ => (int_cut (n + 1) l).const_mul _),
    integral_finsetSum _ fun n _ => (int_cut (n + 1) l).const_mul _]
  simp only [integral_const_mul]
  have h := (ms_zero_pos l).ne'
  show c0 φ N l * ms 0 l + ∑ n ∈ Finset.range N, cf φ (n + 1) * ms (n + 1) l = _
  unfold c0; field_simp; ring

section
variable (φ : Test rightStrip)

theorem c0_lim : Tendsto (fun j : ℕ × ℕ => c0 φ j.1 j.2) (atTop ×ˢ atTop) (𝓝 (cf φ 0)) := by
  obtain ⟨a, ha0, ha⟩ := test_left φ
  have h1 : Tendsto (fun j : ℕ × ℕ => ∑' n : ℕ, if n < j.1 then cf φ (n + 1) * ms (n + 1) j.2 else 0)
      (atTop ×ˢ atTop) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => (∫ z, |φ z|) * Real.exp (-a) ^ (n + 1) * π)
      (((summable_nat_add_iff 1).2 (summable_cf ha0 ha)).mul_right π) (fun n => ?_) (Eventually.of_forall fun j n => ?_)
    · have h2 : Tendsto (fun j : ℕ × ℕ => cf φ (n + 1) * ms (n + 1) j.2) (atTop ×ˢ atTop) (𝓝 0) := by
        simpa using ((ms_lim (n + 1)).comp tendsto_snd).const_mul (cf φ (n + 1))
      refine h2.congr' ?_
      filter_upwards [tendsto_fst.eventually (eventually_gt_atTop n)] with j hj
      exact (ite_eq_left hj).symm
    · have h3 : 0 ≤ (∫ z, |φ z|) * Real.exp (-a) ^ (n + 1) * π := by have := Real.pi_pos; positivity
      split_ifs
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (cf_le ha _) (ms_abs _ _) (abs_nonneg _) (by positivity)
      · simpa using h3
  rw [tsum_zero] at h1
  have h2 : ∀ j : ℕ × ℕ, (∑' n : ℕ, if n < j.1 then cf φ (n + 1) * ms (n + 1) j.2 else 0) =
      ∑ n ∈ Finset.range j.1, cf φ (n + 1) * ms (n + 1) j.2 := fun j => by
    rw [tsum_eq_sum (s := Finset.range j.1) fun n hn => ite_eq_right (by simpa using hn)]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.1 hn)
  simp only [h2] at h1
  have h3 : Tendsto (fun j : ℕ × ℕ => ms 0 j.2) (atTop ×ˢ atTop) (𝓝 1) := by
    simpa [Function.comp_def] using (ms_lim 0).comp tendsto_snd
  have h4 := ((tendsto_const_nhds (x := cf φ 0)).sub h1).div h3 one_ne_zero
  rw [sub_zero, div_one] at h4
  exact h4

theorem part_eq (N : ℕ) (y : ℝ) : ∑ n ∈ Finset.range N, cf φ (n + 1) * wave (n + 1) y =
    (∑ n ∈ Finset.range (N + 1), cf φ n * wave n y) - cf φ 0 * wave 0 y := by
  rw [Finset.sum_range_succ']; ring

/-- The profiles converge to the swept density, jointly in the number of modes and the cutoff. -/
theorem prof_lim {y : ℝ} (hy : y ∈ Ioo 0 π) :
    Tendsto (fun j : ℕ × ℕ => prof φ j.1 j.2 y) (atTop ×ˢ atTop) (𝓝 (swept φ y)) := by
  simp only [prof_eq, part_eq]
  have h1 : Tendsto (fun j : ℕ × ℕ => chi j.2 y) (atTop ×ˢ atTop) (𝓝 1) := (S03F5.vCut_lim hy).comp tendsto_snd
  have h2 : Tendsto (fun j : ℕ × ℕ => ∑ n ∈ Finset.range (j.1 + 1), cf φ n * wave n y) (atTop ×ˢ atTop)
      (𝓝 (swept φ y)) := (((swept_unif φ).tendsto_at y).comp (tendsto_add_atTop_nat 1)).comp tendsto_fst
  have := h1.mul (((c0_lim φ).mul_const (wave 0 y)).add (h2.sub_const (cf φ 0 * wave 0 y)))
  simpa using this

theorem prof_bdd : ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ × ℕ in atTop ×ˢ atTop, ∀ y, |prof φ j.1 j.2 y| ≤ B := by
  obtain ⟨B, hB, -, h⟩ := swept_bdd φ
  refine ⟨|cf φ 0| + 1 + (B + |cf φ 0|), by positivity, ?_⟩
  filter_upwards [(c0_lim φ).abs.eventually (eventually_lt_nhds (lt_add_one _))] with j hj y
  rw [prof_eq, part_eq, abs_mul, abs_of_nonneg (S06O2.chi_nonneg _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (S06O2.chi_le_one _ _)).trans ?_
  have h0 : ∀ c : ℝ, |c * wave 0 y| ≤ |c| := fun c => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (S06O2.abs_wave_le 0 y)
  refine (abs_add_le _ _).trans (add_le_add ((h0 _).trans hj.le) ?_)
  exact (abs_sub _ _).trans (add_le_add (h _ _) (h0 _))

/-! ## The tests -/

/-- The test left of the cut. -/
def back (N k l : ℕ) : Test quantumStrip := prodTest (hat k) (prof φ N l)

theorem back_apply (N k l : ℕ) (z : ℂ) : back φ N k l z = hat k z.re * prof φ N l z.im :=
  prodTest_apply (hat_hor k) (prof_ver φ N l) z

/-- `φ` minus the test left of the cut: a test of mass zero. -/
def diffT (N k l : ℕ) : Test quantumStrip := asTest quantumStrip φ - back φ N k l

theorem ext_apply (z : ℂ) : asTest quantumStrip φ z = φ z := S03F1.asTest_apply S03F5.right_le φ z

theorem diffT_apply (N k l : ℕ) (z : ℂ) : diffT φ N k l z = φ z - back φ N k l z := by
  show asTest quantumStrip φ z - back φ N k l z = _
  rw [ext_apply]

theorem cf_zero : cf φ 0 = ∫ z, φ z := by unfold cf; simp

theorem back_int (N k l : ℕ) : ∫ z, back φ N k l z = ∫ z, φ z := by
  simp only [back_apply]
  rw [S03F5.int_re_im, prof_int, cf_zero]
  have : ∫ x, hat k x = 1 := by
    unfold hat; rw [integral_sub_left_eq_self (rho k) volume 0, S06O2.integral_rho]
  rw [this, one_mul]

theorem diffT_int (N k l : ℕ) : ∫ z, diffT φ N k l z = 0 := by
  simp only [diffT_apply]
  rw [integral_sub (test_int φ) (test_int _), back_int, sub_self]

/-! ## The limits of a field with modes -/

theorem hat_mode (n l k : ℕ) :
    prodTest (hat k) (fun y => chi l y * wave n y) = asTest quantumStrip (modeTest n l (hat k)) := by
  unfold prodTest
  congr 1
  funext z
  simp only [modeTest, wave, S03F5.vCut_eq]; ring

theorem back_lin (H : Fld quantumStrip) (N k l : ℕ) : H (back φ N k l) =
    c0 φ N l * H (asTest quantumStrip (modeTest 0 l (hat k))) +
      ∑ n ∈ Finset.range N, cf φ (n + 1) * H (asTest quantumStrip (modeTest (n + 1) l (hat k))) := by
  have e : back φ N k l = c0 φ N l • asTest quantumStrip (modeTest 0 l (hat k)) +
      ∑ n ∈ Finset.range N, cf φ (n + 1) • asTest quantumStrip (modeTest (n + 1) l (hat k)) := by
    refine S06O2.test_ext fun z => ?_
    have h2 : ∀ (s : Finset ℕ) (f : ℕ → Test quantumStrip), (∑ n ∈ s, f n : Test quantumStrip) z = ∑ n ∈ s, f n z := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    show _ = c0 φ N l * (asTest quantumStrip (modeTest 0 l (hat k)) z) + (∑ n ∈ Finset.range N, _ : Test quantumStrip) z
    rw [h2, back_apply]
    simp only [← hat_mode]
    have h3 : ∀ n, (cf φ (n + 1) • prodTest (hat k) fun y => chi l y * wave (n + 1) y : Test quantumStrip) z =
        cf φ (n + 1) * (hat k z.re * (chi l z.im * wave (n + 1) z.im)) := fun n => by
      rw [← prodTest_apply (hat_hor k) (S06O2.ver_chi l (n + 1)) z]; rfl
    simp only [h3]
    rw [prodTest_apply (hat_hor k) (S06O2.ver_chi l 0) z, prof, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun n _ => by ring
  rw [e, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem hat_lim {a : ℝ → ℝ} (ha : Continuous a) : Tendsto (fun k => ∫ x, a x * hat k x) atTop (𝓝 (a 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 ha.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun k hk => ?_⟩
  have h1 : ∫ x, a x * hat k x = ∫ s, rho k s * a (0 - s) := by
    rw [← integral_sub_left_eq_self (fun x => a x * hat k x) volume 0]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hat, sub_sub_cancel]; ring
  have h2 := S06O2.rho_avg (k := k) (f := fun s => a (0 - s)) (c := a 0) (ε := ε / 2)
    (ha.comp (continuous_const.sub continuous_id)) fun s hs hs' => by
      have h3 : dist (0 - s) 0 < δ := by
        rw [Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_of_pos hs]
        exact (hs'.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)).trans hN
      have h4 := hd h3
      rw [Real.dist_eq] at h4; exact h4.le
  rw [Real.dist_eq, h1]; linarith

/-- The sum over the modes at the cut is the harmonic continuation. -/
theorem decay_sum {H : Fld quantumStrip} (hH : GoodModes H) :
    HasSum (fun n : ℕ => cf φ (n + 1) * Anc6.mode (n + 1) H 0) (∫ z, decay H 0 z * φ z) := by
  obtain ⟨C, hC0, hC⟩ := S03F5.cut_growth hH
  obtain ⟨δ, hδ, hl⟩ := test_left φ
  have h1 := hasSum_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun m z => S03F5.dec H m z.re * Real.cos (((m + 1 : ℕ) : ℝ) * z.im) * φ z)
    (f := fun z => decay H 0 z * φ z) (fun m z => S03F5.bdC C δ m * |φ z|)
    (fun m => ((S03F5.term_cont H m).mul φ.contDiff.continuous).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun z => by
      by_cases hz : φ z = 0
      · simp [hz]
      · rw [norm_mul, Real.norm_eq_abs (φ z)]
        exact mul_le_mul_of_nonneg_right (S03F5.term_le hC0 hC (hl _ hz) m) (abs_nonneg _))
    (Eventually.of_forall fun z => (S03F5.bdC_sum C hδ).mul_right _)
    (by simp only [tsum_mul_right]; exact (test_int φ).abs.const_mul _)
    (Eventually.of_forall fun z => by
      by_cases hz : φ z = 0
      · simp only [hz, mul_zero]; exact hasSum_zero
      · rw [S03F5.decay_eq]
        exact ((S03F5.bdC_sum C hδ).of_norm_bounded fun m => S03F5.term_le hC0 hC (hl _ hz) m).hasSum.mul_right _)
  refine h1.congr_fun fun n => ?_
  unfold cf S03F5.dec
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e : -((n + 1 : ℕ) : ℝ) * z.re = -(((n + 1 : ℕ) : ℝ) * z.re) := by ring
  simp only [e]; ring

/-- **The pairing with the tests `diffT` tends to the pairing of `fresh d H`** (plus `d ∫ x φ`), first in the
cutoff, then in the width, then in the number of modes. -/
theorem fresh_lim {H : Fld quantumStrip} (hH : GoodModes H) (d : ℝ) :
    ∃ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), (∀ N k, Tendsto (fun l => H (diffT φ N k l)) atTop (𝓝 (a N k))) ∧
      (∀ N, Tendsto (a N) atTop (𝓝 (b N))) ∧
      Tendsto b atTop (𝓝 (fresh d H φ + d * ∫ z : ℂ, z.re * φ z)) := by
  have hs : ∀ (N : ℕ) (f : ℕ → ℝ), cf φ 0 * f 0 + ∑ n ∈ Finset.range N, cf φ (n + 1) * f (n + 1) =
      ∑ n ∈ Finset.range (N + 1), cf φ n * f n := fun N f => by rw [Finset.sum_range_succ', add_comm]
  refine ⟨fun N k => H (asTest quantumStrip φ) - ∑ n ∈ Finset.range (N + 1), cf φ n * ∫ x, Anc6.mode n H x * hat k x,
    fun N => H (asTest quantumStrip φ) - ∑ n ∈ Finset.range (N + 1), cf φ n * Anc6.mode n H 0, fun N k => ?_, fun N => ?_, ?_⟩
  · have h1 : ∀ n, Tendsto (fun l => H (asTest quantumStrip (modeTest n l (hat k)))) atTop
        (𝓝 (∫ x, Anc6.mode n H x * hat k x)) := fun n => (hH.exist n).2 _ (hat_hor k).smooth (hat_hor k).cpt
    have h2 : Tendsto (fun l => c0 φ N l) atTop (𝓝 (cf φ 0)) := by
      have h3 : Tendsto (fun l => ∑ n ∈ Finset.range N, cf φ (n + 1) * ms (n + 1) l) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.range N) fun n _ => (ms_lim (n + 1)).const_mul (cf φ (n + 1))
        simpa using this
      have h5 : Tendsto (ms 0) atTop (𝓝 1) := by simpa using ms_lim 0
      have h4 := ((tendsto_const_nhds (x := cf φ 0)).sub h3).div h5 one_ne_zero
      rw [sub_zero, div_one] at h4
      exact h4
    have h4 := (h2.mul (h1 0)).add (tendsto_finsetSum (Finset.range N) fun n _ => (h1 (n + 1)).const_mul (cf φ (n + 1)))
    rw [hs N fun n => ∫ x, Anc6.mode n H x * hat k x] at h4
    refine (tendsto_const_nhds.sub h4).congr fun l => ?_
    rw [diffT, map_sub, back_lin]
  · exact tendsto_const_nhds.sub (tendsto_finsetSum _ fun n _ => (hat_lim (hH.exist n).1).const_mul _)
  · have h1 := ((decay_sum φ hH).tendsto_sum_nat).const_add (cf φ 0 * Anc6.mode 0 H 0)
    simp only [hs _ fun n => Anc6.mode n H 0] at h1
    have h2 := (tendsto_const_nhds (x := H (asTest quantumStrip φ))).sub h1
    suffices hh : fresh d H φ + d * ∫ z : ℂ, z.re * φ z =
        H (asTest quantumStrip φ) - (cf φ 0 * Anc6.mode 0 H 0 + ∫ z, decay H 0 z * φ z) by rw [hh]; exact h2
    have e1 : fresh d H φ = H (asTest quantumStrip φ) - ∫ z, known d H z * φ z := by
      show restrictField rightStrip H φ - regular rightStrip (known d H) φ = _
      rw [Lib.N2_3R.restrictField_apply S03F5.right_le, Lib.N25_2.regular_apply (S03F5.known_loc hH d)]
    have i0 : Integrable fun z : ℂ => z.re * φ z :=
      (Complex.continuous_re.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have i2 : Integrable fun z : ℂ => decay H 0 z * φ z := by
      have hc : ContinuousOn (fun z => decay H 0 z * φ z) (tsupport (φ : ℂ → ℝ)) :=
        ((S03F5.decay_cont hH).mono fun z hz => by
          have h4 : z ∈ points rightStrip := φ.tsupport_subset hz
          rw [S03F5.points_right] at h4; exact h4.2).mul φ.contDiff.continuous.continuousOn
      exact (integrableOn_iff_integrable_of_support_subset fun z hz => subset_tsupport _ (right_ne_zero_of_mul (a := decay H 0 z) hz)).1
        (hc.integrableOn_compact φ.hasCompactSupport.isCompact)
    have e2 : ∫ z, known d H z * φ z = cf φ 0 * Anc6.mode 0 H 0 + d * (∫ z : ℂ, z.re * φ z) + ∫ z, decay H 0 z * φ z := by
      have e3 : ∀ z, known d H z * φ z = (φ z * Anc6.mode 0 H 0 + d * (z.re * φ z)) + decay H 0 z * φ z := fun z => by
        unfold known; ring
      simp only [e3]
      have i1 : Integrable fun z => φ z * Anc6.mode 0 H 0 + d * (z.re * φ z) :=
        ((test_int φ).mul_const _).add (i0.const_mul d)
      rw [integral_add i1 i2, integral_add ((test_int φ).mul_const _)
        (i0.const_mul d), integral_mul_const, integral_const_mul, cf_zero]
    rw [e1, e2]; ring

end

end MoT.S06O4
