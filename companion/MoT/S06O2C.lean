import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# O2, part C: chaining for a continuous Gaussian process on an interval
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- `X` is centered Gaussian with variance at most `s²`. -/
def SubG (P : Measure Ω) (X : Ω → ℝ) (s : ℝ) : Prop :=
  AEMeasurable X P ∧ ∃ v : ℝ≥0, (v : ℝ) ≤ s ^ 2 ∧ P.map X = gaussianReal 0 v

theorem SubG.mono {X : Ω → ℝ} {s t : ℝ} (h : SubG P X s) (hs : 0 ≤ s) (hst : s ≤ t) : SubG P X t := by
  obtain ⟨h0, v, hv, h1⟩ := h
  exact ⟨h0, v, hv.trans (by gcongr), h1⟩

theorem lintegral_exp_gauss (v : ℝ≥0) (hv : (v : ℝ) ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp |x|) ∂gaussianReal 0 v ≤ 4 := by
  have h1 : ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂gaussianReal 0 v = ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) := by
    intro t
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t) (ae_of_all _ fun x => (Real.exp_pos _).le)]
    have : ∫ x, Real.exp (t * x) ∂gaussianReal 0 v = Real.exp (0 * t + v * t ^ 2 / 2) :=
      mgf_gaussianReal (p := gaussianReal 0 v) (X := id) (μ := 0) (v := v) (by simp) t
    rw [this, zero_mul, zero_add]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp |x|) ∂gaussianReal 0 v
      ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (1 * x)) + ENNReal.ofReal (Real.exp ((-1) * x))) ∂gaussianReal 0 v := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
        · simp only [one_mul]; linarith [Real.exp_pos (-1 * x)]
        · simp only [neg_one_mul]; linarith [Real.exp_pos (1 * x)]
    _ = ENNReal.ofReal (Real.exp (v / 2)) + ENNReal.ofReal (Real.exp (v / 2)) := by
        rw [lintegral_add_left (by fun_prop), h1, h1]; norm_num
    _ ≤ 2 + 2 := by
        have : Real.exp (v / 2) ≤ 2 := by
          have h2 : Real.exp (v / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
          have h3 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
            linarith [Real.exp_one_lt_d9]
          exact h2.trans ((abs_le_of_sq_le_sq' h3 (by norm_num)).2)
        have h4 : ENNReal.ofReal (Real.exp (v / 2)) ≤ 2 := by
          rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal this
        gcongr
    _ = 4 := by norm_num

/-- `E max |g_i| ≤ s (m + 4 c)` for `c 2^m` Gaussian variables: no logarithm is optimized. -/
theorem lintegral_max_le {ι : Type} (I : Finset ι) {g : ι → Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hg : ∀ i ∈ I, SubG P (g i) s) (c m : ℕ) (hI : I.card ≤ c * 2 ^ m) [IsProbabilityMeasure P] :
    ∫⁻ ω, ⨆ i ∈ I, ‖g i ω‖ₑ ∂P ≤ ENNReal.ofReal (s * (m + 4 * c)) := by
  have hpt : ∀ ω, (⨆ i ∈ I, ‖g i ω‖ₑ) ≤ ENNReal.ofReal (s * m) +
      ∑ i ∈ I, ENNReal.ofReal (s * (2 ^ m)⁻¹) * ENNReal.ofReal (Real.exp |s⁻¹ * g i ω|) := fun ω => by
    refine iSup₂_le fun i hi => ?_
    refine le_trans ?_ (add_le_add_right (Finset.single_le_sum
      (f := fun i => ENNReal.ofReal (s * (2 ^ m)⁻¹) * ENNReal.ofReal (Real.exp |s⁻¹ * g i ω|)) (fun _ _ => zero_le) hi) _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |g i ω| = s * |s⁻¹ * g i ω| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hs), mul_inv_cancel_left₀ hs.ne']
    set a := |s⁻¹ * g i ω|
    have h2 : a - m * Real.log 2 + 1 ≤ Real.exp (a - m * Real.log 2) := Real.add_one_le_exp _
    have h3 : Real.exp (a - m * Real.log 2) = (2 ^ m)⁻¹ * Real.exp a := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, mul_comm (m : ℝ), Real.exp_mul, Real.exp_log two_pos,
        Real.rpow_natCast, mul_comm]
    have h4 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])
    rw [h1, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    rw [← h3]; linarith
  have hexp : ∀ i ∈ I, ∫⁻ ω, ENNReal.ofReal (Real.exp |s⁻¹ * g i ω|) ∂P ≤ 4 := fun i hi => by
    obtain ⟨hm, v, hv, hl⟩ := hg i hi
    have h1 : P.map (fun ω => s⁻¹ * g i ω) = gaussianReal 0 (⟨s⁻¹ ^ 2, sq_nonneg _⟩ * v) := by
      have := gaussianReal_map_const_mul (μ := 0) (v := v) s⁻¹
      rw [← hl, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm, mul_zero] at this
      exact this
    have h2 := lintegral_exp_gauss (⟨s⁻¹ ^ 2, sq_nonneg _⟩ * v) (by
      show s⁻¹ ^ 2 * (v : ℝ) ≤ 1
      rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]; exact hv)
    rw [← h1, lintegral_map' (by fun_prop) (hm.const_mul _)] at h2
    exact h2
  calc ∫⁻ ω, ⨆ i ∈ I, ‖g i ω‖ₑ ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (s * m) +
          ∑ i ∈ I, ENNReal.ofReal (s * (2 ^ m)⁻¹) * ENNReal.ofReal (Real.exp |s⁻¹ * g i ω|)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (s * m) +
          ∑ i ∈ I, ENNReal.ofReal (s * (2 ^ m)⁻¹) * ∫⁻ ω, ENNReal.ofReal (Real.exp |s⁻¹ * g i ω|) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        have hme : ∀ i ∈ I, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp |s⁻¹ * g i ω|)) P := fun i hi => by
          have := (hg i hi).1
          exact (Real.measurable_exp.comp_aemeasurable (this.const_mul _).abs).ennreal_ofReal
        rw [lintegral_finsetSum' _ fun i hi => (hme i hi).const_mul _]
        exact Finset.sum_congr rfl fun i hi => lintegral_const_mul'' _ (hme i hi)
    _ ≤ ENNReal.ofReal (s * m) + ∑ i ∈ I, ENNReal.ofReal (s * (2 ^ m)⁻¹) * 4 := by
        gcongr with i hi; exact hexp i hi
    _ ≤ ENNReal.ofReal (s * m) + ENNReal.ofReal (s * (4 * c)) := by
        gcongr
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (I.card : ℝ) ≤ c * 2 ^ m := by exact_mod_cast hI
        calc (I.card : ℝ) * (s * (2 ^ m)⁻¹ * 4) ≤ c * 2 ^ m * (s * (2 ^ m)⁻¹ * 4) := by gcongr
          _ = s * (4 * c) := by field_simp
    _ = ENNReal.ofReal (s * (m + 4 * c)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]

/-- The dyadic point of depth `m` to the left of `x ∈ [j, j+1]`. -/
def dy (j : ℝ) (m : ℕ) (i : ℕ) : ℝ := j + i / 2 ^ m

theorem enorm_le_chain {f : ℝ → ℝ} (hf : Continuous f) (j : ℝ) (m₀ : ℕ) {x : ℝ} (hx : x ∈ Icc j (j + 1)) :
    ‖f x‖ₑ ≤ (⨆ i ∈ Finset.range (2 ^ m₀ + 1), ‖f (dy j m₀ i)‖ₑ) +
      ∑' m : ℕ, ⨆ i ∈ Finset.range (2 ^ (m₀ + m) + 1), ‖f (dy j (m₀ + m + 1) (2 * i + 1)) - f (dy j (m₀ + m) i)‖ₑ := by
  set u := x - j
  have hu0 : 0 ≤ u := by simp only [u]; linarith [hx.1]
  have hu1 : u ≤ 1 := by simp only [u]; linarith [hx.2]
  let n : ℕ → ℕ := fun m => ⌊2 ^ m * u⌋₊
  have hn : ∀ m, n m ∈ Finset.range (2 ^ m + 1) := fun m => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_right (by positivity) hu1
  have hstep : ∀ m, n (m + 1) = 2 * n m ∨ n (m + 1) = 2 * n m + 1 := fun m => by
    have h1 : (n m : ℝ) ≤ 2 ^ m * u := Nat.floor_le (by positivity)
    have h2 : 2 ^ m * u < n m + 1 := Nat.lt_floor_add_one _
    have h3 : 2 * n m ≤ n (m + 1) := Nat.le_floor (by push_cast; rw [pow_succ]; linarith)
    have h4 : n (m + 1) < 2 * n m + 2 := (Nat.floor_lt (by positivity)).2 (by push_cast; rw [pow_succ]; linarith)
    omega
  have hdy : ∀ m i, dy j (m + 1) (2 * i) = dy j m i := fun m i => by
    unfold dy; push_cast; rw [pow_succ]; congr 1; field_simp
  have hinc : ∀ m, ‖f (dy j (m₀ + m + 1) (n (m₀ + m + 1))) - f (dy j (m₀ + m) (n (m₀ + m)))‖ₑ ≤
      ⨆ i ∈ Finset.range (2 ^ (m₀ + m) + 1), ‖f (dy j (m₀ + m + 1) (2 * i + 1)) - f (dy j (m₀ + m) i)‖ₑ := fun m => by
    rcases hstep (m₀ + m) with h | h
    · rw [h, hdy, sub_self, enorm_zero]; exact zero_le
    · rw [h]
      exact le_iSup₂ (f := fun i (_ : i ∈ Finset.range (2 ^ (m₀ + m) + 1)) =>
        ‖f (dy j (m₀ + m + 1) (2 * i + 1)) - f (dy j (m₀ + m) i)‖ₑ) (n (m₀ + m)) (hn _)
  set B := (⨆ i ∈ Finset.range (2 ^ m₀ + 1), ‖f (dy j m₀ i)‖ₑ)
  set D : ℕ → ℝ≥0∞ := fun m => ⨆ i ∈ Finset.range (2 ^ (m₀ + m) + 1), ‖f (dy j (m₀ + m + 1) (2 * i + 1)) - f (dy j (m₀ + m) i)‖ₑ
  have hfin : ∀ m, ‖f (dy j (m₀ + m) (n (m₀ + m)))‖ₑ ≤ B + ∑ i ∈ Finset.range m, D i := fun m => by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact le_iSup₂ (f := fun i (_ : i ∈ Finset.range (2 ^ m₀ + 1)) => ‖f (dy j m₀ i)‖ₑ) (n m₀) (hn _)
    | succ m ih =>
      have ih' := add_le_add ih (hinc m)
      rw [Finset.sum_range_succ]
      calc ‖f (dy j (m₀ + (m + 1)) (n (m₀ + (m + 1))))‖ₑ
          = ‖f (dy j (m₀ + m) (n (m₀ + m))) + (f (dy j (m₀ + m + 1) (n (m₀ + m + 1))) - f (dy j (m₀ + m) (n (m₀ + m))))‖ₑ := by
            rw [add_sub_cancel]; rfl
        _ ≤ _ := (enorm_add_le _ _).trans (ih'.trans (add_assoc _ _ _).le)
  have hlim : Tendsto (fun m => dy j (m₀ + m) (n (m₀ + m))) atTop (𝓝 x) := by
    have h1 : ∀ m, |dy j m (n m) - x| ≤ (1 / 2) ^ m := fun m => by
      have h1 : (n m : ℝ) ≤ 2 ^ m * u := Nat.floor_le (by positivity)
      have h2 : 2 ^ m * u < n m + 1 := Nat.lt_floor_add_one _
      have h3 : dy j m (n m) - x = (n m - 2 ^ m * u) / 2 ^ m := by unfold dy; simp only [u]; field_simp; ring
      rw [h3, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m), one_div, inv_pow, ← one_div]
      gcongr
      rw [abs_le]; constructor <;> linarith
    have h2 : Tendsto (fun m => dy j m (n m)) atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) h1 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact (h2.comp (tendsto_add_atTop_nat m₀)).congr fun m => by simp only [Function.comp, add_comm]
  refine le_of_tendsto ((continuous_enorm.comp hf).continuousAt.tendsto.comp hlim) (Eventually.of_forall fun m => ?_)
  exact (hfin m).trans (add_le_add_right (ENNReal.sum_le_tsum _) _)

theorem lintegral_sup_le [IsProbabilityMeasure P] {V : Ω → ℝ → ℝ} (hc : ∀ ω, Continuous (V ω)) (j : ℝ) (m₀ : ℕ)
    {s σ η : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (h1 : ∀ x ∈ Icc j (j + 2), SubG P (fun ω => V ω x) s)
    (h2 : ∀ x ∈ Icc j (j + 2), ∀ y ∈ Icc j (j + 2), x < y → SubG P (fun ω => V ω y - V ω x) (σ * (y - x) ^ η)) :
    ∫⁻ ω, ⨆ x ∈ Icc j (j + 1), ‖V ω x‖ₑ ∂P ≤ ENNReal.ofReal (s * (m₀ + 8)) +
      ∑' m : ℕ, ENNReal.ofReal (σ * ((1 / 2) ^ (m₀ + m + 1)) ^ η * ((m₀ + m : ℕ) + 8)) := by
  have hdm : ∀ m, ∀ i ∈ Finset.range (2 ^ m + 1), dy j m i ∈ Icc j (j + 1) := fun m i hi => by
    have hi' : (i : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h3 : (i : ℝ) / 2 ^ m ≤ 1 := (div_le_one (by positivity)).2 hi'
    have h4 : 0 ≤ (i : ℝ) / 2 ^ m := by positivity
    unfold dy; constructor <;> linarith
  have hd : ∀ m i, dy j (m + 1) (2 * i + 1) = dy j m i + (1 / 2) ^ (m + 1) := fun m i => by
    unfold dy; push_cast; rw [one_div, inv_pow, pow_succ]; field_simp; ring
  have hcard : ∀ m, (Finset.range (2 ^ m + 1)).card ≤ 2 * 2 ^ m := fun m => by
    rw [Finset.card_range]; have := Nat.one_le_two_pow (n := m); omega
  have hB : AEMeasurable (fun ω => ⨆ i ∈ Finset.range (2 ^ m₀ + 1), ‖V ω (dy j m₀ i)‖ₑ) P :=
    AEMeasurable.biSup _ (Finset.countable_toSet _) fun i hi =>
      (h1 _ ⟨(hdm m₀ i hi).1, by linarith [(hdm m₀ i hi).2]⟩).1.enorm
  have hinc : ∀ m, ∀ i ∈ Finset.range (2 ^ m + 1),
      SubG P (fun ω => V ω (dy j (m + 1) (2 * i + 1)) - V ω (dy j m i)) (σ * ((1 / 2) ^ (m + 1)) ^ η) := fun m i hi => by
    have h3 := hdm m i hi
    have h4 : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
    have h5 : ((1 : ℝ) / 2) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := h2 (dy j m i) ⟨h3.1, by linarith [h3.2]⟩ (dy j (m + 1) (2 * i + 1))
      (by rw [hd]; exact ⟨by linarith [h3.1], by linarith [h3.2]⟩) (by rw [hd]; linarith)
    rwa [hd m i, add_sub_cancel_left, ← hd m i] at this
  calc ∫⁻ ω, ⨆ x ∈ Icc j (j + 1), ‖V ω x‖ₑ ∂P
      ≤ ∫⁻ ω, ((⨆ i ∈ Finset.range (2 ^ m₀ + 1), ‖V ω (dy j m₀ i)‖ₑ) +
        ∑' m : ℕ, ⨆ i ∈ Finset.range (2 ^ (m₀ + m) + 1), ‖V ω (dy j (m₀ + m + 1) (2 * i + 1)) - V ω (dy j (m₀ + m) i)‖ₑ) ∂P :=
        lintegral_mono fun ω => iSup₂_le fun x hx => enorm_le_chain (hc ω) j m₀ hx
    _ = ∫⁻ ω, (⨆ i ∈ Finset.range (2 ^ m₀ + 1), ‖V ω (dy j m₀ i)‖ₑ) ∂P +
        ∑' m : ℕ, ∫⁻ ω, ⨆ i ∈ Finset.range (2 ^ (m₀ + m) + 1), ‖V ω (dy j (m₀ + m + 1) (2 * i + 1)) - V ω (dy j (m₀ + m) i)‖ₑ ∂P := by
        rw [lintegral_add_left' hB, lintegral_tsum fun m => ?_]
        exact AEMeasurable.biSup _ (Finset.countable_toSet _) fun i hi => (hinc (m₀ + m) i hi).1.enorm
    _ ≤ _ := by
        refine add_le_add ?_ (ENNReal.tsum_le_tsum fun m => ?_)
        · refine (lintegral_max_le _ hs (fun i hi => h1 _ ⟨(hdm m₀ i hi).1, by linarith [(hdm m₀ i hi).2]⟩) 2 m₀ (hcard m₀)).trans
            (ENNReal.ofReal_le_ofReal (by push_cast; gcongr; norm_num))
        · refine (lintegral_max_le _ (by positivity) (hinc (m₀ + m)) 2 (m₀ + m) (hcard _)).trans
            (ENNReal.ofReal_le_ofReal (by push_cast; gcongr; norm_num))

end MoT.S06O2
