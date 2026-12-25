import MoT.S04B1K

/-!
# L5a, part A: one Brownian coordinate on the time interval `[j, j+1]`

`gSup a w = sup_{s ≤ 1} e^{a|w_s|}` has finite mean (Doob). On `[j, j+1]` the coordinate `√v w_t + d t` differs from its value at `j` by at most
`√v |w_t - w_j| + |d|`, and the increments after `j` are independent of `w_j`. So the mean of the supremum of `e^{-κ|√v w_t + d t|}` is at most a
constant times the mean of `e^{-κ|√v w_j + d j|}`, which is `≤ C (1+j)^{-1/2}`, and `≤ e^{-cj}` for `d > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04L5A

open S04L1 (measurable_eval incr measurable_incr)

/-- `sup_{s ≤ 1} e^{a|w_s|}`. -/
def gSup (a : ℝ) (w : HalfPath) : ℝ≥0∞ := ⨆ s : ℝ≥0, ENNReal.ofReal (Real.exp (a * |w (min s 1)|))

theorem le_gSup (a : ℝ) (w : HalfPath) {s : ℝ≥0} (hs : s ≤ 1) : ENNReal.ofReal (Real.exp (a * |w s|)) ≤ gSup a w := by
  have h := le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (a * |w (min s 1)|))) s
  rwa [min_eq_left hs] at h

theorem measurable_gSup (a : ℝ) : Measurable (gSup a) :=
  (lowerSemicontinuous_iSup fun s =>
    (show Continuous fun w : HalfPath => ENNReal.ofReal (Real.exp (a * |w (min s 1)|)) from
      ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous).measurable

theorem lintegral_gSup_lt_top (a : ℝ) : ∫⁻ w, gSup a w ∂wiener < ∞ := by
  set D : Set ℝ≥0 := range fun n => min (TopologicalSpace.denseSeq ℝ≥0 n) 1
  have hD : D.Countable := countable_range _
  have hDT : ∀ t ∈ D, t ≤ 1 := by rintro _ ⟨n, rfl⟩; exact min_le_right _ _
  let S : ℝ → HalfPath → ℝ≥0∞ := fun γ w => ⨆ t ∈ D, ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t))
  have hS : ∀ γ, ∫⁻ w, S γ w ∂wiener < ∞ := fun γ =>
    (QuantumZipper.E6.lintegral_iSup_expMart_le isWiener_wiener.toIsPreBrownianReal γ 1 hD hDT).trans_lt (by finiteness)
  have hSm : ∀ γ, Measurable (S γ) := fun γ => Measurable.biSup D hD fun t _ =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (((measurable_eval t).const_mul γ).sub_const _))
  have hle : ∀ γ w t, t ∈ D → ENNReal.ofReal (Real.exp (γ * w t)) ≤ ENNReal.ofReal (Real.exp (γ ^ 2 / 2)) * S γ w := fun γ w t ht => by
    have h1 : ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t)) ≤ S γ w :=
      le_iSup₂ (f := fun t (_ : t ∈ D) => ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t))) t ht
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : (t : ℝ) ≤ 1 := by exact_mod_cast hDT t ht
    nlinarith [sq_nonneg γ]
  have key : ∀ w, gSup a w ≤ ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * (S a w + S (-a) w) := by
    intro w
    refine iSup_le fun s => ?_
    have hcl : IsClosed {s : ℝ≥0 | ENNReal.ofReal (Real.exp (a * |w (min s 1)|)) ≤
        ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * (S a w + S (-a) w)} :=
      isClosed_le (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const
    refine hcl.closure_subset_iff.2 ?_ ((TopologicalSpace.denseRange_denseSeq ℝ≥0) s)
    rintro _ ⟨n, rfl⟩
    have htD : min (TopologicalSpace.denseSeq ℝ≥0 n) 1 ∈ D := ⟨n, rfl⟩
    simp only [mem_ofPred_eq]
    rw [mul_add]
    rcases abs_cases (w (min (TopologicalSpace.denseSeq ℝ≥0 n) 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact (hle a w _ htD).trans le_self_add
    · have := hle (-a) w _ htD
      rw [neg_sq] at this
      rw [mul_neg, ← neg_mul]
      exact this.trans le_add_self
  refine (lintegral_mono key).trans_lt ?_
  rw [lintegral_const_mul _ (show Measurable fun w => S a w + S (-a) w from (hSm _).add (hSm _)), lintegral_add_left (hSm _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hS _, hS _⟩)

/-- The bound of one coordinate on `[j, j+1]`: value at `j` times a factor of the increments after `j`. -/
def coordB (v κ d : ℝ) (j : ℕ) (w : HalfPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-κ * |√v * w (j : ℝ≥0) + d * j|)) * (ENNReal.ofReal (Real.exp (κ * |d|)) * gSup (κ * √v) (incr j w))

theorem measurable_coordB (v κ d : ℝ) (j : ℕ) : Measurable (coordB v κ d j) := by
  have h := measurable_eval (j : ℝ≥0)
  refine Measurable.mul ?_ (((measurable_gSup _).comp (measurable_incr _)).const_mul _)
  exact (show Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-κ * |√v * x + d * j|)) by fun_prop).comp h

theorem le_coordB {v κ : ℝ} (hκ : 0 ≤ κ) (d : ℝ) (j : ℕ) (w : HalfPath) {t : ℝ≥0} (ht : t ∈ Icc (j : ℝ≥0) (j + 1)) :
    ENNReal.ofReal (Real.exp (-κ * |√v * w t + d * t|)) ≤ coordB v κ d j w := by
  obtain ⟨s, rfl⟩ := exists_add_of_le ht.1
  have hs : s ≤ 1 := le_of_add_le_add_left ht.2
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (le_gSup (κ * √v) (incr j w) hs) _) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hi : incr j w s = w (j + s) - w j := rfl
  have hs' : |(s : ℝ)| ≤ 1 := (abs_of_nonneg s.coe_nonneg).trans_le (by exact_mod_cast hs)
  have h1 : |√v * w j + d * j| ≤ |√v * w (j + s) + d * ((j + s : ℝ≥0) : ℝ)| + (√v * |incr j w s| + |d|) := by
    have e : √v * w j + d * j = (√v * w (j + s) + d * ((j + s : ℝ≥0) : ℝ)) - (√v * incr j w s + d * s) := by
      rw [hi]; push_cast; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add_right ((abs_add_le _ _).trans ?_) _)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
    exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hs') _
  nlinarith [mul_le_mul_of_nonneg_left h1 hκ]

/-- The mean of `e^{-κ|√v w_j + d j|}`. -/
def coordM (v κ d : ℝ) (j : ℕ) : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (Real.exp (-κ * |√v * (w : HalfPath) (j : ℝ≥0) + d * j|)) ∂wiener

theorem lintegral_coordB (v κ d : ℝ) (j : ℕ) :
    ∫⁻ w, coordB v κ d j w ∂wiener = coordM v κ d j * (ENNReal.ofReal (Real.exp (κ * |d|)) * ∫⁻ w, gSup (κ * √v) w ∂wiener) := by
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-κ * |√v * x + d * j|)) := by fun_prop
  have hg : Measurable fun w => ENNReal.ofReal (Real.exp (κ * |d|)) * gSup (κ * √v) w := (measurable_gSup _).const_mul _
  have h := S04L1.lintegral_eval_incr (j : ℝ≥0)
    (F := fun p => ENNReal.ofReal (Real.exp (-κ * |√v * p.1 + d * j|)) * (ENNReal.ofReal (Real.exp (κ * |d|)) * gSup (κ * √v) p.2))
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  unfold coordB coordM
  rw [S04L1.wiener_eq', h, ← lintegral_const_mul _ (measurable_gSup _), ← lintegral_map hf (measurable_eval _), S04L1.map_eval,
    ← lintegral_mul_const _ hf]
  refine lintegral_congr fun z => ?_
  exact lintegral_const_mul (ENNReal.ofReal (Real.exp (-κ * |√v * z + d * j|))) hg

theorem coordM_le_one {κ : ℝ} (hκ : 0 ≤ κ) (v d : ℝ) (j : ℕ) : coordM v κ d j ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) fun w => ?_).trans (by simp)
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)).trans ENNReal.ofReal_one.le
  nlinarith [mul_nonneg hκ (abs_nonneg (√v * w (j : ℝ≥0) + d * j))]

/-- The mean at the time `j` is at most `C (1+j)^{-1/2}`, with `C` independent of the drift. -/
theorem coordM_le {v κ : ℝ} (hv : 0 < v) (hκ : 0 ≤ κ) (d : ℝ) (j : ℕ) :
    coordM v κ d j ≤ ENNReal.ofReal ((1 + (j : ℝ)) ^ (-(1 / 2) : ℝ)) * (1 + ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(κ * √v) * |x|))) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using (coordM_le_one hκ v d 0).trans le_self_add
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h := S04B1.lintegral_coord_le hv κ (d * j) (t := (j : ℝ≥0)) (by exact_mod_cast hj)
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_add_self)
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, NNReal.coe_natCast]
    refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.pi_gt_three]

/-- For a positive drift the mean at the time `j` decays exponentially. -/
theorem coordM_exp {v κ d : ℝ} (hv : 0 < v) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, coordM v κ d j ≤ ENNReal.ofReal (Real.exp (-c * j)) := by
  set θ : ℝ := min κ (d / v) with hθ
  have hθ0 : 0 < θ := lt_min hκ (div_pos hd hv)
  have hθd : θ * v ≤ d := (le_div_iff₀ hv).1 (min_le_right _ _)
  refine ⟨θ * d / 2, by positivity, fun j => ?_⟩
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-κ * |√v * x + d * j|)) := by fun_prop
  have hi : Integrable (fun x : ℝ => Real.exp (-θ * √v * x)) (gaussianReal 0 (j : ℝ≥0)) := integrable_exp_mul_gaussianReal _
  have hm : ∫ x, Real.exp (-θ * √v * x) ∂gaussianReal 0 (j : ℝ≥0) = Real.exp (j * (-θ * √v) ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (j : ℝ≥0))) (-θ * √v)
    simpa [mgf] using this
  unfold coordM
  rw [S04L1.wiener_eq', ← lintegral_map hf (measurable_eval _), S04L1.map_eval]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-κ * |√v * x + d * j|)) ∂gaussianReal 0 (j : ℝ≥0)
      ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-θ * d * j) * Real.exp (-θ * √v * x)) ∂gaussianReal 0 (j : ℝ≥0) := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_right (min_le_left κ (d / v)) (abs_nonneg (√v * x + d * j))
        have h2 := mul_le_mul_of_nonneg_left (le_abs_self (√v * x + d * j)) hθ0.le
        rw [← hθ] at h1
        linarith
    _ = ENNReal.ofReal (Real.exp (-θ * d * j) * Real.exp (j * (-θ * √v) ^ 2 / 2)) := by
        rw [← hm, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun x => by positivity)]
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        rw [mul_pow, Real.sq_sqrt hv.le]
        have h3 : 0 ≤ θ * (d - θ * v) * j := by have := sub_nonneg.2 hθd; positivity
        nlinarith

end MoT.S04L5A
