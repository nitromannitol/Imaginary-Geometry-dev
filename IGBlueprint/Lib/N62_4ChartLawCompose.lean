import IGBlueprint.Lib.N62_4ChartLawCode
import IGBlueprint.Lib.N62_4ChartLawJet
import IGBlueprint.Lib.N62_4ChartLawParseval

/-!
# Q007 §1: the triangular shift of a composed chart

Advisor answer 007 §1, "Local absolute continuity": for a univalent real-symmetric `L` on the
disk with `L(0) = 0`, `L'(0) > 0` and real-normalized `ℓ = log L'`, the code of `L ∘ R_X` is
`Y_n = X_n + b_n(X_{<n})` with `b_n = (n+1)² [z^n] ℓ(R_X(z))`, "strictly triangular, since
its degree `n` coefficient uses only `X_0, …, X_{n-1}`", `A_Y = A_X + ℓ(R_X)` and hence
`R_Y = L ∘ R_X`.

* `extZ p`: a finite prefix extended by zeros; `aJet`, `rJet`: the jets of `A_X`, `R_X` at `0`,
  read off the coefficients by the recursion of `N62_4ChartLawJet`.
* `iteratedDeriv_logCode`, `iteratedDeriv_primCode`: these are the actual jets.
* `chartCoef ℓ X n`, `chartShift ℓ : PredictableShift`. **`chartCoef_pre`** (triangularity):
  `chartCoef ℓ (extZ (pre n X)) n = chartCoef ℓ X n`. `measurable_chartShift`.
* `chartCoef_eq_tcoef`: `chartCoef ℓ X n = [z^n] ℓ(R_X(z))` when `R_X` maps the disk into
  the disk; `chartCoef_real`: it is real when `ℓ` has real jets.
* `composeCode ℓ X = shiftMap (chartShift ℓ) X`; `coef_composeCode`,
  **`logCode_composeCode`**: `A_Y = A_X + ℓ ∘ R_X` on the disk, and
  **`primCode_composeCode`**: `R_Y = L ∘ R_X` on the disk.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped Nat
namespace IGBlueprint.Lib.N62_4ChartLaw

/-! ### Jets of the codes -/

/-- A finite prefix extended by zeros. -/
def extZ {n : ℕ} (p : Fin n → ℝ) : ℕ → ℝ := fun m => if h : m < n then p ⟨m, h⟩ else 0

theorem extZ_pre {n : ℕ} (X : ℕ → ℝ) {m : ℕ} (hm : m < n) : extZ (pre n X) m = X m := by
  simp only [extZ, hm, ↓reduceDIte, pre]

/-- The jets of `A_X` at `0`. -/
def aJet (X : ℕ → ℝ) (m : ℕ) : ℂ := (m ! : ℂ) * coef X m

/-- The jets of `R_X` at `0`, by the jet recursion for `exp ∘ A_X`. -/
def rJet (X : ℕ → ℝ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => compJet (fun _ => Complex.exp (coef X 0)) (aJet X) m 0

theorem iteratedDeriv_cexp_eq (k : ℕ) : iteratedDeriv k Complex.exp = Complex.exp := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]

theorem logCode_zero (X : ℕ → ℝ) : logCode X 0 = coef X 0 := by
  rw [logCode, tsum_eq_single 0 (fun b hb => by rw [zero_pow hb, mul_zero])]
  simp

theorem iteratedDeriv_logCode {X : ℕ → ℝ} (hX : AbsGood X) (m : ℕ) :
    iteratedDeriv m (logCode X) 0 = aJet X m := by
  have h := tcoef_eq_of_hasFPowerSeriesOnBall (hasFPowerSeriesOnBall_logCode hX) m
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, tcoef] at h
  rw [aJet, ← h, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))]

theorem iteratedDeriv_primCode {X : ℕ → ℝ} (hX : AbsGood X) (m : ℕ) :
    iteratedDeriv m (primCode X) 0 = rJet X m := by
  cases m with
  | zero => rw [iteratedDeriv_zero, primCode_zero, rJet]
  | succ m =>
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hev : deriv (primCode X) =ᶠ[𝓝 0] (iteratedDeriv 0 Complex.exp ∘ logCode X) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      rw [iteratedDeriv_zero, Function.comp_apply]
      exact (hasDerivAt_primCode hX hz).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m,
      iteratedDeriv_comp_eq_compJet isOpen_univ isOpen_ball h0 (differentiableOn_logCode hX)
        Complex.differentiable_exp.differentiableOn (mapsTo_univ _ _) m 0, rJet]
    have h1 : (fun k => iteratedDeriv k Complex.exp (logCode X 0)) =
        fun _ => Complex.exp (coef X 0) := by
      funext k
      rw [iteratedDeriv_cexp_eq, logCode_zero]
    have h2 : (fun j => iteratedDeriv j (logCode X) 0) = aJet X :=
      funext fun j => iteratedDeriv_logCode hX j
    rw [h1, h2]

/-- The jets of `R_X` up to order `n` read only `X_{<n}`. -/
theorem rJet_congr {X Y : ℕ → ℝ} {n : ℕ} (h : ∀ m, m < n → X m = Y m) {m : ℕ} (hm : m ≤ n) :
    rJet X m = rJet Y m := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [rJet]
    have h0 : coef X 0 = coef Y 0 := by simp only [coef, h 0 (by omega)]
    rw [h0]
    exact compJet_congr m (fun j hj => by simp only [aJet, coef, h j (by omega)]) 0

theorem conj_rJet (X : ℕ → ℝ) (m : ℕ) : starRingEnd ℂ (rJet X m) = rJet X m := by
  cases m with
  | zero => simp only [rJet, map_zero]
  | succ m =>
    simp only [rJet]
    refine conj_compJet (fun _ => ?_) (fun j => ?_) m 0
    · rw [← Complex.exp_conj, coef, Complex.conj_ofReal]
    · rw [aJet, coef, map_mul, Complex.conj_natCast, Complex.conj_ofReal]

/-! ### The shift -/

/-- The degree-`n` coefficient of `ℓ ∘ R_X`, by the jet recursion. -/
def chartCoef (ℓ : ℂ → ℂ) (X : ℕ → ℝ) (n : ℕ) : ℂ :=
  compJet (fun k => iteratedDeriv k ℓ 0) (rJet X) n 0 / (n ! : ℂ)

/-- The triangular shift `b_n = (n+1)² [z^n] ℓ(R_X(z))`, read from the first `n` inputs. -/
def chartShift (ℓ : ℂ → ℂ) : PredictableShift :=
  fun n p => ((n : ℝ) + 1) ^ 2 * (chartCoef ℓ (extZ p) n).re

/-- **Triangularity**: the degree-`n` coefficient reads only `X_{<n}`. -/
theorem chartCoef_pre (ℓ : ℂ → ℂ) (X : ℕ → ℝ) (n : ℕ) :
    chartCoef ℓ (extZ (pre n X)) n = chartCoef ℓ X n := by
  unfold chartCoef
  rw [compJet_congr n (fun m hm => rJet_congr (fun j hj => extZ_pre X hj) hm) 0]

theorem chartShift_pre (ℓ : ℂ → ℂ) (X : ℕ → ℝ) (n : ℕ) :
    chartShift ℓ n (pre n X) = ((n : ℝ) + 1) ^ 2 * (chartCoef ℓ X n).re := by
  rw [chartShift, chartCoef_pre]

theorem continuous_rJet_extZ (n : ℕ) : Continuous (fun p : Fin n → ℝ => rJet (extZ p)) := by
  have hc : ∀ j, Continuous (fun p : Fin n → ℝ => coef (extZ p) j) := by
    intro j
    by_cases h : j < n
    · simp only [coef, extZ, h, ↓reduceDIte]
      exact Complex.continuous_ofReal.comp ((continuous_apply _).div_const _)
    · simp only [coef, extZ, h, ↓reduceDIte, zero_div, Complex.ofReal_zero]
      exact continuous_const
  refine continuous_pi fun m => ?_
  cases m with
  | zero => exact continuous_const
  | succ m =>
    simp only [rJet]
    exact (continuous_compJet m 0).comp
      ((continuous_pi fun _ => Complex.continuous_exp.comp (hc 0)).prodMk
        (continuous_pi fun j => continuous_const.mul (hc j)))

theorem measurable_chartShift (ℓ : ℂ → ℂ) (n : ℕ) : Measurable (chartShift ℓ n) := by
  have hcont : Continuous (chartShift ℓ n) := by
    unfold chartShift chartCoef
    exact continuous_const.mul (Complex.continuous_re.comp
      (((continuous_compJet n 0).comp (continuous_const.prodMk (continuous_rJet_extZ n))).div_const _))
  exact hcont.measurable

/-- The recursion computes the Taylor coefficients of `ℓ ∘ R_X`. -/
theorem chartCoef_eq_tcoef {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1)) {X : ℕ → ℝ}
    (hX : AbsGood X) (hR : MapsTo (primCode X) (ball 0 1) (ball 0 1)) (n : ℕ) :
    chartCoef ℓ X n = tcoef (ℓ ∘ primCode X) n := by
  have h := iteratedDeriv_comp_eq_compJet isOpen_ball isOpen_ball (mem_ball_self one_pos)
    (differentiableOn_primCode hX) hℓ hR n 0
  rw [iteratedDeriv_zero, primCode_zero] at h
  have h2 : (fun m => iteratedDeriv m (primCode X) 0) = rJet X :=
    funext fun m => iteratedDeriv_primCode hX m
  rw [h2] at h
  rw [chartCoef, tcoef, h]

/-- Real jets of `ℓ` give real coefficients. -/
theorem chartCoef_real {ℓ : ℂ → ℂ}
    (hℓr : ∀ k, starRingEnd ℂ (iteratedDeriv k ℓ 0) = iteratedDeriv k ℓ 0) (X : ℕ → ℝ) (n : ℕ) :
    ((chartCoef ℓ X n).re : ℂ) = chartCoef ℓ X n := by
  have h : starRingEnd ℂ (chartCoef ℓ X n) = chartCoef ℓ X n := by
    rw [chartCoef, map_div₀, conj_compJet hℓr (conj_rJet X) n 0, Complex.conj_natCast]
  exact Complex.conj_eq_iff_re.1 h

/-! ### The composed code -/

/-- The code of the composed chart. -/
def composeCode (ℓ : ℂ → ℂ) (X : ℕ → ℝ) : ℕ → ℝ := shiftMap (chartShift ℓ) X

theorem composeCode_apply (ℓ : ℂ → ℂ) (X : ℕ → ℝ) (n : ℕ) :
    composeCode ℓ X n = X n + ((n : ℝ) + 1) ^ 2 * (chartCoef ℓ X n).re := by
  rw [composeCode, shiftMap, chartShift_pre]

theorem measurable_composeCode (ℓ : ℂ → ℂ) : Measurable (composeCode ℓ) :=
  measurable_shiftMap _ (measurable_chartShift ℓ)

theorem coef_composeCode {ℓ : ℂ → ℂ}
    (hℓr : ∀ k, starRingEnd ℂ (iteratedDeriv k ℓ 0) = iteratedDeriv k ℓ 0) (X : ℕ → ℝ) (n : ℕ) :
    coef (composeCode ℓ X) n = coef X n + chartCoef ℓ X n := by
  have hpos : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [coef, coef, composeCode_apply, ← chartCoef_real hℓr X n, add_div,
    mul_div_cancel_left₀ _ hpos, Complex.ofReal_add, Complex.ofReal_re]

/-- **`A_Y = A_X + ℓ ∘ R_X` on the disk.** -/
theorem logCode_composeCode {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1))
    (hℓr : ∀ k, starRingEnd ℂ (iteratedDeriv k ℓ 0) = iteratedDeriv k ℓ 0) {X : ℕ → ℝ}
    (hX : AbsGood X) (hR : MapsTo (primCode X) (ball 0 1) (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    logCode (composeCode ℓ X) z = logCode X z + ℓ (primCode X z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hg : DifferentiableOn ℂ (ℓ ∘ primCode X) (ball 0 1) := hℓ.comp (differentiableOn_primCode hX) hR
  have hs1 : Summable fun n => coef X n * z ^ n := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_norm_coef hX))
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1.le)
  have h2 := hasSum_tcoef hg hz1
  have he : (fun n => coef (composeCode ℓ X) n * z ^ n) =
      fun n => coef X n * z ^ n + tcoef (ℓ ∘ primCode X) n * z ^ n := by
    funext n
    rw [coef_composeCode hℓr, chartCoef_eq_tcoef hℓ hX hR, add_mul]
  rw [logCode, he, (hs1.hasSum.add h2).tsum_eq]
  rfl

/-- **`R_Y = L ∘ R_X` on the disk**, given that the composed code is absolutely convergent. -/
theorem primCode_composeCode {L ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1))
    (hℓr : ∀ k, starRingEnd ℂ (iteratedDeriv k ℓ 0) = iteratedDeriv k ℓ 0)
    (hL : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (Complex.exp (ℓ z)) z) (hL0 : L 0 = 0)
    {X : ℕ → ℝ} (hX : AbsGood X) (hR : MapsTo (primCode X) (ball 0 1) (ball 0 1))
    (hY : AbsGood (composeCode ℓ X)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    primCode (composeCode ℓ X) z = L (primCode X z) := by
  set F : ℂ → ℂ := fun w => primCode (composeCode ℓ X) w - L (primCode X w) with hFdef
  have hF : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt F 0 w := by
    intro w hw
    have h1 := hasDerivAt_primCode hY hw
    have h2 := (hL _ (hR hw)).comp w (hasDerivAt_primCode hX hw)
    rw [logCode_composeCode hℓ hℓr hX hR hw, Complex.exp_add] at h1
    have h3 := h1.sub h2
    rw [mul_comm (Complex.exp (logCode X w)), sub_self] at h3
    exact h3
  have hb := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hF w hw).hasDerivWithinAt) (fun _ _ => (norm_zero).le)
    (mem_ball_self one_pos) hz
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hb
  have hF0 : F 0 = 0 := by simp only [hFdef, primCode_zero, hL0, sub_zero]
  rw [hF0] at hb
  simp only [hFdef] at hb
  exact sub_eq_zero.1 hb

end IGBlueprint.Lib.N62_4ChartLaw
