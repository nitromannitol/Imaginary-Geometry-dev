import IGBlueprint.Lib.StrongPath
import IGBlueprint.Lib.SemimartProd

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! # Helpers for the comparison supermartingale

* `rp Y ω`: the real-time path `v ↦ Y v⁺ ω` of a process;
* `adapted_stop`: a continuous adapted process stopped at a stopping time is adapted;
* `integral_abs_cutAt_le`: `∫_a^b |cut_c f| ≤ ∫_0^c |f|` for `0 ≤ a ≤ b`, `0 ≤ c`;
* `abs_q1_le`, `abs_q2_le`: the densities of `Q₁`, `Q₂` are bounded by
  `C (1 + |σ| + |ℓx| + |ℓy| + |ℓz|)` where the paths are bounded. -/

namespace IGBlueprint.Lib.StrongW

open PathAC Semimart

/-- The real-time path of a process. -/
def rp {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (v : ℝ) : ℝ := Y v.toNNReal ω

theorem rp_coe {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) : rp Y ω t = Y t ω := by
  simp [rp]

theorem rp_of_nonneg {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) {v : ℝ} (hv : 0 ≤ v) :
    rp Y ω v = Y ⟨v, hv⟩ ω := by
  simp only [rp]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal v hv)

theorem adapted_stop {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y) (hc : ∀ ω, Continuous fun t => Y t ω)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    StronglyAdapted 𝓕 fun t ω => Y (min t (τ ω)) ω := by
  have hs := StronglyAdapted.stoppedProcess hY hc hτ
  have e : stoppedProcess Y (fun ω => (τ ω : WithTop ℝ≥0)) = fun t ω => Y (min t (τ ω)) ω := by
    ext t ω
    simp only [stoppedProcess, ← WithTop.coe_min]
    rfl
  rwa [e] at hs

theorem abs_cutAt (c : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    |cutAt c f v| = cutAt c (fun x => |f x|) v := by
  unfold cutAt; split_ifs <;> simp

theorem integral_abs_cutAt_le {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ v in a..b, |cutAt c f v| ≤ ∫ v in (0 : ℝ)..c, |f v| := by
  have hfa : ∀ a b, IntervalIntegrable (fun x => |f x|) volume a b := fun a b => (hf a b).abs
  have hci := intervalIntegrable_cutAt hfa c
  simp_rw [abs_cutAt]
  rw [← intervalIntegral.integral_interval_sub_left (hci c b) (hci c a), integral_cutAt,
    integral_cutAt, intervalIntegral.integral_interval_sub_left (hfa c _) (hfa c _)]
  exact intervalIntegral.integral_mono_interval (le_min ha hc) (min_le_min_right c hab)
    (min_le_right b c) (.of_forall fun x => abs_nonneg _) (hfa 0 c)

theorem abs_mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

namespace Wts

variable {l r : ℝ} (w : Wts l r)

/-- Scalar form of the bound for `q₁` and `q₂`. -/
theorem abs_q_scalar {K β c e s s' σ A Z M M' AN : ℝ} (hK : 0 ≤ K) (hc : |c| ≤ β) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hs : 0 ≤ s) (hsM : s ≤ M) (hs' : 0 ≤ s') (hs'M : s' ≤ M') (hA : |A| ≤ AN) :
    |((-K * e) * s + e * (c * s' * σ)) * A + e * s * Z| ≤
      K * M * AN + β * M' * AN * |σ| + M * |Z| := by
  have hβ : 0 ≤ β := (abs_nonneg c).trans hc
  have hAN : 0 ≤ AN := (abs_nonneg _).trans hA
  have h1 : |(-K * e) * s * A| ≤ K * M * AN := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hK, abs_of_nonneg he0,
      abs_of_nonneg hs]
    have : K * e * s ≤ K * M := by
      have := mul_le_mul he1 hsM hs zero_le_one
      nlinarith
    exact mul_le_mul this hA (abs_nonneg _) (by nlinarith [(hs.trans hsM)])
  have h2 : |e * (c * s' * σ) * A| ≤ β * M' * AN * |σ| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg he0, abs_of_nonneg hs']
    have hσ := abs_nonneg σ
    have hA0 := abs_nonneg A
    have hM' : 0 ≤ M' := hs'.trans hs'M
    have hes : e * s' ≤ M' := by nlinarith
    have a0 : e * (|c| * s') ≤ β * M' := by
      have := mul_le_mul hc hes (mul_nonneg he0 hs') hβ
      nlinarith [abs_nonneg c]
    have a1 : e * (|c| * s' * |σ|) ≤ β * M' * |σ| := by
      have := mul_le_mul_of_nonneg_right a0 hσ
      nlinarith
    have a2 := mul_le_mul a1 hA (abs_nonneg _) (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hβ hM') hσ]
  have h3 : |e * s * Z| ≤ M * |Z| := by
    rw [abs_mul, abs_mul, abs_of_nonneg he0, abs_of_nonneg hs]
    have : e * s ≤ M := by nlinarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have e1 : ((-K * e) * s + e * (c * s' * σ)) * A + e * s * Z =
      (-K * e) * s * A + e * (c * s' * σ) * A + e * s * Z := by ring
  rw [e1]
  calc _ ≤ |(-K * e) * s * A + e * (c * s' * σ) * A| + |e * s * Z| := abs_add_le _ _
    _ ≤ |(-K * e) * s * A| + |e * (c * s' * σ) * A| + |e * s * Z| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

end Wts

end IGBlueprint.Lib.StrongW
