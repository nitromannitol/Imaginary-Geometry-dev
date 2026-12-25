import MoT.S10Se
import MoT.S10Ck

/-!
# S10, slit field, part f: the local rule for `lenSeq`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (qBoundaryMeasure IsVagueLimitR IsVagueLimitOnR)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- The density of `lenApp`. -/
def lD (γ : ℝ) (h : HField) (n : ℕ) (x : ℝ) : ℝ := (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x

theorem lD_cont (γ : ℝ) (h : HField) (n : ℕ) : Continuous (lD γ h n) := by
  have h1 : Continuous (Function.uncurry fun (x s : ℝ) => lenDens γ h s x) :=
    (continuous_lenDens γ h).comp continuous_swap
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 _ _)

theorem lD_close {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (γ : ℝ) (h : HField) {n : ℕ}
    {x ε : ℝ} (hx : ∀ s ≥ (n : ℝ), |Real.exp (γ / 2 * ((∫ z, m z * edT s x z) - m x)) - 1| ≤ ε) :
    |lD γ (h + regular hWin m) n x - Real.exp (γ / 2 * m x) * lD γ h n x| ≤
      ε * (Real.exp (γ / 2 * m x) * lD γ h n x) := by
  have hn : (n : ℝ) ≤ 2 * n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have c1 : ∀ g : HField, Continuous fun s => lenDens γ g s x := fun g =>
    (continuous_lenDens γ g).comp (continuous_id.prodMk continuous_const)
  have i1 : ∀ g : HField, IntervalIntegrable (fun s => lenDens γ g s x) volume (n : ℝ) (2 * n : ℝ) :=
    fun g => (c1 g).intervalIntegrable _ _
  have e1 : lD γ (h + regular hWin m) n x - Real.exp (γ / 2 * m x) * lD γ h n x =
      (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ),
        (lenDens γ (h + regular hWin m) s x - Real.exp (γ / 2 * m x) * lenDens γ h s x) := by
    rw [intervalIntegral.integral_sub (i1 _) ((i1 h).const_mul _), intervalIntegral.integral_const_mul, lD, lD]
    ring
  have e2 : ε * (Real.exp (γ / 2 * m x) * lD γ h n x) =
      (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), ε * (Real.exp (γ / 2 * m x) * lenDens γ h s x) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, lD]; ring
  rw [e1, e2, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  refine (intervalIntegral.abs_integral_le_integral_abs hn).trans ?_
  refine intervalIntegral.integral_mono_on hn
    (((c1 _).sub (continuous_const.mul (c1 h))).abs.intervalIntegrable _ _)
    ((continuous_const.mul (continuous_const.mul (c1 h))).intervalIntegrable _ _) fun s hs => ?_
  have hp : 0 < Real.exp (γ / 2 * m x) * lenDens γ h s x := mul_pos (Real.exp_pos _) (lenDens_pos γ h s x)
  rw [lenDens_add hm, show ∀ a b : ℝ, a * b - a = (b - 1) * a from fun a b => by ring, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (hx s hs.1) hp.le

theorem F_cont {m : ℂ → ℝ} (hc : ContinuousOn m {z | z ≠ 0}) (γ : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : (0 : ℝ) ∉ tsupport f) : Continuous fun t : ℝ => f t * Real.exp (γ / 2 * m t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t ∈ tsupport f
  · have hne : (t : ℂ) ≠ 0 := fun h => h0 (by rwa [Complex.ofReal_eq_zero.1 h] at ht)
    have h1 : ContinuousAt (fun t : ℝ => m t) t :=
      ContinuousAt.comp (f := fun t : ℝ => (t : ℂ)) (hc.continuousAt (isOpen_ne.mem_nhds hne))
        Complex.continuous_ofReal.continuousAt
    exact hf.continuousAt.mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul h1))
  · have h1 : (fun t : ℝ => f t * Real.exp (γ / 2 * m t)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds ht] with s hs
      rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
    exact h1.continuousAt

theorem int_close {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (hc : ContinuousOn m {z | z ≠ 0})
    (γ : ℝ) (h : HField) {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (h0 : (0 : ℝ) ∉ tsupport f) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N,
    |(∫ t, f t ∂lenSeq γ (h + regular hWin m) j) - ∫ t, f t * Real.exp (γ / 2 * m t) ∂lenSeq γ h j| ≤
      ε * ∫ t, |f t * Real.exp (γ / 2 * m t)| ∂lenSeq γ h j := by
  obtain ⟨δ, hδ, h1⟩ := exp_close hε
  obtain ⟨s₀, h2⟩ := ed_unif hm hc hfc.isCompact h0 (δ := δ / (|γ / 2| + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge s₀
  refine ⟨N, fun j hj => ?_⟩
  have hNj : s₀ ≤ ((2 ^ j : ℕ) : ℝ) := hN.trans (by
    exact_mod_cast hj.le.trans (Nat.lt_two_pow_self (n := j)).le)
  have hF := F_cont hc γ hf h0
  have hFc : HasCompactSupport fun t : ℝ => f t * Real.exp (γ / 2 * m t) := hfc.mul_right
  have hD := lD_cont γ h (2 ^ j)
  have hD' := lD_cont γ (h + regular hWin m) (2 ^ j)
  have i1 : Integrable fun x => f x * lD γ (h + regular hWin m) (2 ^ j) x :=
    (hf.mul hD').integrable_of_hasCompactSupport hfc.mul_right
  have i2 : Integrable fun x => f x * Real.exp (γ / 2 * m x) * lD γ h (2 ^ j) x :=
    (hF.mul hD).integrable_of_hasCompactSupport hFc.mul_right
  have i3 : Integrable fun x => |f x * Real.exp (γ / 2 * m x)| * lD γ h (2 ^ j) x :=
    (hF.abs.mul hD).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hFc.comp_left (g := fun x => |x|) abs_zero))
  have e : ∀ (g : HField) (u : ℝ → ℝ), ∫ t, u t ∂lenSeq γ g j = ∫ x, u x * lD γ g (2 ^ j) x :=
    fun g u => integral_lenApp γ g u
  rw [e, e, e, ← integral_sub i1 i2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs (i3.const_mul _) fun x => ?_)
  show |f x * lD γ (h + regular hWin m) (2 ^ j) x - f x * Real.exp (γ / 2 * m x) * lD γ h (2 ^ j) x| ≤
    ε * (|f x * Real.exp (γ / 2 * m x)| * lD γ h (2 ^ j) x)
  by_cases hx : x ∈ tsupport f
  · have h3 := lD_close hm γ h (n := 2 ^ j) (x := x) (ε := ε) fun s hs => h1 _ (by
      have h4 := h2 s (hNj.trans hs) x hx
      rw [abs_mul]
      calc |γ / 2| * _ ≤ (|γ / 2| + 1) * (δ / (|γ / 2| + 1)) :=
            mul_le_mul (by linarith) h4 (abs_nonneg _) (by positivity)
        _ = δ := by field_simp)
    rw [show f x * lD γ (h + regular hWin m) (2 ^ j) x - f x * Real.exp (γ / 2 * m x) * lD γ h (2 ^ j) x =
      f x * (lD γ (h + regular hWin m) (2 ^ j) x - Real.exp (γ / 2 * m x) * lD γ h (2 ^ j) x) from by ring,
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |f x| * _ ≤ |f x| * (ε * (Real.exp (γ / 2 * m x) * lD γ h (2 ^ j) x)) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = _ := by ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **The local rule off `0`.** -/
theorem local_rule {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (hc : ContinuousOn m {z | z ≠ 0})
    {γ : ℝ} {h : HField} {ν : Measure ℝ} (hν : IsVagueLimitR (lenSeq γ h) ν) :
    IsVagueLimitOnR {0}ᶜ (lenSeq γ (h + regular hWin m))
      ((ν.restrict {0}ᶜ).withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * m t))) := by
  have := hν.1
  have hU : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have hcont : ContinuousOn (fun t : ℝ => γ / 2 * m t) ({0}ᶜ : Set ℝ) :=
    continuousOn_const.mul (hc.comp Complex.continuous_ofReal.continuousOn
      fun t ht => Complex.ofReal_ne_zero.2 ht)
  refine ⟨withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply hU.compl]; simp),
    fun K hK hKU => ?_, fun f hf hfc hfU => ?_⟩
  · exact QuantumZipper.GoodSample.withDensity_lt_top hK
      ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top) (hcont.rexp.mono hKU)
  · have h0 : (0 : ℝ) ∉ tsupport f := fun h => hfU h rfl
    have hF := F_cont hc γ hf h0
    have hFc : HasCompactSupport fun t : ℝ => f t * Real.exp (γ / 2 * m t) := hfc.mul_right
    have hfm : AEMeasurable (fun t : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * m t))) (ν.restrict {0}ᶜ) :=
      (hcont.rexp.aemeasurable hU).ennreal_ofReal
    have e : ∫ t, f t ∂(ν.restrict {0}ᶜ).withDensity (fun t => ENNReal.ofReal (Real.exp (γ / 2 * m t))) =
        ∫ t, f t * Real.exp (γ / 2 * m t) ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hfm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ({0}ᶜ : Set ℝ))
          (f := fun t : ℝ => f t * Real.exp (γ / 2 * m t))]
      · refine integral_congr_ae (ae_of_all _ fun t => ?_)
        show (ENNReal.ofReal (Real.exp (γ / 2 * m t))).toReal * f t = _
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
      · intro t ht
        have : t = 0 := by simpa using ht
        rw [this, image_eq_zero_of_notMem_tsupport h0, zero_mul]
    rw [e]
    have t1 := hν.2 _ hF hFc
    have t2 := hν.2 _ hF.abs (hFc.comp_left (g := fun x => |x|) abs_zero)
    set A := ∫ t, |f t * Real.exp (γ / 2 * m t)| ∂ν with hA
    have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
    rw [← sub_zero (∫ t, f t * Real.exp (γ / 2 * m t) ∂ν)] 
    have t3 : Tendsto (fun j => (∫ t, f t * Real.exp (γ / 2 * m t) ∂lenSeq γ h j) -
        ∫ t, f t ∂lenSeq γ (h + regular hWin m) j) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := int_close hm hc γ h hf hfc h0 (ε := ε / 2 / (A + 1)) (by positivity)
      obtain ⟨N', hN'⟩ := eventually_atTop.1 (t2.eventually (gt_mem_nhds (lt_add_one A)))
      refine ⟨max N N', fun j hj => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_sub_comm]
      calc _ ≤ _ := hN j (le_of_max_le_left hj)
        _ ≤ ε / 2 / (A + 1) * (A + 1) :=
          mul_le_mul_of_nonneg_left (hN' j (le_of_max_le_right hj)).le (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    refine (t1.sub t3).congr fun j => by ring

end MoT.S10
