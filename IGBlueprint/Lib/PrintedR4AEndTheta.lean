import IGBlueprint.Lib.PrintedR4AEndSigma
import InteractingSLE.Spec.Sec2.GirsanovDensity

/-!
# The drift of the added force point: bounded, progressive, of bounded energy
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open InteractingSLE InteractingSLE.Girsanov
open QuantumZipper.RS (realDrift)
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.EndSigma.In

open IGBlueprint.PrintedIV.EndPoint IGBlueprint.PrintedIV.DriveLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} (I : In 𝓖)
  (α β : ℝ)

/-- The drift of the side `e`, without the switch. -/
def Fe (e : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  thf α β (I.ξ s ω) + 2 * α / (e * max (I.U e s ω) I.δ)

/-- The drift added to the noise, on the interval from `τ` to the stopping time. -/
def θ (s : ℝ≥0) (ω : Ω) : ℝ :=
  if I.τ ω < s ∧ s ≤ I.σ (I.side ω) ω then I.Fe α β (I.side ω) s ω else 0

theorem cont_Fe {e : ℝ} (he : e ≠ 0) (ω : Ω) : Continuous fun t => I.Fe α β e t ω := by
  have h0 : ∀ t, I.ξ t ω ≠ 0 := fun t h => (I.pos t ω).ne' (by rw [h]; rfl)
  have hi : Continuous fun t => (I.ξ t ω)⁻¹ := (I.cξ ω).inv₀ h0
  unfold Fe thf
  refine (continuous_const.mul ((continuous_const.mul (Complex.continuous_im.comp hi)).sub
    (continuous_const.mul (Complex.continuous_re.comp hi)))).add ?_
  refine continuous_const.div (continuous_const.mul ((I.cU e ω).max continuous_const)) fun t => ?_
  exact mul_ne_zero he (lt_of_lt_of_le I.δ_pos (le_max_right _ _)).ne'

theorem adapted_Fe (e : ℝ) (t : ℝ≥0) : Measurable[𝓖 t] (I.Fe α β e t) := by
  have hi : Measurable[𝓖 t] fun ω => (I.ξ t ω)⁻¹ := (I.adξ t).inv
  unfold Fe thf
  exact (((Complex.measurable_im.comp hi).const_mul β).sub
    ((Complex.measurable_re.comp hi).const_mul α)).const_mul 2 |>.add
      (measurable_const.div (((I.adU e t).max measurable_const).const_mul e))

theorem isStronglyProgressive_θ : IsStronglyProgressive 𝓖 (I.θ α β) := by
  intro t
  refine Measurable.stronglyMeasurable ?_
  letI : MeasurableSpace Ω := 𝓖 t
  have hτm : Measurable fun ω => min (I.τ ω) t := EndPicard.measurable_min_stop I.hτ t
  have hσm : ∀ e, Measurable fun ω => min (I.σ e ω) t := fun e =>
    EndPicard.measurable_min_stop (I.isStoppingTime_σ e) t
  have hFm : ∀ e : ℝ, e ≠ 0 → Measurable fun p : Iic t × Ω => I.Fe α β e p.1 p.2 := fun e he => by
    have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (r : Iic t) (ω : Ω) => I.Fe α β e r ω)
      (fun ω => (I.cont_Fe α β he ω).comp continuous_subtype_val)
      (fun r => ((I.adapted_Fe α β e r).mono (𝓖.mono r.2) le_rfl).stronglyMeasurable)
    exact h.measurable
  have hside : MeasurableSet {ω | (I.ξ (min t (I.τ ω)) ω).arg ≤ π / 2} :=
    measurableSet_le (Complex.measurable_arg.comp
      (I.adapted_at_min (fun t => (I.adξ t).stronglyMeasurable) I.cξ t).measurable) measurable_const
  have hon : ∀ e, MeasurableSet {p : Iic t × Ω | min (I.τ p.2) t < (p.1 : ℝ≥0)
      ∧ (p.1 : ℝ≥0) ≤ min (I.σ e p.2) t} := fun e => by
    have h1 : Measurable fun p : Iic t × Ω => min (I.τ p.2) t :=
      Measurable.comp (g := fun ω => min (I.τ ω) t) hτm measurable_snd
    have h2 : Measurable fun p : Iic t × Ω => (p.1 : ℝ≥0) :=
      measurable_subtype_coe.comp measurable_fst
    have h3 : Measurable fun p : Iic t × Ω => min (I.σ e p.2) t :=
      Measurable.comp (g := fun ω => min (I.σ e ω) t) (hσm e) measurable_snd
    refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_le ?_ ?_)
    all_goals first
      | exact h1
      | exact h2
      | exact h3
      | exact measurable_coe_nnreal_real.comp h1
      | exact measurable_coe_nnreal_real.comp h2
      | exact measurable_coe_nnreal_real.comp h3
      | exact measurable_coe_nnreal_ennreal.comp h1
      | exact measurable_coe_nnreal_ennreal.comp h2
      | exact measurable_coe_nnreal_ennreal.comp h3
  have e : (fun p : Iic t × Ω => I.θ α β p.1 p.2)
      = fun p => if (I.ξ (min t (I.τ p.2)) p.2).arg ≤ π / 2 then
          (if min (I.τ p.2) t < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ min (I.σ 1 p.2) t
            then I.Fe α β 1 p.1 p.2 else 0)
        else (if min (I.τ p.2) t < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ min (I.σ (-1) p.2) t
            then I.Fe α β (-1) p.1 p.2 else 0) := by
    funext p
    obtain ⟨⟨s, hs⟩, ω⟩ := p
    have hs' : s ≤ t := hs
    have h1 : min (I.τ ω) t < s ↔ I.τ ω < s := by
      rw [min_lt_iff]
      exact or_iff_left (not_lt.2 hs')
    have h2 : ∀ e, s ≤ min (I.σ e ω) t ↔ s ≤ I.σ e ω := fun e => by
      rw [le_min_iff]
      exact and_iff_left hs'
    show I.θ α β s ω = _
    simp only [h1, h2]
    unfold θ
    by_cases hτ : I.τ ω < s
    swap
    · simp [hτ]
    have h3 : min t (I.τ ω) = I.τ ω := min_eq_right (hτ.le.trans hs')
    have h4 : I.side ω = if (I.ξ (min t (I.τ ω)) ω).arg ≤ π / 2 then 1 else -1 := by
      rw [h3]; rfl
    rw [h4]
    split_ifs <;> rfl
  rw [e]
  refine Measurable.ite (hside.preimage measurable_snd) ?_ ?_
  · exact Measurable.ite (hon 1) (hFm 1 one_ne_zero) measurable_const
  · exact Measurable.ite (hon (-1)) (hFm (-1) (by norm_num)) measurable_const

theorem norm_inv_ξ_le {s : ℝ≥0} {ω : Ω} (hs : s ≤ I.ρ ω) : ‖(I.ξ s ω)⁻¹‖ ≤ I.L := by
  rw [norm_inv]
  exact le_trans (inv_anti₀ (I.pos s ω) ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
    (I.him ω s hs)

def bd : ℝ := 2 * (|β| + |α|) * I.L + 2 * |α| / I.δ

theorem abs_θ_le (s : ℝ≥0) (ω : Ω) : |I.θ α β s ω| ≤ I.bd α β := by
  have h0 : 0 ≤ I.bd α β :=
    add_nonneg (mul_nonneg (by positivity) I.hL.le) (div_nonneg (by positivity) I.δ_pos.le)
  unfold θ
  split_ifs with h
  swap
  · rwa [abs_zero]
  have hs : s ≤ I.ρ ω := h.2.trans (I.σ_le _ ω)
  have hi := I.norm_inv_ξ_le hs
  unfold Fe thf bd
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) zero_le_two
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hi) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hi) (abs_nonneg _))
  · have he : |I.side ω| = 1 := by
      rcases I.side_or ω with h | h <;> rw [h] <;> simp
    have hm : I.δ ≤ max (I.U (I.side ω) s ω) I.δ := le_max_right _ _
    rw [abs_div, abs_mul, abs_mul, abs_two, he, one_mul, abs_of_pos (I.δ_pos.trans_le hm)]
    exact div_le_div_of_nonneg_left (by positivity) I.δ_pos hm

theorem continuousWithinAt_θ (u : ℝ≥0) (ω : Ω) :
    ContinuousWithinAt (fun s => I.θ α β s ω) (Iic u) u := by
  have he : I.side ω ≠ 0 := by
    rcases I.side_or ω with h | h <;> rw [h] <;> norm_num
  by_cases h1 : u ≤ I.τ ω
  · have h0 : ∀ s ≤ u, I.θ α β s ω = 0 := fun s hs => if_neg fun h => not_lt.2 (hs.trans h1) h.1
    exact continuousWithinAt_const.congr (fun s hs => h0 s hs) (h0 u le_rfl)
  have h1' : I.τ ω < u := lt_of_not_ge h1
  have hnb : ∀ᶠ s in 𝓝[Iic u] u, I.τ ω < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1')
  by_cases h2 : u ≤ I.σ (I.side ω) ω
  · refine (I.cont_Fe α β he ω).continuousWithinAt.congr_of_eventuallyEq ?_ (if_pos ⟨h1', h2⟩)
    filter_upwards [hnb, self_mem_nhdsWithin] with s hs hsu
    exact if_pos ⟨hs, le_trans hsu h2⟩
  have h2' : I.σ (I.side ω) ω < u := lt_of_not_ge h2
  refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => (0 : ℝ))
    (Iic u) u).congr_of_eventuallyEq ?_ (if_neg fun h => h2 h.2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2')] with s hs
  exact if_neg fun h => not_le.2 hs h.2

theorem isRiemannRegular_θ : IsRiemannRegular P (I.θ α β) :=
  ae_of_all _ fun ω => ae_of_all _ fun u => I.continuousWithinAt_θ α β u.toNNReal ω

theorem θ_eq_zero {T t : ℝ≥0} (ω : Ω) (hT : I.ρ ω ≤ T) (ht : T < t) : I.θ α β t ω = 0 :=
  if_neg fun h => not_lt.2 (h.2.trans ((I.σ_le _ ω).trans hT)) ht

/-- The identity of the law of sines, on the interval where the drift acts. -/
theorem θ_eq {s : ℝ≥0} {ω : Ω} (h1 : I.τ ω < s) (h2 : s ≤ I.σ (I.side ω) ω) :
    I.θ α β s ω = 2 * ((I.ξ s ω)⁻¹).im
      * (β + α * (cos (I.gm (I.side ω) s ω / 2) / sin (I.gm (I.side ω) s ω / 2))) := by
  obtain ⟨-, -, hU⟩ := I.good_of_le h1.le h2
  have hδ := I.δ_pos
  have hm : max (I.U (I.side ω) s ω) I.δ = I.U (I.side ω) s ω := max_eq_left (by linarith)
  rw [θ, if_pos ⟨h1, h2⟩, Fe, hm]
  exact drift_eq α β (I.side_or ω) (I.pos s ω) (by linarith : (0 : ℝ) < I.U (I.side ω) s ω).ne'

theorem abs_cot_le_one {s : ℝ≥0} {ω : Ω} (h1 : I.τ ω ≤ s) (h2 : s ≤ I.σ (I.side ω) ω) :
    |cos (I.gm (I.side ω) s ω / 2) / sin (I.gm (I.side ω) s ω / 2)| ≤ 1 := by
  have h := abs_le.1 (I.good_of_le h1 h2).1
  have hp := pi_gt_three
  set x := I.gm (I.side ω) s ω / 2 with hx
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (by rw [hx]; linarith [h.1])
    (by rw [hx]; linarith [h.2])
  have hc : cos (2 * x) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le
    (by rw [hx]; linarith [h.1]) (by rw [hx]; linarith [h.2])
  rw [cos_two_mul'] at hc
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact abs_le_of_sq_le_sq (by linarith) hs.le

theorem quadInt_θ_le
    (hck : ∀ ω s, I.τ ω ≤ s → s ≤ I.ρ ω →
      I.ck s ω - I.ck (I.τ ω) ω = ∫ r in (I.τ ω : ℝ)..s, 4 * ((I.ξ r.toNNReal ω)⁻¹).im ^ 2)
    (T : ℝ≥0) (ω : Ω) : quadInt (I.θ α β) T ω ≤ (|β| + |α|) ^ 2 := by
  set e := I.side ω with he
  set c := I.σ e ω with hc
  set clk : ℝ → ℝ := fun r => 4 * ((I.ξ r.toNNReal ω)⁻¹).im ^ 2 with hclk
  have hcont : Continuous clk := by
    have h0 : ∀ r : ℝ, I.ξ r.toNNReal ω ≠ 0 := fun r h => (I.pos r.toNNReal ω).ne' (by rw [h]; rfl)
    exact continuous_const.mul ((Complex.continuous_im.comp
      (((I.cξ ω).comp continuous_real_toNNReal).inv₀ h0)).pow 2)
  have hτc : (I.τ ω : ℝ) ≤ c := NNReal.coe_le_coe.2 (I.tau_le_σ e ω)
  have hle : ∀ r ∈ Ioc (0 : ℝ) T, I.θ α β r.toNNReal ω ^ 2
      ≤ (Ioc (I.τ ω : ℝ) c).indicator (fun r => (|β| + |α|) ^ 2 * clk r) r := by
    intro r hr
    have hr0 : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr.1.le
    have hiff : (I.τ ω < r.toNNReal ∧ r.toNNReal ≤ c) ↔ r ∈ Ioc (I.τ ω : ℝ) c := by
      rw [mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, hr0]
    by_cases h : I.τ ω < r.toNNReal ∧ r.toNNReal ≤ c
    swap
    · have h0 : I.θ α β r.toNNReal ω = 0 := by
        unfold θ
        rw [← he, ← hc, if_neg h]
      rw [h0, indicator_of_notMem (fun h' => h (hiff.2 h'))]
      norm_num
    rw [indicator_of_mem (hiff.1 h), I.θ_eq α β h.1 h.2, ← he]
    have hcot := I.abs_cot_le_one h.1.le h.2
    rw [← he] at hcot
    set k := cos (I.gm e r.toNNReal ω / 2) / sin (I.gm e r.toNNReal ω / 2)
    have hb : |β + α * k| ≤ |β| + |α| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hcot
    have hb2 : (β + α * k) ^ 2 ≤ (|β| + |α|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb2
      (show 0 ≤ clk r by rw [hclk]; positivity))
    simp only [hclk]
    ring
  have hI : Integrable ((Ioc (I.τ ω : ℝ) c).indicator fun r => (|β| + |α|) ^ 2 * clk r) :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((continuous_const.mul hcont).integrableOn_Ioc)
  have hnn : ∀ r, 0 ≤ (Ioc (I.τ ω : ℝ) c).indicator (fun r => (|β| + |α|) ^ 2 * clk r) r :=
    fun r => indicator_nonneg (fun x _ => by simp only [hclk]; positivity) r
  have h1 : quadInt (I.θ α β) T ω
      ≤ ∫ r, (Ioc (I.τ ω : ℝ) c).indicator (fun r => (|β| + |α|) ^ 2 * clk r) r := by
    unfold quadInt
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hI.integrableOn
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hle))) ?_
    exact setIntegral_le_integral hI (ae_of_all _ hnn)
  refine h1.trans ?_
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hτc,
    intervalIntegral.integral_const_mul]
  have h2 := hck ω c (I.tau_le_σ e ω) (I.σ_le e ω)
  have h3 : I.ck c ω - I.ck (I.τ ω) ω ≤ 1 := by
    have := (le_max_right _ _).trans (I.Z_nonpos e (le_refl c))
    rw [min_eq_right (I.tau_le_σ e ω)] at this
    linarith
  rw [← h2]
  exact mul_le_of_le_one_right (sq_nonneg _) h3

end IGBlueprint.PrintedIV.EndSigma.In
