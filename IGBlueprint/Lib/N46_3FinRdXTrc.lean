import IGBlueprint.Lib.N31_5FinRaFm
import IGBlueprint.Lib.N25_5Fin
import IGBlueprint.Lib.PlaneFieldChart

/-!
# Node 46.3, step `ReadStep`: the trace of a field at a bank

`Tr r m g`: the field `g` in the half disc of radius `r` has the boundary values of the function `m`, tested with countably many
tests along the diameter. `tr_odd`: two functions which are boundary values of one field differ by an odd function.
`tr_of_bank`: a free field has the boundary values of its mean through every bank chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N26_2 IGBlueprint.Lib.N26_6
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open N25_5BankRectangle N25_5BankTests N25_5BankPairing N25_5BankCovariance

/-- The one-dimensional densities. -/
def den (r : ℝ) (j : ℕ × ℕ) : ℝ → ℝ := dI (N25_5Fin.oddPart (LQGMetric.distGen ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ j))

/-- The tests. -/
def tb (r : ℝ) (j : ℕ × ℕ) (n : ℕ) : Test (hCap r) := bankTest (hCap r) (den r j) n

/-- The field `g` has the boundary values of `m` at the diameter. -/
def Tr (r : ℝ) (m : ℂ → ℝ) (g : Fld (hCap r)) : Prop :=
  ∀ j, Tendsto (fun n => g (tb r j n) - against m (tb r j n)) atTop (𝓝 0)

theorem den_spec {r : ℝ} (hr : 0 < r) (j : ℕ × ℕ) :
    smoothReal (den r j) ∧ ∃ ρ, 0 < ρ ∧ ρ < r ∧ tsupport (den r j) ⊆ Ioo (-ρ) ρ := by
  have h1 := N25_5Fin.oddPart_mem (r := r) (φ := LQGMetric.distGen ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ j)
    ⟨(LQGMetric.distGen ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ j).contDiff,
      (LQGMetric.distGen ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ j).hasCompactSupport,
      (LQGMetric.distGen ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ j).tsupport_subset⟩
  exact N25_5Fin.trace_support h1.1 h1.2.2 hr

/-- **Two boundary values of one field.** -/
theorem tr_odd {r : ℝ} (hr : 0 < r) {m m' : ℂ → ℝ} {g : Fld (hCap r)} (h : Tr r m g) (h' : Tr r m' g)
    (hm : Harmonic (halfDisk r) m) (hm' : Harmonic (halfDisk r) m')
    (hi : LocallyIntegrableOn (oddExt fun z => m z - m' z) (Metric.ball (0 : ℂ) r)) :
    oddAcross r fun z => m z - m' z := by
  have hh : Harmonic (halfDisk r) fun z => m z - m' z := fun w hw => (hm w hw).sub (hm' w hw)
  refine N25_5Fin.oddAcross_of_countable hr hh hi fun j => ?_
  refine ((h' j).sub (h j)).congr' ?_ |>.trans (by rw [sub_zero])
  have hc : ContinuousOn m (halfDisk r) := fun w hw => (hm w hw).1.continuousAt.continuousWithinAt
  have hc' : ContinuousOn m' (halfDisk r) := fun w hw => (hm' w hw).1.continuousAt.continuousWithinAt
  have hpt : points (hCap r) = halfDisk r := N27_1Q3.points_hCap _
  have hint : ∀ {u : ℂ → ℝ}, ContinuousOn u (halfDisk r) → ∀ n, Integrable fun z => u z * tb r j n z := fun {u} hu n =>
    N4_6FieldCompose.integrable_mul_test (U := hCap r) (by rw [hpt]; exact hu) _
  filter_upwards with n
  have : against (fun z => m z - m' z) (tb r j n) = against m (tb r j n) - against m' (tb r j n) := by
    unfold against
    rw [← integral_sub (hint hc n) (hint hc' n)]
    exact integral_congr_ae (.of_forall fun z => by ring)
  show g (tb r j n) - against m' (tb r j n) - (g (tb r j n) - against m (tb r j n)) = _
  have e : against (fun z => m z - m' z) (bankTest (hCap r) (dI (N25_5Fin.oddPart
      (LQGMetric.distGen ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ j))) n) = against (fun z => m z - m' z) (tb r j n) := rfl
  rw [e, this]; ring

/-- The boundary values of a free field in its own window. -/
theorem tr_free {W : Window} (hW : LQGMetric.ZBAdmissible W) {m : ℂ → ℝ} (hm : Harmonic (points W) m) {r : ℝ} {f : ℂ → ℂ}
    {τ : ℂ → ℝ} (hf : bankChart (points W) r f) (hτ : ContinuousOn τ (halfDisk r)) (σ : ℝ) :
    ∀ᵐ u ∂gffLaw W m, Tr r (fun z => m (f z) - σ * τ z) (coordField (hCap r) f τ σ u) := by
  have hpt : points (hCap r) = halfDisk r := N27_1Q3.points_hCap _
  have hmc : ContinuousOn m (points W) := fun w hw => (hm w hw).1.continuousAt.continuousWithinAt
  have hG := N25_2.gff_gffLaw hW (hmc.locallyIntegrableOn W.isOpen.measurableSet)
  have hd : DifferentiableOn ℂ f (points (hCap r)) := by rw [hpt]; exact hf.2.1
  have hi : InjOn f (points (hCap r)) := by rw [hpt]; exact hf.2.2.1
  have hU : MapsTo f (points (hCap r)) (points W) := by rw [hpt]; exact hf.2.2.2.1
  obtain ⟨P, hP, -, hap⟩ := PlaneTurn.pullAdd_formula_with_testValues hd hi hU
  have hPe : ∀ ψ : Test (hCap r), ((P ψ : Test W) : ℂ → ℝ) = confPushTest (bankBijection hf) ψ := fun ψ => by
    funext y
    rw [hP]
    have h1 : f '' points (hCap r) = ((bankImage hf : Window) : Set ℂ) := by rw [hpt]; rfl
    rw [h1]
    rfl
  refine ae_all_iff.2 fun j => ?_
  obtain ⟨hs, ρ, hρ, hρr, hsup⟩ := den_spec hf.1 j
  have hlim : ∀ᶠ n : ℕ in atTop, ρ + ((2:ℝ)^n)⁻¹ < (ρ + r) / 2 := by
    have h1 : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [h1.eventually (gt_mem_nhds (show 0 < (r - ρ) / 2 by linarith))] with n hn
    linarith
  set C := (2*Real.pi)*(∫ x in -ρ..ρ, (den r j x)^2)*(∫ y in (0:ℝ)..1, (bb y)^2) with hC
  have hC0 : 0 ≤ |C| := abs_nonneg _
  have h1 := N28_3.ae_centered_gff_geometric hG (fun n => P (tb r j n)) |C| hC0 (by
    filter_upwards [hlim] with n hn
    have h2 := (bankTest_cov_decay hf le_rfl hρ.le hs hsup hn (by linarith : (ρ + r) / 2 < r)).2
    rw [hPe]
    refine h2.trans ?_
    rw [one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  filter_upwards [h1] with u hu
  refine hu.congr fun n => ?_
  have hb : ContinuousOn (fun z => -σ * τ z) (points (hCap r)) := by rw [hpt]; exact continuousOn_const.mul hτ
  have e1 : coordField (hCap r) f τ σ u (tb r j n) = u (P (tb r j n)) + ∫ z, -σ * τ z * tb r j n z := hap _ hb u _
  have e2 : ∫ z, m z * P (tb r j n) z = ∫ z, m (f z) * tb r j n z := by
    rw [hPe]
    exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (bankBijection hf) _ m
  have hint : ∀ {v : ℂ → ℝ}, ContinuousOn v (points (hCap r)) → Integrable fun z => v z * tb r j n z := fun {v} hv =>
    N4_6FieldCompose.integrable_mul_test hv _
  have e3 : against (fun z => m (f z) - σ * τ z) (tb r j n) =
      (∫ z, m (f z) * tb r j n z) + ∫ z, -σ * τ z * tb r j n z := by
    unfold against
    refine Eq.trans ?_ (integral_add (hint (v := fun z => m (f z)) (hmc.comp hd.continuousOn hU)) (hint hb))
    exact integral_congr_ae (.of_forall fun z => by ring)
  show u (P (tb r j n)) - ∫ z, m z * P (tb r j n) z = _
  rw [e1, e2, e3]; ring

/-- **The boundary values of a free field through a chart.** -/
theorem tr_of_bank {U W : Window} (hWU : W ≤ U) (hW : LQGMetric.ZBAdmissible W) {m : ℂ → ℝ}
    (hm : Harmonic (points W) m) {μ : Measure (Fld U)} (hμ : μ.map (restrictField W) = gffLaw W m) {r : ℝ} {f : ℂ → ℂ}
    {τ : ℂ → ℝ} (hf : bankChart (points W) r f) (hτ : ContinuousOn τ (halfDisk r)) (σ : ℝ) :
    ∀ᵐ u ∂μ, Tr r (fun z => m (f z) - σ * τ z) (coordField (hCap r) f τ σ u) := by
  have hpt : points (hCap r) = halfDisk r := N27_1Q3.points_hCap _
  have h1 := tr_free hW hm hf hτ σ
  rw [← hμ] at h1
  filter_upwards [ae_of_ae_map (N25_2.measurable_restrictField hWU).aemeasurable h1] with u hu
  rwa [N27_1Fin.coord_cut hWU σ (by rw [hpt]; exact hf.2.1) (by rw [hpt]; exact hf.2.2.1)
    (by rw [hpt]; exact hf.2.2.2.1) (by rw [hpt]; exact hτ)] at hu

/-- The boundary values are compared with a function with a limit. -/
theorem tr_const {r v : ℝ} (hr : 0 < r) {m : ℂ → ℝ} {g : Fld (hCap r)} (h : Tr r m g) (hm : ContinuousOn m (halfDisk r))
    (hl : ∀ x ∈ Ioo (-r) r, Tendsto m (𝓝[halfDisk r] (x : ℂ)) (𝓝 v)) : Tr r (fun _ => v) g := by
  intro j
  have hpt : points (hCap r) = halfDisk r := N27_1Q3.points_hCap _
  obtain ⟨hs, ρ, hρ, hρr, hsup⟩ := den_spec hr j
  obtain ⟨T, hT⟩ := (isCompact_Icc (a := -ρ) (b := ρ)).exists_bound_of_continuousOn hs.continuous.continuousOn
  obtain ⟨T', hT'⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn bb_spec.1.continuous.continuousOn
  have hb1 : ∀ x, |den r j x| ≤ |T| := fun x => by
    by_cases hx : x ∈ Icc (-ρ) ρ
    · exact (hT x hx).trans (le_abs_self _)
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (Ioo_subset_Icc_self (hsup h')), abs_zero]
      exact abs_nonneg _
  have hb2 : ∀ t, |bb t| ≤ |T'| := fun t => by
    by_cases ht : t ∈ Icc (1 / 2 : ℝ) 1
    · exact (hT' t ht).trans (le_abs_self _)
    · rw [bb_spec.2.1 t fun h' => ht (Ioo_subset_Icc_self h'), abs_zero]
      exact abs_nonneg _
  have key : Tendsto (fun n => against m (tb r j n) - against (fun _ => v) (tb r j n)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    set S := |T| * |T'| + 1 with hS
    have hS0 : 0 < S := by positivity
    set e := ε / (2 * ρ * S + 1) with he
    have he0 : 0 < e := by positivity
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ Icc (-ρ) ρ, 0 < t → |m (x + t * Complex.I) - v| < e := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
      have hxr : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1 := (hl x hxr).eventually (Metric.ball_mem_nhds v he0)
      rw [eventually_nhdsWithin_iff] at h1
      have h2 : Tendsto (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I) (𝓝 ((0 : ℝ), x)) (𝓝 (x : ℂ)) := by
        have : Continuous fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I := by fun_prop
        have h3 := this.tendsto ((0 : ℝ), x)
        simpa using h3
      have h4 : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ Metric.ball (0 : ℂ) r := Metric.isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 hxr)
      filter_upwards [h2.eventually h1, h2.eventually h4] with q hq hq' ht
      refine hq ⟨?_, hq'⟩
      show 0 < ((q.2 : ℂ) + q.1 * Complex.I).im
      simpa using ht
    have h1 : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hnear
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.eventually (gt_mem_nhds hη)).and
      (h1.eventually (gt_mem_nhds (show 0 < r - ρ by linarith))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn1, hn2⟩ := hN n hn
    have hd : (0:ℝ) < 2 ^ n := by positivity
    have hex := bankTest_exact hρ.le hs hsup (n := n) (r := r) (by linarith)
    have hsR : tsupport (tb r j n : ℂ → ℝ) ⊆ bankRect (-ρ) ρ ((2:ℝ)^n)⁻¹ := by
      rw [show (tb r j n : ℂ → ℝ) = _ from hex]; exact transverse_support_rect hd hsup
    have hsum : against m (tb r j n) - against (fun _ => v) (tb r j n) =
        ∫ z in bankRect (-ρ) ρ ((2:ℝ)^n)⁻¹, (m z - v) * tb r j n z := by
      unfold against
      rw [← integral_sub (N4_6FieldCompose.integrable_mul_test (U := hCap r) (by rw [hpt]; exact hm) _)
        (N4_6FieldCompose.integrable_mul_test (U := hCap r) continuousOn_const _),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
      · exact integral_congr_ae (.of_forall fun z => by ring)
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hsR h'), mul_zero]
    have hvol : volume (bankRect (-ρ) ρ ((2:ℝ)^n)⁻¹) = ENNReal.ofReal (2 * ρ) * ENNReal.ofReal ((2:ℝ)^n)⁻¹ := by
      rw [N25_5Fin.volume_bankRect]; congr 2; ring
    have hbd : ‖∫ z in bankRect (-ρ) ρ ((2:ℝ)^n)⁻¹, (m z - v) * tb r j n z‖ ≤
        e * (S * 2 ^ n) * (volume (bankRect (-ρ) ρ ((2:ℝ)^n)⁻¹)).toReal := by
      refine norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        fun z hz => ?_
      have hz1 : z.re ∈ Ioc (-ρ) ρ := hz.1
      have hz2 : z.im ∈ Ioc 0 ((2:ℝ)^n)⁻¹ := hz.2
      have h3 := hη' (y := z.im) (by rw [Real.dist_eq, sub_zero, abs_of_pos hz2.1]; exact hz2.2.trans_lt hn1) z.re (Ioc_subset_Icc_self hz1) hz2.1
      rw [Complex.re_add_im] at h3
      rw [norm_mul]
      refine mul_le_mul h3.le ?_ (norm_nonneg _) he0.le
      rw [show (tb r j n : ℂ → ℝ) = _ from hex, Real.norm_eq_abs]
      show |den r j z.re * 2 ^ n * bb (2 ^ n * z.im)| ≤ _
      rw [abs_mul, abs_mul, abs_of_pos hd]
      calc |den r j z.re| * 2 ^ n * |bb (2 ^ n * z.im)| ≤ |T| * 2 ^ n * |T'| := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hb1 _) hd.le) (hb2 _) (abs_nonneg _) (by positivity)
        _ ≤ S * 2 ^ n := by rw [hS]; nlinarith
    rw [Real.dist_eq, sub_zero, hsum]
    refine (Real.norm_eq_abs _ ▸ hbd).trans_lt ?_
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have : e * (S * 2 ^ n) * (2 * ρ * ((2:ℝ) ^ n)⁻¹) = e * (2 * ρ * S) := by field_simp
    rw [this, he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := (h j).add key
  rw [add_zero] at this
  exact this.congr fun n => by ring

end IGBlueprint.Lib.N46_3Fin.RdX
