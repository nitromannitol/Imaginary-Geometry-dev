import IGBlueprint.Lib.N22_1LevCenter
import IGBlueprint.Lib.N22_1FinCharDef
import IGBlueprint.Lib.N22_1FinFlatCM
import IGBlueprint.Lib.N22_1FinLims
import IGBlueprint.Lib.N22_1Noise
import IGBlueprint.Lib.N22_1PDict
import IGBlueprint.Lib.N21_3FinApprox

/-!
# Node 22.1, uniqueness of the lift: records, variances and flat moments

* `down`, `down_rec`: the record at an earlier stopped time is a function of the later one.
* `green_bound0`: the Green form of a test of mass zero is bounded, uniformly over all domains.
* `off_early`: the trace at an early time misses the support of a test off the origin.
* `flat_moment`: a test of mass zero is square integrable where a test of mass one is bounded.
* `exists_off_seq`: approximation of a test by tests off the origin, almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Uni

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

variable {V : Window} {p : Seed}

/-! ### Records -/

theorem measurable_abs2 :
    Measurable fun x : ℝ × RayPath => (rayDecode x.2).absolute x.1 := by
  have key : ∀ {β : Type} [TopologicalSpace β] [MeasurableSpace β] [PseudoMetrizableSpace β]
      [BorelSpace β] (u : RayPath → ℝ → β), (∀ s, Continuous (u s)) →
      (∀ t, Measurable fun s => u s t) → ∀ t, Measurable fun x : ℝ × RayPath => u x.2 (min x.1 t) := by
    intro β _ _ _ _ u hc hm t
    have h := measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) (s : RayPath) => u s t)
      (fun s => hc s) hm
    exact h.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
  have hg : ∀ x : ℝ × RayPath, (rayDecode x.2).absolute x.1 ∈ Good := fun x =>
    good_absolute (rayDecode_good _) _
  refine measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact key (fun s => (rayDecode s).U) (fun s => (rayDecode_good s).1)
      (fun t => (measurable_rayU t).comp measurable_rayDecode) t
  · exact key (fun s => (rayDecode s).X) (fun s => (rayDecode_good s).2.2)
      (fun t => (measurable_rayX t).comp measurable_rayDecode) t
  · exact key (fun s => (rayDecode s).η) (fun s => (rayDecode_good s).2.1)
      (fun t => (N22_1Fin.measurable_rayη t).comp measurable_rayDecode) t
  · classical
    have : (fun x : ℝ × RayPath => decide (Continuous ((rayDecode x.2).absolute x.1).U ∧
        Continuous ((rayDecode x.2).absolute x.1).η)) = fun _ => true :=
      funext fun x => decide_eq_true ⟨(hg x).1, (hg x).2.1⟩
    convert measurable_const (a := true) using 1
  · classical
    have : (fun x : ℝ × RayPath => decide (Continuous ((rayDecode x.2).absolute x.1).X)) =
        fun _ => true := funext fun x => decide_eq_true (hg x).2.2
    convert measurable_const (a := true) using 1

/-- the record at the time `a`, from a later record -/
def down (a : ℝ) (y : ℝ × PlaneRay) : ℝ × PlaneRay :=
  (min a y.1, (rayDecode (rayCode y.2)).absolute (min a y.1))

theorem measurable_down (a : ℝ) : Measurable (down a) := by
  have h1 : Measurable fun y : ℝ × PlaneRay => min a y.1 := measurable_const.min measurable_fst
  exact h1.prodMk (measurable_abs2.comp (h1.prodMk (measurable_rayCode.comp measurable_snd)))

/-- **An earlier record is a function of a later one.** -/
theorem down_rec (V : Window) {a b : ℝ} (hab : a ≤ b) (s : RayPath) :
    down a (recP V b s) = recP V a s := by
  have h1 : min a (min b ((rayDecode s).exitTime V)) = min a ((rayDecode s).exitTime V) := by
    rw [← min_assoc, min_eq_left hab]
  have hg : (rayDecode s).absolute (min b ((rayDecode s).exitTime V)) ∈ Good :=
    good_absolute (rayDecode_good s) _
  show (min a (min b ((rayDecode s).exitTime V)),
    (rayDecode (rayCode ((rayDecode s).absolute (min b ((rayDecode s).exitTime V))))).absolute
      (min a (min b ((rayDecode s).exitTime V)))) =
    (min a ((rayDecode s).exitTime V), (rayDecode s).absolute (min a ((rayDecode s).exitTime V)))
  rw [rayDecode_rayCode hg, h1, absolute_absolute _ (min_le_min_right _ hab)]

/-! ### Variances -/

/-- **The Green form of a test of mass zero is bounded, uniformly over all domains.** -/
theorem green_bound0 {φ : TestC} (hφ : mass φ = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Set ℂ, Pit A →
    greenCov A φ φ ≤ C := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC, h⟩ := N22_1PDict.local_sub unitT mass_unitT R
  set W := ∫ z in Metric.closedBall (0 : ℂ) R, φ z ^ 2 with hW
  have hW0 : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
  refine ⟨W * C, by positivity, fun A hA => ?_⟩
  refine gc_le (A := hA.op) hA.anch hA.ne (by positivity) fun f => ?_
  have hf : f.1 ∈ N22_1PDict.ZT := zs_mono le_top f.2
  have hfc : Continuous f.1 := f.2.1.continuous
  set c := ∫ y, f.1 y * unitT y with hc
  have hi1 : Integrable (fun z => f.1 z * φ z) :=
    (hfc.mul φ.continuous).integrable_of_hasCompactSupport f.2.2.1.mul_right
  have hi2 : Integrable (φ : ℂ → ℝ) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have e1 : ∫ z, f.1 z * φ z = ∫ z in Metric.closedBall (0 : ℂ) R, φ z * (f.1 z - c) := by
    have e2 : ∫ z in Metric.closedBall (0 : ℂ) R, φ z * (f.1 z - c) =
        ∫ z, φ z * (f.1 z - c) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hR h), zero_mul]
    have e3 : ∀ z, φ z * (f.1 z - c) = f.1 z * φ z - c * φ z := fun z => by ring
    rw [e2]
    simp only [e3]
    rw [integral_sub hi1 (hi2.const_mul c), integral_const_mul, show ∫ z, φ z = 0 from hφ,
      mul_zero, sub_zero]
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall _ _
  have hfc' : Continuous fun z => f.1 z - c := hfc.sub continuous_const
  have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict (Metric.closedBall (0 : ℂ) R))
    ((φ.continuous.pow 2).continuousOn.integrableOn_compact hK)
    ((hfc'.pow 2).continuousOn.integrableOn_compact hK)
    ((φ.continuous.mul hfc').continuousOn.integrableOn_compact hK)
  rw [e1, en_eq_grad f.2, mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left (h _ hf) hW0)

/-- The trace at an early time misses the support of a test off the origin. -/
theorem off_early {ρ : ℝ} {φ : TestC} (hφ : OffZero ρ φ) {S : ℝ}
    (hS : 4 * Real.exp S ≤ ρ) {e : PlaneRay} (he : Adm p V e) (h : S ≤ e.exitTime V) :
    tsupport φ ⊆ e.outside S := fun z hz => by
  have hf := N22_1Lev.adm_disk he h
  refine exterior_subset_outside hf ?_
  by_contra hh
  have h1 := (KoebeAreaBound.exterior_estimates hf (mem_insert _ _)).1 z hh
  linarith [hφ z hz]

/-! ### The flat field -/

theorem hasGaussianLaw_wp {φ : TestC} (hφ : mass φ = 0) :
    HasGaussianLaw (fun x : Fld ⊤ => x φ) N22_1Fin.wpLaw ∧
      ∫ x, x φ ^ 2 ∂N22_1Fin.wpLaw = planeCov φ φ := by
  have hh := wpLaw_spec.2
  have hL : HasGaussianLaw (fun x : Fld ⊤ => x φ) N22_1Fin.wpLaw :=
    hh.gaussian.hasGaussianLaw_eval ⟨φ, hφ⟩
  refine ⟨hL, ?_⟩
  have hvar : Var[fun x : Fld ⊤ => x φ; N22_1Fin.wpLaw] = planeCov φ φ := by
    rw [← covariance_self hL.aemeasurable]
    refine (hh.covariance_eq ⟨φ, hφ⟩ ⟨φ, hφ⟩).trans ?_
    unfold planeCov logCov
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show _ = _
    ring
  have h0 : ∫ x : Fld ⊤, x φ ∂N22_1Fin.wpLaw = 0 := hh.centered ⟨φ, hφ⟩
  rwa [variance_of_integral_eq_zero hL.aemeasurable h0] at hvar

theorem wp_lintegral_sq {φ : TestC} (hφ : mass φ = 0) :
    ∫⁻ x : Fld ⊤, ENNReal.ofReal (x φ ^ 2) ∂N22_1Fin.wpLaw = ENNReal.ofReal (planeCov φ φ) := by
  obtain ⟨hL, h⟩ := hasGaussianLaw_wp hφ
  rw [← ofReal_integral_eq_lintegral_ofReal hL.memLp_two.integrable_sq
    (Eventually.of_forall fun g => sq_nonneg _), h]

/-- **A test of mass zero is square integrable where a test of mass one is bounded.** -/
theorem flat_moment {φ ψ : TestC} (hφ : mass φ = 0) (hψ : mass ψ = 1) (K : ℝ) :
    ∫⁻ x in {x : Fld ⊤ | |x ψ| ≤ K}, ENNReal.ofReal (x φ ^ 2) ∂flat < ⊤ := by
  have hev : ∀ χ : TestC, Measurable fun x : Fld ⊤ => x χ := fun χ => measurable_distOn_apply _
  have hs : MeasurableSet {x : Fld ⊤ | |x ψ| ≤ K} :=
    measurableSet_le ((hev ψ).abs) measurable_const
  have hm : Measurable fun x : Fld ⊤ => ENNReal.ofReal (x φ ^ 2) :=
    ((hev φ).pow_const 2).ennreal_ofReal
  rw [← lintegral_indicator hs, lintegral_flat (hm.indicator hs)]
  have e : ∀ (x : Fld ⊤) (c : ℝ), {x : Fld ⊤ | |x ψ| ≤ K}.indicator
      (fun x : Fld ⊤ => ENNReal.ofReal (x φ ^ 2)) (shift x c) =
      ENNReal.ofReal (x φ ^ 2) * (Metric.closedBall (-(x ψ)) K).indicator (fun _ => 1) c := by
    intro x c
    have h1 : shift x c φ = x φ := by rw [N21_2.shift_apply, hφ, mul_zero, add_zero]
    have h2 : shift x c ψ = x ψ + c := by rw [N21_2.shift_apply, hψ, mul_one]
    have h3 : shift x c ∈ {x : Fld ⊤ | |x ψ| ≤ K} ↔ c ∈ Metric.closedBall (-(x ψ)) K := by
      rw [mem_ofPred_eq, h2, Metric.mem_closedBall, Real.dist_eq]
      rw [show c - -(x ψ) = x ψ + c by ring]
    by_cases hc : c ∈ Metric.closedBall (-(x ψ)) K
    · rw [indicator_of_mem (h3.2 hc), indicator_of_mem hc, h1, mul_one]
    · rw [indicator_of_notMem fun h => hc (h3.1 h), indicator_of_notMem hc, mul_zero]
  simp only [e]
  have e2 : ∀ x : Fld ⊤, ∫⁻ c : ℝ, ENNReal.ofReal (x φ ^ 2) *
      (Metric.closedBall (-(x ψ)) K).indicator (fun _ => 1) c =
      ENNReal.ofReal (x φ ^ 2) * ENNReal.ofReal (2 * K) := fun x => by
    rw [lintegral_const_mul _ (measurable_const.indicator Metric.isClosed_closedBall.measurableSet),
      lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const, one_mul,
      Real.volume_closedBall]
  simp only [e2]
  rw [lintegral_mul_const _ hm, wp_lintegral_sq hφ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Approximation by tests off the origin.** -/
theorem exists_off_seq (φ : TestC) : ∃ χ : ℕ → TestC, (∀ n, ∃ δ, 0 < δ ∧ OffZero δ (χ n)) ∧
    ∀ᵐ x ∂flat, Tendsto (fun n => x (χ n)) atTop (𝓝 (x φ)) := by
  obtain ⟨ψ, hψ⟩ := exists_center default 0
  have hρ : (0 : ℝ) < 160 * Real.exp 0 := by positivity
  have hv := planeCov_remT φ ψ
  have hex : ∀ k : ℕ, ∃ n, planeCov (remT φ ψ n) (remT φ ψ n) ≤ (1 / 4) ^ k := fun k =>
    ((hv.eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 4) ^ k by positivity)))).exists
  choose n hn using hex
  refine ⟨fun k => offT φ ψ (n k), fun k => offT_off φ hρ hψ.off (n k), ?_⟩
  let ζ : ℕ → TestC := fun k => remT φ ψ (n k)
  have hζ : ∀ k, mass (ζ k) = 0 := fun k => mass_remT φ hψ.mass_one _
  have hm : ∀ k, Measurable fun x : Fld ⊤ => ENNReal.ofReal (x (ζ k) ^ 2) := fun k =>
    ((measurable_distOn_apply _).pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ x : Fld ⊤, ∑' k, ENNReal.ofReal (x (ζ k) ^ 2) ∂N22_1Fin.wpLaw < ⊤ := by
    rw [lintegral_tsum fun k => (hm k).aemeasurable]
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans_lt summ_quarter
    rw [wp_lintegral_sq (hζ k)]
    exact ENNReal.ofReal_le_ofReal (hn k)
  have h2 := lintegral_flat_zero (Measurable.tsum hm) (fun x c => by
    have : ∀ k, shift x c (ζ k) = x (ζ k) := fun k => by
      rw [N21_2.shift_apply, hζ, mul_zero, add_zero]
    simp only [this]) h1
  filter_upwards [h2] with x hx
  have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h4 : Tendsto (fun k => x (ζ k) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    exact this.congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
  have h5 := h4.sqrt
  rw [Real.sqrt_zero] at h5
  have h6 : Tendsto (fun k => x (ζ k)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 (h5.congr fun k => Real.sqrt_sq_eq_abs _)
  have h7 := h6.const_sub (x φ)
  rw [sub_zero] at h7
  refine h7.congr fun k => ?_
  show _ = x ((1 : ℝ) • φ + (-1 : ℝ) • ζ k)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

end IGBlueprint.Lib.N22_1Uni
