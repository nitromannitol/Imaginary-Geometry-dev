import MoT.S03F2A
import MoT.S03F1G

/-!
# F2, part B: the local field of one bounded open set, and its covariances with the pinned field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovExt LQGMetric.MarkovZB LQGMetric.MarkovHarm
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace MoT.S03F2

open MoT.S03F1

variable {V : Window} {σ : Measure ℂ}

/-! ## The pinned kernel -/

theorem good_pin (hσ : IsPin ⊤ σ) : Good (⊤ : Window) kerC σ := good_of_pin .plane hσ

theorem ker_pin (hσ : IsPin ⊤ σ) : Ker (⊤ : Window) (pinKer kerC σ) := by
  refine ⟨fun z w => by unfold pinKer; rw [kerC_symm]; ring, fun φ ψ => ?_⟩
  have h1 := (ker_kerC ⊤).int φ ψ
  have h2 := (integrable_mul_cont φ hσ.cont).mul_prod (integrable_test ψ)
  have h3 := (integrable_test φ).mul_prod (integrable_mul_cont ψ hσ.cont)
  have h4 := ((integrable_test φ).mul_prod (integrable_test ψ)).const_mul (∫ u, pot kerC σ u ∂σ)
  refine (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, pinKer]; ring

/-- `∬ (-Δf/2π) K_σ ψ = ∫ ψ f` for `f ∈ C_c^∞(V)` if the pin does not charge `V`. -/
theorem pair_pin_lp (hσ : IsPin ⊤ σ) (h0 : σ (V : Set ℂ) = 0) (f : zsSub (V : Set ℂ)) (ψ : PlaneTest) :
    pair (pinKer kerC σ) (lp f) ψ = ∫ x, ψ x * f.1 x := by
  have hG := good_pin hσ
  have hm : ∫ z, lp f z = 0 := integral_cmTest _
  have hp : ∫ z, lp f z * pot kerC σ z = 0 := by
    rw [swap_pot kerC_symm hG]
    refine integral_eq_zero_of_ae ?_
    have h1 : ∀ᵐ u ∂σ, u ∉ (V : Set ℂ) := by simpa [ae_iff] using h0
    filter_upwards [h1] with u hu
    have : potT kerC (lp f) u = f.1 u := integral_negLog_mul_cmTest (zsTest f.2) u
    rw [this]
    exact image_eq_zero_of_notMem_tsupport fun h => hu (f.2.2.2 h)
  have hc : pair kerC (lp f) ψ = ∫ x, ψ x * f.1 x := by
    rw [pair_symm (ker_kerC ⊤)]
    refine Eq.trans ?_ (logCov_cmTest_right (zsTest f.2) ψ)
    unfold pair logCov kerC
    refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae
      (Eventually.of_forall fun w => ?_))
    change _ = ψ z * (-Real.log ‖z - w‖) * lp f w
    ring
  have h1 := pair_add_add (ker_pin hσ) (lp f) ψ
  have h2 := pair_add_add (ker_kerC ⊤) (lp f) ψ
  have hd := fun χ : PlaneTest => pair_pin (ker_kerC ⊤) χ (∫ u, pot kerC σ u ∂σ)
    (integrable_mul_cont χ hσ.cont)
  have e1 : ∫ z, (lp f + ψ) z = ∫ z, ψ z := by
    change ∫ z, (lp f z + ψ z) = _
    rw [integral_add (integrable_test _) (integrable_test _), hm, zero_add]
  have e2 : ∫ z, (lp f + ψ) z * pot kerC σ z = ∫ z, ψ z * pot kerC σ z := by
    have : ∀ z, (lp f + ψ) z * pot kerC σ z = lp f z * pot kerC σ z + ψ z * pot kerC σ z :=
      fun z => add_mul _ _ _
    simp only [this]
    rw [integral_add (integrable_mul_cont _ hσ.cont) (integrable_mul_cont _ hσ.cont), hp, zero_add]
  have d1 := hd (lp f + ψ)
  have d2 := hd (lp f)
  have d3 := hd ψ
  rw [e1, e2, h2] at d1
  rw [hm] at d2
  change pair (pinKer kerC σ) _ _ = _ at d1 d2 d3
  rw [d1, d2, d3, hc] at h1
  linarith

/-! ## One bounded open set -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `Y` is the local part of `G` in `V`, extended by zero. -/
structure Part (P : Measure Ω) (G : Ω → PlaneField) (V : Window) (Y : Ω → PlaneField) : Prop where
  meas : Measurable Y
  zb : IsZeroBoundaryGFF V (fun ω => restrictTo V (Y ω)) P
  ext : CONF.IsZBExtField V Y P
  harm : ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (V : Set ℂ) ∧
    ∀ φ : Test V, restrictTo V (G ω - Y ω) φ = ∫ x, g x * φ x
  off : ∀ ω, ∀ φ : PlaneTest, Disjoint (tsupport φ) (closure (V : Set ℂ)) → Y ω φ = 0

theorem exists_part {G : Ω → PlaneField} (hG : IsWholePlaneGFF G P)
    (hV : Bornology.IsBounded (V : Set ℂ)) : ∃ Y, Part P G V Y := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : ℂ)
  have hr : 0 < |R| + 1 := by positivity
  have hd : Disjoint (V : Set ℂ) (Metric.sphere 0 (|R| + 1)) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := hR hx
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_sphere_zero_iff_norm] at hx'
    linarith [le_abs_self R]
  set ρ := |R| + 1
  have hn : ∀ᵐ ω ∂P, circleAvg (CONF.recField G ρ 0 ω) ρ 0 = 0 := by
    filter_upwards [CircleAvg.ae_circleAvg_addConst hG 0 hr] with ω hω
    simp only [CONF.recField, hω, add_neg_cancel]
  obtain ⟨hh, Y, hdec, hharm, -, -, hzb, hvan, -, hext⟩ :=
    CONF.markov_normAt_ext P (CONF.recField G ρ 0) (CONF.isWholePlaneGFF_recField hG ρ 0) hr 0 hn V hd hV
  refine ⟨Y, hext.measurable, hzb, hext, ?_, fun ω φ hφ => ?_⟩
  · filter_upwards [hharm] with ω ⟨g, hg, hgφ⟩
    refine ⟨fun x => g x + circleAvg (G ω) ρ 0, fun x hx => (hg x hx).add
      (InnerProductSpace.harmonicAt_const _), fun φ => ?_⟩
    have hφe : ⇑(LQGMetric.GM.testIncl V ⊤ φ) = φ := LQGMetric.GM.coe_testIncl le_top φ
    have h1 : hh ω (LQGMetric.GM.testIncl V ⊤ φ) = ∫ x, g x * φ x := hgφ φ
    have h2 := congrArg (fun T : DistC => T (LQGMetric.GM.testIncl V ⊤ φ)) (hdec ω)
    change CONF.recField G ρ 0 ω _ = hh ω _ + Y ω _ at h2
    rw [CONF.recField, GFFInv.addConst_apply, hφe, h1] at h2
    change G ω (LQGMetric.GM.testIncl V ⊤ φ) - Y ω (LQGMetric.GM.testIncl V ⊤ φ) = _
    have hgi : Integrable fun x => g x * φ x := by
      have hc : Continuous fun x => g x * φ x := by
        refine continuous_iff_continuousAt.2 fun x => ?_
        by_cases hx : x ∈ (V : Set ℂ)
        · exact (hg x hx).1.continuousAt.mul φ.continuous.continuousAt
        · have hx' : x ∉ tsupport φ := fun h => hx (φ.tsupport_subset h)
          have : (fun x => g x * φ x) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
            simp [hy]
          exact continuousAt_const.congr this.symm
      exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    simp only [add_mul]
    rw [integral_add hgi ((integrable_test φ).const_mul _), integral_const_mul]
    linarith
  · have h1 : tsupport φ ⊆ ((⟨(closure (V : Set ℂ))ᶜ, isClosed_closure.isOpen_compl⟩ : Window) : Set ℂ) :=
      hφ.subset_compl_right
    let φ' : Test ⟨(closure (V : Set ℂ))ᶜ, isClosed_closure.isOpen_compl⟩ :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, h1⟩
    have h2 := congrArg (fun T => T φ') (hvan ω)
    have h3 : LQGMetric.GM.testIncl _ ⊤ φ' = φ :=
      DFunLike.ext _ _ fun x => congrFun (LQGMetric.GM.coe_testIncl le_top φ') x
    change Y ω (LQGMetric.GM.testIncl _ ⊤ φ') = 0 at h2
    rwa [h3] at h2

section
variable {G Y : Ω → PlaneField}

omit [IsProbabilityMeasure P] in
theorem Part.lap (h : Part P G V Y) (f : zsSub (V : Set ℂ)) :
    ∀ᵐ ω ∂P, Y ω (lp f) = G ω (lp f) := by
  filter_upwards [h.harm] with ω ⟨g, hg, hgφ⟩
  have h1 := hgφ (cmTestOn f)
  have h2 : ∫ x, g x * cmTestOn f x = 0 :=
    HarmLoc.integral_mul_cmTest_of_harmonic V.isOpen hg (zsTest f.2) f.2.2.2
  have h3 : LQGMetric.GM.testIncl V ⊤ (cmTestOn f) = lp f :=
    DFunLike.ext _ _ fun x => congrFun (LQGMetric.GM.coe_testIncl le_top (cmTestOn f)) x
  change G ω (LQGMetric.GM.testIncl V ⊤ (cmTestOn f)) -
    Y ω (LQGMetric.GM.testIncl V ⊤ (cmTestOn f)) = _ at h1
  rw [h2, h3] at h1
  linarith

omit [IsProbabilityMeasure P] in
theorem Part.memLp (h : Part P G V Y) (φ : PlaneTest) : MemLp (fun ω => Y ω φ) 2 P :=
  (h.ext.gaussian.hasGaussianLaw_eval φ).memLp_two

theorem Part.sq (h : Part P G V Y) (φ : PlaneTest) : ∫ ω, Y ω φ ^ 2 ∂P = gq V φ φ := by
  have h1 := h.ext.covariance_eq φ φ
  rw [covariance_eq_sub (h.memLp φ) (h.memLp φ), h.ext.centered φ, mul_zero, sub_zero] at h1
  rw [gq, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply]; ring

/-- `Y φ` is the `L²` limit of `G (-Δ f_n/2π)`, `f_n ∈ C_c^∞(V)`, `∇f_n → rz V φ`. -/
theorem Part.approx (hV : Bornology.IsBounded (V : Set ℂ)) (h : Part P G V Y)
    (hm : ∀ φ, MemLp (fun ω => G ω φ) 2 P) (φ : PlaneTest) :
    ∃ f : ℕ → zsSub (V : Set ℂ), Tendsto (fun n => gradFeat V (f n).1) atTop (𝓝 (rz V φ)) ∧
      Tendsto (fun n => (hm (lp (f n))).toLp) atTop (𝓝 (h.memLp φ).toLp) := by
  choose f h1 h2 using fun n : ℕ => exists_approx hV φ (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨f, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact (h1 n).le) hl
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
    have e : (hm (lp (f n))).toLp - (h.memLp φ).toLp = -(h.memLp (φ - lp (f n))).toLp := by
      rw [← MemLp.toLp_sub, ← MemLp.toLp_neg]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [h.lap (f n)] with ω hω
      simp only [Pi.sub_apply, Pi.neg_apply, map_sub, hω]; ring
    have h3 : ‖(h.memLp (φ - lp (f n))).toLp‖ ^ 2 = gq V (φ - lp (f n)) (φ - lp (f n)) := by
      rw [← h.sq, ← real_inner_self_eq_norm_sq, inner_toLp_eq_cov _ _ (h.ext.centered _),
        covariance_eq_sub (h.memLp _) (h.memLp _), h.ext.centered, mul_zero, sub_zero]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]; ring
    rw [e, norm_neg]
    refine (abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => (le_abs_self _).trans h)
    rw [h3]; exact (h2 n).le

end

end MoT.S03F2
