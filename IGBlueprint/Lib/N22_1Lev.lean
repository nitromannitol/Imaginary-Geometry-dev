import IGBlueprint.Lib.N22_1LevRec
import IGBlueprint.Lib.N22_1LevGauss
import IGBlueprint.Lib.N22_1FinLims

/-!
# Node 22.1, uniqueness: the noise of a stopped ray coupled with the flat field

`noise_of_char`: under a coupling `PlaneChar` of a stopped ray with the flat field, the exit time is
bounded, the centre value at every early time is distributed as Lebesgue measure, and its stopped
increments have Brownian exponentials.

For the Lebesgue law, the pairing of the flat field with a test of mass one has Lebesgue law. On
every set of records of finite mass this pairing is the centre value plus an independent centred
Gaussian variable of deterministic variance. So the Gaussian smoothing of the law of the centre
value is Lebesgue measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

namespace IGBlueprint.Lib.N22_1Lev

variable {V : Window} {p : Seed}

/-- The pairing of the flat field with a test of mass one has Lebesgue law. -/
theorem lintegral_flat_eval {ψ : TestC} (hψ : mass ψ = 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (x ψ) ∂flat = ∫⁻ x, g x := by
  rw [lintegral_flat (F := fun x : Fld ⊤ => g (x ψ)) (hg.comp (measurable_distOn_apply ψ))]
  simp only [N21_2.shift_apply, hψ, mul_one]
  simp only [lintegral_add_left_eq_self, lintegral_const, measure_univ, mul_one]

variable {Q : Measure (RayPath × Fld ⊤)} {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ} {ψ : TestC} {κ : ℝ}

/-- On a set of records of finite mass, the pairing is the centre value plus a Gaussian variable. -/
theorem lintegral_piece (hQ : PlaneChar p V Q Mh) (hψ : ReadsAll p V ψ κ) {S : ℝ} (hv : 0 ≤ κ - S)
    (hS : ∀ᵐ y ∂Q, S ≤ (rayDecode y.1).exitTime V) {B : Set (ℝ × PlaneRay)} (hB : MeasurableSet B)
    (hBf : Q {y | recP V S y.1 ∈ B} < ⊤) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in {y | recP V S y.1 ∈ B}, g (y.2 ψ) ∂Q =
      ∫⁻ y in {y | recP V S y.1 ∈ B},
        ∫⁻ z, g (centerValue (rayDecode y.1) p S + z) ∂gaussianReal 0 (κ - S).toNNReal ∂Q := by
  have hrec : Measurable fun y : RayPath × Fld ⊤ => recP V S y.1 :=
    (measurable_recP V S).comp measurable_fst
  set A : Set (RayPath × Fld ⊤) := {y | recP V S y.1 ∈ B} with hA
  have hAm : MeasurableSet A := hrec hB
  set μ := Q.restrict A with hμ
  have hfin : IsFiniteMeasure μ := ⟨by rwa [hμ, Measure.restrict_apply_univ]⟩
  have hX : Measurable fun y : RayPath × Fld ⊤ => y.2 ψ :=
    (measurable_distOn_apply ψ).comp measurable_snd
  have hN : Measurable fun y : RayPath × Fld ⊤ => centerValue (rayDecode y.1) p S :=
    (measurable_centerAt p S).comp measurable_fst
  set v := (κ - S).toNNReal with hvd
  have hvc : (v : ℝ) = κ - S := Real.coe_toNNReal _ hv
  have key : μ.map (fun y => y.2 ψ) =
      μ.map (fun y => centerValue (rayDecode y.1) p S) ∗ gaussianReal 0 v := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_conv, charFun_gaussianReal, charFun_apply_real, charFun_apply_real,
      integral_map hX.aemeasurable (by fun_prop), integral_map hN.aemeasurable (by fun_prop)]
    have hw : Measurable (B.indicator fun _ => (1 : ℂ)) := measurable_const.indicator hB
    have hwi : ∀ (y : RayPath × Fld ⊤) (c : ℂ), B.indicator (fun _ => (1 : ℂ)) (recP V S y.1) * c =
        A.indicator (fun _ => c) y := fun y c => by
      by_cases h : recP V S y.1 ∈ B
      · rw [indicator_of_mem h, indicator_of_mem (show y ∈ A from h), one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem (show y ∉ A from h), zero_mul]
    have hi : Integrable (fun y : RayPath × Fld ⊤ =>
        B.indicator (fun _ => (1 : ℂ)) (recP V S y.1)) Q := by
      have h1 : Integrable (A.indicator fun _ : RayPath × Fld ⊤ => (1 : ℂ)) Q :=
        (integrable_indicator_iff hAm).2 (integrableOn_const hBf.ne)
      refine h1.congr (Eventually.of_forall fun y => ?_)
      have := hwi y 1
      rw [mul_one] at this
      exact this.symm
    have h1 := char_center hQ hψ S t hw ⟨1, fun y => by
      by_cases h : y ∈ B
      · rw [indicator_of_mem h, norm_one]
      · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one⟩ hi
    have e : ∀ F : RayPath × Fld ⊤ → ℂ,
        ∫ y, B.indicator (fun _ => (1 : ℂ)) (recP V S y.1) * F y ∂Q = ∫ y, F y ∂μ := fun F => by
      rw [hμ, ← integral_indicator hAm]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact hwi y (F y)
    rw [e fun y => cis (t * y.2 ψ), e fun y => cg p κ t (recP V S y.1)] at h1
    have e1 : ∫ y, Complex.exp (t * (y.2 ψ : ℝ) * Complex.I) ∂μ = ∫ y, cis (t * y.2 ψ) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun y => by
        show _ = Complex.exp _
        push_cast
        rfl)
    rw [e1, h1, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hS] with y hy
    have hc : cap V S (rayDecode y.1) = S := min_eq_left hy
    unfold cg charGaussian
    rw [centerRead_recP]
    unfold capN
    rw [show (recP V S y.1).1 = S from hc, hc, ← Complex.exp_add, ← hvc]
    congr 1
    push_cast
    ring
  have h1 := lintegral_map (μ := μ) hg hX
  rw [key, Measure.lintegral_conv hg, lintegral_map _ hN] at h1
  · exact h1.symm
  · exact (hg.comp measurable_add).lintegral_prod_right'

/-- **The centre value at an early time is distributed as Lebesgue measure.** -/
theorem level_center (hQ : PlaneChar p V Q Mh) (hψ : ReadsAll p V ψ κ) (hψ1 : mass ψ = 1) {S : ℝ}
    (hS : ∀ᵐ y ∂Q, S ≤ (rayDecode y.1).exitTime V) :
    (Q.map Prod.fst).map (fun s => centerValue (rayDecode s) p S) = volume := by
  have hX : Measurable fun x : Fld ⊤ => x ψ := measurable_distOn_apply ψ
  have hrec : Measurable fun y : RayPath × Fld ⊤ => recP V S y.1 :=
    (measurable_recP V S).comp measurable_fst
  have hflat : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ y, g (y.2 ψ) ∂Q = ∫⁻ x, g x := fun g hg => by
    rw [← lintegral_flat_eval hψ1 hg, ← hQ.snd]
    exact (lintegral_map (hg.comp hX) measurable_snd).symm
  -- the variance is nonnegative, since there are rays
  have hv : 0 ≤ κ - S := by
    have hne : Q ≠ 0 := fun h => by
      have h1 := hflat (fun _ => 1) measurable_const
      rw [h, lintegral_zero_measure, lintegral_const, one_mul, Real.volume_univ] at h1
      exact ENNReal.zero_ne_top h1
    have : (ae Q).NeBot := ae_neBot.2 hne
    obtain ⟨y, h1, h2⟩ := (hQ.adm.and hS).exists
    have h3 := hψ _ h1 S h2
    exact h3.nonneg.trans h3.var.le
  refine eq_volume_of_smooth (κ - S).toNNReal fun g hg => ?_
  have hgm : Measurable fun x : ℝ =>
      ∫⁻ z, g (x + z) ∂gaussianReal 0 (κ - S).toNNReal :=
    (hg.comp measurable_add).lintegral_prod_right'
  rw [lintegral_map hgm (measurable_centerAt p S), ← hflat g hg]
  refine (lintegral_map (hgm.comp (measurable_centerAt p S)) measurable_fst).trans ?_
  simp only [Function.comp_apply]
  -- exhaust by records of finite mass
  obtain ⟨w, hw, hw0, hwf⟩ := hQ.fin S
  let B : ℕ → Set (ℝ × PlaneRay) := fun n => {y | ((n : ℝ≥0∞) + 1)⁻¹ ≤ w y}
  have hB : ∀ n, MeasurableSet (B n) := fun n => measurableSet_le measurable_const hw
  have hBf : ∀ n, Q {y | recP V S y.1 ∈ B n} < ⊤ := fun n => by
    refine (meas_ge_le_lintegral_div (hw.comp hrec).aemeasurable
      (ENNReal.inv_ne_zero.2 (by finiteness)) (ENNReal.inv_ne_top.2 (by simp))).trans_lt ?_
    exact ENNReal.div_lt_top hwf.ne (ENNReal.inv_ne_zero.2 (by finiteness))
  have hmono : Monotone fun n => {y : RayPath × Fld ⊤ | recP V S y.1 ∈ B n} := fun n k hnk y hy => by
    refine le_trans (ENNReal.inv_le_inv.2 ?_) hy
    gcongr
  have hU : ⋃ n, {y : RayPath × Fld ⊤ | recP V S y.1 ∈ B n} = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hw0 (recP V S y.1)).1.ne'
    refine ⟨n, le_trans (ENNReal.inv_le_inv.2 ?_) hn.le⟩
    exact le_self_add
  have hlim : ∀ F : RayPath × Fld ⊤ → ℝ≥0∞, ∫⁻ y, F y ∂Q =
      ⨆ n, ∫⁻ y in {y | recP V S y.1 ∈ B n}, F y ∂Q := fun F => by
    rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le, hU, Measure.restrict_univ]
  rw [hlim, hlim]
  exact iSup_congr fun n => (lintegral_piece hQ hψ hv hS (hB n) (hBf n) hg).symm

/-- **The exit time, the level and the noise of a stopped ray coupled with the flat field.** -/
theorem noise_of_char (hp : p.good) (hV0 : (0 : ℂ) ∈ points V)
    (hVc : IsCompact (closure (points V))) : ∃ S₀ T₀ : ℝ,
    ∀ (Q : Measure (RayPath × Fld ⊤)) (Mh : ℝ → TestC → ℝ × PlaneRay → ℝ), PlaneChar p V Q Mh →
      (∀ᵐ s ∂Q.map Prod.fst, S₀ ≤ (rayDecode s).exitTime V ∧ (rayDecode s).exitTime V ≤ T₀) ∧
      (∀ S ≤ S₀, (Q.map Prod.fst).map (fun s => centerValue (rayDecode s) p S) = volume) ∧
      ∀ a b : ℝ, a ≤ b → ∀ (ξ : ℝ) (w : ℝ × PlaneRay → ℂ), Measurable w →
        (∃ C, ∀ y, ‖w y‖ ≤ C) →
        Integrable (fun s => w (capRec V a (rayDecode s))) (Q.map Prod.fst) →
        ∫ s, w (capRec V a (rayDecode s)) * capExp p V ξ a b (rayDecode s) ∂Q.map Prod.fst =
          ∫ s, w (capRec V a (rayDecode s)) ∂Q.map Prod.fst := by
  have _ := hp
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 V.isOpen 0 hV0
  obtain ⟨R, hR0, hR⟩ := hVc.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  have hRV : points V ⊆ Metric.closedBall 0 R := subset_closure.trans hR
  obtain ⟨ψ, κ, hψ1, hψ⟩ := exists_center_adm p (Real.log R)
  have hψ' : ReadsAll p V ψ κ := fun e he u hu =>
    hψ V e he u hu (hu.trans (exit_upper hR0 hV0 hRV he))
  refine ⟨Real.log (r / 4), Real.log R, fun Q Mh hQ => ?_⟩
  have hS : ∀ᵐ y ∂Q, Real.log (r / 4) ≤ (rayDecode y.1).exitTime V :=
    hQ.adm.mono fun y hy => exit_lower hr hrV hy
  refine ⟨?_, fun S hSS => level_center hQ hψ' hψ1 (hS.mono fun y hy => hSS.trans hy),
    fun a b hab ξ w hw hC hi => ?_⟩
  · have hm : Measurable fun s : RayPath => (rayDecode s).exitTime V :=
      (measurable_exitTime V).comp
        (Measurable.subtype_mk measurable_rayDecode (h := rayDecode_good))
    refine (ae_map_iff measurable_fst.aemeasurable
      ((measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const))).2 ?_
    filter_upwards [hS, hQ.adm] with y h1 h2
    exact ⟨h1, exit_upper hR0 hV0 hRV h2⟩
  · have hwm : Measurable fun s : RayPath => w (recP V a s) := hw.comp (measurable_recP V a)
    have hi' : Integrable (fun y : RayPath × Fld ⊤ => w (recP V a y.1)) Q :=
      (integrable_map_measure hwm.aestronglyMeasurable measurable_fst.aemeasurable).1 hi
    have h1 := noise_center hQ hψ' hS hab ξ hw hC hi'
    refine (integral_map measurable_fst.aemeasurable
      (hwm.mul (measurable_capExp p V ξ a b)).aestronglyMeasurable).trans (h1.trans ?_)
    exact (integral_map measurable_fst.aemeasurable hwm.aestronglyMeasurable).symm

end IGBlueprint.Lib.N22_1Lev
