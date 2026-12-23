import IGBlueprint.Lib.N25_7FinInv
import IGBlueprint.Lib.N25_7FinTwo
import IGBlueprint.Lib.N21_3VarFix
import IGBlueprint.Lib.N21_2FinGreen
import IGBlueprint.Lib.N26_1FinField

/-!
# Node 25.7: the exterior of the stopped ray in the inverted coordinate

`flat e s R = {y | y / R ∈ W}`, where `W` is the reciprocal exterior (`0` is the point at infinity).
It is conformal to the unit disk, it contains `B(0, ρ R)` when `closedBall 0 ρ ⊆ W`, and the regular
mean becomes a harmonic function `flatMean`, bounded on `B(0, ρ R)` uniformly in `R`. Green
covariances agree (`green_side`), so the conditional field outside `B(0, R)` is the proper field on
`flat e s R` seen in the unit disk (`proper_side`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_7Fin

open N21_2Fin N21_3 SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  LQGMetric QuantumZipper

variable {e : PlaneRay} {s R : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))

/-- The reciprocal exterior, scaled by `R`. -/
def flat (hf : reciprocalDisk (e.trace s) s (e.inv s)) (R : ℝ) : Window :=
  ⟨(fun y : ℂ => (R : ℂ)⁻¹ * y) ⁻¹' (recipChart (e.inv s) '' ball 0 1),
    (isOpen_recipImage hf).preimage (continuous_const.mul continuous_id)⟩

/-- The regular mean in the inverted coordinate. -/
def flatMean (e : PlaneRay) (p : Seed) (s c R : ℝ) (y : ℂ) : ℝ :=
  (meanDisc e p s ∘ cInv e s) ((R : ℂ)⁻¹ * y) + c

theorem mem_flat {y : ℂ} : y ∈ points (flat hf R) ↔
    (R : ℂ)⁻¹ * y ∈ recipChart (e.inv s) '' ball 0 1 := Iff.rfl

theorem flat_conf (hR : 0 < R) :
    IsConformalBijection (fun y => cInv e s ((R : ℂ)⁻¹ * y)) (points (flat hf R)) (ball 0 1) := by
  have h := isConformalBijection_cInv hf
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨h.1.comp ((differentiable_id.const_mul _).differentiableOn) fun y hy => hy,
    fun y hy => h.2.mapsTo hy, fun x hx y hy hxy => ?_, fun w hw => ?_⟩
  · exact mul_left_cancel₀ (inv_ne_zero hR') (h.2.injOn hx hy hxy)
  · obtain ⟨z, hz, rfl⟩ := h.2.surjOn hw
    have e1 : (R : ℂ)⁻¹ * ((R : ℂ) * z) = z := by
      rw [← mul_assoc, inv_mul_cancel₀ hR', one_mul]
    exact ⟨(R : ℂ) * z, by rw [mem_flat, e1]; exact hz, by simp only [e1]⟩

theorem zero_mem_flat : (0 : ℂ) ∈ points (flat hf R) := by
  rw [mem_flat, mul_zero]
  exact ⟨0, mem_ball_self one_pos, recipChart_zero hf⟩

theorem flat_greenian (hR : 0 < R) : Greenian (flat hf R) := by
  refine ⟨⟨0, zero_mem_flat hf⟩, ?_⟩
  exact zbAdmissible_of_conf (U := flat hf R) (V := ⟨ball 0 1, isOpen_ball⟩) (flat_conf hf hR)
    (zbAdmissible_of_isBounded isBounded_ball)

theorem flatMean_harmonic (p : Seed) (c R : ℝ) : Harmonic (points (flat hf R)) (flatMean e p s c R) := by
  intro y hy
  have h := harmonicAt_comp (isOpen_recipImage hf) (harmonicOnNhd_meanRecip hf p)
    (g := fun y : ℂ => (R : ℂ)⁻¹ * y) (z := y) (analyticAt_const.mul analyticAt_id) hy
  exact h.add (InnerProductSpace.harmonicAt_const c)

include hf in
theorem exists_radius : ∃ ρ : ℝ, 0 < ρ ∧ closedBall (0 : ℂ) ρ ⊆ recipChart (e.inv s) '' ball 0 1 := by
  have h : (0 : ℂ) ∈ recipChart (e.inv s) '' ball 0 1 :=
    ⟨0, mem_ball_self one_pos, recipChart_zero hf⟩
  exact nhds_basis_closedBall.mem_iff.1 ((isOpen_recipImage hf).mem_nhds h)

theorem scale_mem {ρ : ℝ} (hR : 0 < R) {y : ℂ} (hy : y ∈ ball (0 : ℂ) (ρ * R)) :
    (R : ℂ)⁻¹ * y ∈ closedBall (0 : ℂ) ρ := by
  rw [mem_ball_zero_iff] at hy
  rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
    inv_mul_le_iff₀ hR, mul_comm]
  exact hy.le

theorem ball_subset_flat {ρ : ℝ} (hρ : closedBall (0 : ℂ) ρ ⊆ recipChart (e.inv s) '' ball 0 1)
    (hR : 0 < R) : ball (0 : ℂ) (ρ * R) ⊆ points (flat hf R) := fun _ hy => hρ (scale_mem hR hy)

include hf in
theorem flatMean_bound (p : Seed) (c : ℝ) {ρ : ℝ}
    (hρ : closedBall (0 : ℂ) ρ ⊆ recipChart (e.inv s) '' ball 0 1) :
    ∃ C, ∀ R, 0 < R → ∀ y ∈ ball (0 : ℂ) (ρ * R), |flatMean e p s c R y| ≤ C := by
  have hc : ContinuousOn (meanDisc e p s ∘ cInv e s) (closedBall (0 : ℂ) ρ) := fun z hz =>
    (harmonicOnNhd_meanRecip hf p z (hρ hz)).1.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hc
  refine ⟨C + |c|, fun R hR y hy => (abs_add_le _ _).trans (add_le_add ?_ le_rfl)⟩
  exact hC _ (scale_mem hR hy)

theorem flatMean_loc (p : Seed) (c R : ℝ) :
    LocallyIntegrableOn (flatMean e p s c R) (points (flat hf R)) := by
  have hc : ContinuousOn (flatMean e p s c R) (points (flat hf R)) := fun z hz =>
    (flatMean_harmonic hf p c R z hz).1.continuousAt.continuousWithinAt
  exact hc.locallyIntegrableOn (flat hf R).isOpen.measurableSet

include hf in
/-- The mean in the inverted coordinate is the exterior mean. -/
theorem flatMean_flip (p : Seed) (c : ℝ) (hR : 0 < R) {z : ℂ} (hz : z ∈ e.exterior s) :
    flatMean e p s c R (flip R z) = e.extMean p s z + c := by
  have h0 : z ≠ 0 := fun h => exterior_subset_outside hf hz (h ▸ zero_mem_trace e s)
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e1 : (R : ℂ)⁻¹ * flip R z = z⁻¹ := by
    unfold flip; rw [← mul_assoc, inv_mul_cancel₀ hR', one_mul]
  have hm : z ∈ (fun z : ℂ => z⁻¹) '' (recipChart (e.inv s) '' ball 0 1 \ {0}) := by
    rw [image_inv_recip hf]; exact hz
  obtain ⟨w, ⟨hw, hw0⟩, rfl⟩ := hm
  unfold flatMean
  rw [e1, inv_inv, extMean_inv_eq hf p hw hw0]
  rfl

/-- The inversion between the exterior and the punctured flat window. -/
theorem flip_conf (hR : 0 < R) :
    IsConformalBijection (flip R) (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1)
      (points (flat hf R) \ {0}) := by
  have h0 : (0 : ℂ) ∉ (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1 : Set ℂ) := fun h =>
    exterior_subset_outside hf (show (0 : ℂ) ∈ e.exterior s from h) (zero_mem_trace e s)
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hmem : ∀ z, z ≠ 0 → (z ∈ (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1 : Set ℂ) ↔
      z⁻¹ ∈ recipChart (e.inv s) '' ball 0 1) := fun z hz => by
    rw [← image_inv_recip hf]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [inv_inv]; exact hw.1
    · exact fun h => ⟨z⁻¹, ⟨h, inv_ne_zero hz⟩, inv_inv z⟩
  have e1 : ∀ z, (R : ℂ)⁻¹ * flip R z = z⁻¹ := fun z => by
    unfold flip; rw [← mul_assoc, inv_mul_cancel₀ hR', one_mul]
  refine ⟨flip_diff h0, fun z hz => ?_, flip_inj hR _, fun y hy => ?_⟩
  · have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
    exact ⟨by rw [mem_flat, e1]; exact (hmem z hz0).1 hz, flip_ne hR hz0⟩
  · refine ⟨flip R y, (hmem _ (flip_ne hR hy.2)).2 ?_, flip_flip hR y⟩
    rw [← e1, flip_flip hR]
    exact hy.1

/-- **Green covariances agree.** -/
theorem green_side (hK : IsClosed (e.trace s)) (hR : 0 < R) (hsub : points (remote R) ⊆ e.exterior s)
    {φ : Test (remote R)} {ψ : ℂ → ℝ} (h : IsPush (flip R) (remote R) φ ψ) :
    greenCov (points (flat hf R)) ψ ψ = greenCov (e.outside s) φ φ := by
  let P : Window := planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1
  let D : Window := ⟨points (flat hf R) \ {0}, (flat hf R).isOpen.sdiff isClosed_singleton⟩
  have hc : IsConformalBijection (flip R) P D := flip_conf hf hR
  let φ' : Test P := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
  have hd := flip_diff (R := R) (zero_notMem_remote hR)
  have hi := flip_inj hR (points (remote R))
  have h1 : IsPush (flip R) P φ (confPushTest hc φ') := isPush_confPushTest hc φ'
  have h2 := h1.shrink hc.1 hc.2.injOn (V' := remote R) hsub fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h')
  have hψ : ψ = confPushTest hc φ' := h.unique hd hi h2
  have g1 : greenCov (e.outside s) φ φ = zeroGFFTestCov P φ φ :=
    greenCov_outside_eq e s hK hf.1.1.2.1.1 (fun z hz => φ'.zero_on_compl hz)
  have g2 : zeroGFFTestCov D (confPushTest hc φ') (confPushTest hc φ') = zeroGFFTestCov P φ φ :=
    zeroGFFTestCov_conformal hc φ' φ'
  rw [g1, ← g2, ← hψ]
  -- remove the point at infinity
  have hz : ∀ᶠ y in 𝓝 (0 : ℂ), ψ y = 0 := by
    rw [hψ]
    have : (0 : ℂ) ∉ tsupport (confPushTest hc φ' : ℂ → ℝ) := fun h' =>
      ((confPushTest hc φ').tsupport_subset h').2 rfl
    exact (notMem_tsupport_iff_eventuallyEq.1 this)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hz
  exact (greenCov_congr_of (V := points (flat hf R) \ {0}) (V' := points (flat hf R))
    measurableSet_ball hb hb fun μ hμ => dualNormSq_puncture (flat hf R).isOpen 0 hε hμ).symm

/-- **The conditional field outside `B(0, R)` is a proper field in the unit disk, read back.** -/
theorem proper_side (hK : IsClosed (e.trace s)) (hR : 0 < R)
    (hsub : points (remote R) ⊆ e.exterior s) (hball : points (ballWin 0 1) ⊆ points (flat hf R))
    {p : Seed} (hr : 0 < p.r) {κ : Measure PlaneField} [IsProbabilityMeasure κ]
    (hκ : ∀ φ : TestC, ∫ g, cis (g φ) ∂κ = charGaussian 0 (greenCov (e.outside s) φ φ))
    {m : PlaneField} {c : ℝ} (hm : Represents m (e.outside s) fun z => e.mean p s z + c) :
    (κ.map fun g => reduceField p.r (g + m)).map (fun x => x.part (remote R)) =
      ((Gauge.turns p.r).properLaw (flat hf R) (flatMean e p s c R) (ballWin 0 1)).map
        (back p.r R) := by
  have hne : (points (ballWin 0 1)).Nonempty :=
    ⟨0, by rw [points_unit]; exact mem_ball_self one_pos⟩
  have : Fact (points (remote R)).Nonempty := ⟨remote_ne R⟩
  have hG := flat_greenian hf (R := R) hR
  have hP := N25_2.isProbabilityMeasure_gffLaw hG.2 (flatMean_loc hf p c R)
  have hgff := N25_2.gff_gffLaw hG.2 (flatMean_loc hf p c R)
  have hloc : Measurable ((Gauge.turns p.r).localize (U := flat hf R) (ballWin 0 1)) :=
    (N25_2Pin.measurable_pin hne (show (Gauge.turns p.r).plane from hr)).comp
      (N25_2.measurable_restrictField hball)
  have hb := measurable_back p.r hR
  have hp := measurable_part hr (remote R)
  have ha : Measurable fun g : PlaneField => reduceField p.r (g + m) :=
    (N21_2.measurable_reduce p.r).comp (LQGMetric.measurable_distOn_iff.2 fun φ => by
      show Measurable fun g : PlaneField => g φ + m φ
      exact (LQGMetric.measurable_distOn_apply φ).add_const _)
  unfold Gauge.properLaw
  rw [Measure.map_map hp ha, Measure.map_map hb hloc]
  have hpa := hp.comp ha
  have hbl := hb.comp hloc
  have i1 := (Measure.isProbabilityMeasure_map_iff (μ := κ) hpa.aemeasurable).2 inferInstance
  have i2 := (Measure.isProbabilityMeasure_map_iff
    (μ := gffLaw (flat hf R) (flatMean e p s c R)) hbl.aemeasurable).2 hP
  refine finite_law hr fun φ hφ => ?_
  obtain ⟨ψ, hψ, -, hmass, hψr, hch⟩ := back_char hr hR hφ
  have hcm := (measurable_character hr hφ).stronglyMeasurable
  rw [integral_map hpa.aemeasurable hcm.aestronglyMeasurable,
    integral_map hbl.aemeasurable hcm.aestronglyMeasurable]
  obtain ⟨ψ', hψ'⟩ := exists_test_window (W := flat hf R) ψ (ψ.tsupport_subset.trans hball)
  have eL : ∀ g : PlaneField, (((fun x : WPField p.r => x.part (remote R)) ∘ fun g : PlaneField =>
      reduceField p.r (g + m)) g).character φ = cis (m (liftTest φ)) * cis (g (liftTest φ)) :=
    fun g => by
    show ((reduceField p.r (g + m)).part (remote R)).character φ = _
    rw [part_char hr (remote_ne R) hφ, N21_2.character_reduce hr (φ := liftTest φ) hφ]
    show cis (g (liftTest φ) + m (liftTest φ)) = _
    unfold cis
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have eR : ∀ h : Fld (flat hf R), ((back p.r R ∘ (Gauge.turns p.r).localize (ballWin 0 1)) h).character
      φ = cis (h ψ') := fun h => by
    show (back p.r R _).character φ = _
    rw [hch, localize_char hr hne hball hψr h hψ']
  simp only [eL, eR]
  have hgc : ∫ h : Fld (flat hf R), cis (h ψ') ∂gffLaw (flat hf R) (flatMean e p s c R) =
      charGaussian (∫ z, flatMean e p s c R z * ψ' z) (greenCov (points (flat hf R)) ψ' ψ') :=
    N26_1Fin.gff_char hG.2 hgff ψ'
  rw [integral_const_mul, hκ, hgc]
  have e1 : ∫ z, flatMean e p s c R z * ψ' z = m (liftTest φ) := by
    rw [hψ', hψ.integral (flip_diff (zero_notMem_remote hR)) (flip_inj hR _) (flip_maps hR),
      hm (liftTest φ) (φ.tsupport_subset.trans (hsub.trans (exterior_subset_outside hf)))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * φ z = (e.mean p s z + c) * φ z
    by_cases hz : z ∈ points (remote R)
    · have hz' := hsub hz
      rw [flatMean_flip hf p c hR hz', show e.mean p s z = e.extMean p s z from ite_eq_left hz']
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h'), mul_zero, mul_zero]
  have e2 : greenCov (points (flat hf R)) ψ' ψ' = greenCov (e.outside s) (liftTest φ) (liftTest φ) := by
    rw [hψ']
    exact green_side hf hK hR hsub hψ
  rw [e1, e2]
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The field at infinity.** A field with the conditional characters of a stopped ray becomes the
plane field modulo `r` at infinity, in total variation. -/
theorem tail_tendsto (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hK : IsClosed (e.trace s))
    {p : Seed} (hr : 0 < p.r) {κ : Measure PlaneField} [IsProbabilityMeasure κ]
    (hκ : ∀ φ : TestC, ∫ g, cis (g φ) ∂κ = charGaussian 0 (greenCov (e.outside s) φ φ))
    {m : PlaneField} {c : ℝ} (hm : Represents m (e.outside s) fun z => e.mean p s z + c) :
    Tendsto (fun R : ℝ => tv ((κ.map fun g => reduceField p.r (g + m)).map
        (fun x => x.part (remote R))) ((wpField p.r).map (fun x => x.part (remote R))))
      atTop (𝓝 0) := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_radius hf
  have hg : (Gauge.turns p.r).plane := hr
  refine tendsto_of_seq_tendsto fun u hu => ?_
  let v : ℕ → ℝ := fun n => max (u n) ρ⁻¹
  have hv0 : ∀ n, 0 < v n := fun n => (inv_pos.2 hρ0).trans_le (le_max_right _ _)
  have hv1 : ∀ n, 1 ≤ ρ * v n := fun n => by
    have : ρ * ρ⁻¹ ≤ ρ * v n := mul_le_mul_of_nonneg_left (le_max_right _ _) hρ0.le
    rwa [mul_inv_cancel₀ hρ0.ne'] at this
  have hv : Tendsto v atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hu
  have hball : ∀ n, points (ballWin 0 1) ⊆ points (flat hf (v n)) := fun n => by
    rw [points_unit]
    exact (ball_subset_ball (hv1 n)).trans (ball_subset_flat hf hρ (hv0 n))
  have hsub : ∀ n, points (remote (v n)) ⊆ e.exterior s := fun n z hz => by
    rw [points_remote] at hz
    have hz' : v n < ‖z‖ := hz
    have hzp : 0 < ‖z‖ := (hv0 n).trans hz'
    have hz0 : z ≠ 0 := norm_pos_iff.1 hzp
    have h1 : z⁻¹ ∈ closedBall (0 : ℂ) ρ := by
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_le_of_inv_le₀ hρ0 ((le_max_right _ _).trans hz'.le)
    have := inv_mem_exterior hf (hρ h1) (inv_ne_zero hz0)
    rwa [inv_inv] at this
  obtain ⟨C, hC⟩ := flatMean_bound hf p c hρ
  have hcl := clause_two_local hg 0 1 one_pos (fun n => flat hf (v n))
    (fun n => flatMean e p s c (v n)) (fun n => ρ * v n)
    (fun n => ⟨flat_greenian hf (hv0 n), flatMean_harmonic hf p c (v n),
      ball_subset_flat hf hρ (hv0 n)⟩) (hv.const_mul_atTop hρ0)
    ⟨C, fun n => hC (v n) (hv0 n)⟩
  have hne : (points (ballWin 0 1)).Nonempty :=
    ⟨0, by rw [points_unit]; exact mem_ball_self one_pos⟩
  have hP := (N22_1Fin.isWPField_wpField hr).1
  have key : ∀ n, tv ((κ.map fun g => reduceField p.r (g + m)).map
      (fun x => x.part (remote (v n)))) ((wpField p.r).map (fun x => x.part (remote (v n)))) ≤
      tv ((Gauge.turns p.r).properLaw (flat hf (v n)) (flatMean e p s c (v n)) (win (ball 0 1)))
        ((Gauge.turns p.r).planeLaw (win (ball 0 1))) := fun n => by
    rw [proper_side hf hK (hv0 n) (hsub n) (hball n) hr hκ hm, plane_side hr (hv0 n)]
    have hG := N25_2.isProbabilityMeasure_gffLaw (flat_greenian hf (hv0 n)).2
      (flatMean_loc hf p c (v n))
    have i1 : IsFiniteMeasure ((Gauge.turns p.r).properLaw (flat hf (v n)) (flatMean e p s c (v n))
        (ballWin 0 1)) := by
      unfold Gauge.properLaw; infer_instance
    have i2 : IsFiniteMeasure ((Gauge.turns p.r).planeLaw (ballWin 0 1)) := by
      show IsFiniteMeasure ((wpField p.r).map _); infer_instance
    exact N25_2.tv_map_le (measurable_back p.r (hv0 n))
  have h0 := squeeze_zero (fun n => N25_2.tv_nonneg) key hcl
  refine h0.congr' ?_
  filter_upwards [hu.eventually_ge_atTop ρ⁻¹] with n hn
  show _ = tv _ _
  rw [show v n = u n from max_eq_left hn]

end IGBlueprint.Lib.N25_7Fin
