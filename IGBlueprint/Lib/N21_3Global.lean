import IGBlueprint.Lib.N21_3CenterLift
import IGBlueprint.Lib.SemimartLevy

set_option autoImplicit false
noncomputable section

open Complex Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Real NNReal ENNReal

/-! # Node 21.3: the centre is a Brownian motion in the record filtration

IG.tex 9180-9187, for all times.

* `exists_annulus_test`: for every horizon `T` there is a radial test of unit mass supported in
  a small annulus `0 < |z| < δ < c₀ e^{−T}` (a bump in `|z|²`);
* hence the Kolmogorov bound, the a.e. adaptedness and the resonant characters of the centre hold
  at all times, and the continuous circle version and its real lift exist globally
  (`exists_lift_center_all`);
* `isFilteredBrownianReal_center`: `L_t − L_0` is a filtered Brownian motion in the record
  filtration (`IGBlueprint.Lib.Semimart.isFilteredBrownianReal_of_char`), and `L_u ≡ N_u` mod `r`
  a.s. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint QuantumZipper.CA.Koebe

/-- **A radial test of unit mass in a small annulus.** -/
theorem exists_annulus_test (T : ℝ) : ∃ (ψ : LQGMetric.TestOn puncPlane) (δ : ℝ), (∀ x, 0 ≤ ψ x) ∧
    ∫ z, ψ z = 1 ∧ 0 ≤ δ ∧ δ < koebeCovConst * Real.exp (-T) ∧ (∀ x, δ < ‖x‖ → ψ x = 0) ∧
    ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y := by
  set δ : ℝ := koebeCovConst * Real.exp (-T) / 2
  have hδ : 0 < δ := by have := koebeCovConst_pos; positivity
  let f : ContDiffBump (δ ^ 2 / 4 : ℝ) :=
    ⟨δ ^ 2 / 16, δ ^ 2 / 8, by positivity, by nlinarith [sq_pos_of_pos hδ]⟩
  set g : ℂ → ℝ := fun z => f (‖z‖ ^ 2)
  have hgc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := f.contDiff.comp (contDiff_norm_sq ℝ)
  have hsg : ∀ z, g z ≠ 0 → δ ^ 2 / 8 < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 3 * δ ^ 2 / 8 := by
    intro z hz
    have h : ‖z‖ ^ 2 ∈ Metric.ball (δ ^ 2 / 4 : ℝ) f.rOut := by rw [← f.support_eq]; exact hz
    have hr : f.rOut = δ ^ 2 / 8 := rfl
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, hr] at h
    constructor <;> linarith [h.1, h.2]
  have hzero : ∀ z, δ < ‖z‖ → g z = 0 := by
    intro z hz
    by_contra h
    have := (hsg z h).2
    nlinarith [norm_nonneg z]
  have hcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ)
    fun z hz => hzero z (by simpa using hz)
  have hts : tsupport g ⊆ (puncPlane : Set ℂ) := by
    refine (closure_minimal (fun z hz => (hsg z hz).1.le) (isClosed_le continuous_const
      (continuous_norm.pow 2))).trans fun z hz => ?_
    show z ∈ ({0}ᶜ : Set ℂ)
    rintro rfl
    have h0 : δ ^ 2 / 8 ≤ ‖(0 : ℂ)‖ ^ 2 := hz
    rw [norm_zero] at h0
    nlinarith [sq_pos_of_pos hδ]
  have hg1 : g (δ / 2 : ℝ) = 1 := by
    refine f.one_of_mem_closedBall ?_
    have : ‖((δ / 2 : ℝ) : ℂ)‖ ^ 2 = δ ^ 2 / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    rw [this]; exact Metric.mem_closedBall_self f.rIn_pos.le
  have hgpos : 0 < ∫ z, g z :=
    hgc.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (fun z => f.nonneg)
      (x := ((δ / 2 : ℝ) : ℂ)) (by rw [hg1]; norm_num)
  let ψ : LQGMetric.TestOn puncPlane :=
    ⟨fun z => (∫ z, g z)⁻¹ * g z, contDiff_const.mul hgc,
      HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ)
        fun z hz => by simp [hzero z (by simpa using hz)],
      (tsupport_mul_subset_right).trans hts⟩
  have hψ : ∀ z, ψ z = (∫ z, g z)⁻¹ * g z := fun z => rfl
  refine ⟨ψ, δ, fun x => ?_, ?_, hδ.le, ?_, fun x hx => ?_, fun c y => ?_⟩
  · rw [hψ]; exact mul_nonneg (inv_nonneg.2 hgpos.le) f.nonneg
  · simp_rw [hψ]; rw [integral_const_mul, inv_mul_cancel₀ hgpos.ne']
  · have : 0 < koebeCovConst * Real.exp (-T) := by have := koebeCovConst_pos; positivity
    have hδd : δ = koebeCovConst * Real.exp (-T) / 2 := rfl
    linarith
  · rw [hψ, hzero x hx, mul_zero]
  · simp only [hψ, g, norm_mul, Circle.norm_coe, one_mul]

section All

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) (hr : 0 < p.r)

include hJ hr in
theorem lintegral_edist_center_le_all {u v : ℝ} (huv : u ≤ v) :
    ∫⁻ x, edist ((centerValue x.1 p u : ℝ) : AddCircle p.r)
        ((centerValue x.1 p v : ℝ) : AddCircle p.r) ^ (4 : ℝ) ∂J ≤
      ((50 : ℝ≥0) : ℝ≥0∞) * edist u v ^ (2 : ℝ) := by
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test v
  exact lintegral_edist_center_le hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hr huv le_rfl

include hJ hr in
theorem aestronglyMeasurable_coe_center_all (u : ℝ) :
    AEStronglyMeasurable[recFilt J p.ρ u]
      (fun x => ((centerValue x.1 p u : ℝ) : AddCircle p.r)) J := by
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test u
  exact aestronglyMeasurable_coe_center hJ ψ hψ1 hδ hsupp hrad hr le_rfl

include hJ hr in
theorem setIntegral_exp_center_all (n : ℤ) {s t : ℝ} (hst : s ≤ t) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) :
    ∫ x in A, cexp (I * ((2 * π * n / p.r * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ))
        ∂J = J.real A * ((Real.exp (-((2 * π * n / p.r) ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test t
  exact setIntegral_exp_center hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hr n hst le_rfl hA

include hJ hr in
theorem isAEKolmogorovProcess_center_all :
    IsAEKolmogorovProcess (fun (x : ℝ) (ω : PlanePair p) =>
      ((centerValue ω.1 p x : ℝ) : AddCircle p.r)) J 4 2 50 := by
  haveI : IsProbabilityMeasure J := hJ.1
  have : Fact (0 < p.r) := ⟨hr⟩
  set X : ℝ → PlanePair p → AddCircle p.r := fun x ω => (centerValue ω.1 p x : ℝ)
  have hae : ∀ x, AEMeasurable (X x) J := fun x =>
    ((aestronglyMeasurable_coe_center_all hJ hr x).mono ((recFilt J p.ρ).le x)).aemeasurable
  refine ⟨fun x => (hae x).mk, ⟨fun s t => ?_, fun s t => ?_, by norm_num, by norm_num⟩,
    fun x => (hae x).ae_eq_mk⟩
  · exact measurable_pair_of_measurable (fun x => (hae x).measurable_mk) s t
  · rw [lintegral_congr_ae (by
      filter_upwards [(hae s).ae_eq_mk, (hae t).ae_eq_mk] with ω h1 h2
      rw [← h1, ← h2])]
    rcases le_total s t with h | h
    · exact lintegral_edist_center_le_all hJ hr h
    · simp_rw [edist_comm (X s _)]
      rw [edist_comm s]
      exact lintegral_edist_center_le_all hJ hr h

include hJ hr in
/-- **A continuous circle version of the centre at all times.** -/
theorem exists_continuous_circle_center_all :
    ∃ Y : ℝ → PlanePair p → AddCircle p.r, (∀ x, Measurable (Y x)) ∧
      (∀ x, Y x =ᵐ[J] fun ω => ((centerValue ω.1 p x : ℝ) : AddCircle p.r)) ∧
      (∀ x, AEStronglyMeasurable[recFilt J p.ρ x] (Y x) J) ∧
      ∀ ω, Continuous fun x => Y x ω := by
  haveI : IsProbabilityMeasure J := hJ.1
  have : Fact (0 < p.r) := ⟨hr⟩
  obtain ⟨Y, hYm, hYeq, hYH⟩ := exists_modification_holder_iSup
    (C := fun n : ℕ ↦ Set.Ioo (-((n : ℝ) + 1)) (n + 1)) (p := fun _ => 4) (q := fun _ => 2)
    (M := fun _ => 50) (d := 1)
    InteractingSLE.Sec2.JacobiExists.isCoverWithBoundedCoveringNumber_Ioo_real
    (fun _ => isAEKolmogorovProcess_center_all hJ hr)
    (fun n => by finiteness) one_pos (fun _ => by norm_num)
  refine ⟨Y, hYm, hYeq, fun x => (aestronglyMeasurable_coe_center_all hJ hr x).congr
    (hYeq x).symm, fun ω => continuous_iff_continuousAt.2 fun t => ?_⟩
  have hβ : ((1 / 8 : ℝ≥0) : ℝ) < ⨆ _n : ℕ, ((2 : ℝ) - 1) / 4 := by
    rw [ciSup_const]; norm_num
  obtain ⟨U, hU, C, hC⟩ := hYH ω t (1 / 8) (by norm_num) hβ
  exact (hC.continuousOn (by norm_num)).continuousAt hU

include hJ hr in
/-- **The real lift of the centre has Brownian increments at all times.** -/
theorem exists_lift_center_all :
    ∃ L : ℝ → PlanePair p → ℝ, (∀ u, Measurable (L u)) ∧
      (∀ u, 0 ≤ u → Measurable[recFilt J p.ρ u] (L u)) ∧
      (∀ ω, Continuous fun u => L u ω) ∧
      (∀ u, 0 ≤ u → ∀ᵐ ω ∂J, (L u ω : AddCircle p.r) = centerValue ω.1 p u) ∧
      ∀ s t, 0 ≤ s → s ≤ t → ∀ (l : ℝ) (A : Set (PlanePair p)),
        MeasurableSet[recFilt J p.ρ s] A →
        ∫ ω in A, cexp (I * ((l * (L t ω - L s ω) : ℝ) : ℂ)) ∂J =
          J.real A * ((Real.exp (-(l ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  haveI : IsProbabilityMeasure J := hJ.1
  haveI : Fact (0 < p.r) := ⟨hr⟩
  obtain ⟨Y, hYm, hYeq, hYad, hYc⟩ := exists_continuous_circle_center_all hJ hr
  set Lp : PlanePair p → C(ℝ, ℝ) := fun ω => circleLift p.r ⟨fun x => Y x ω, hYc ω⟩
  set L : ℝ → PlanePair p → ℝ := fun u ω => Lp ω (max u 0)
  have hLY : ∀ u ω, (L u ω : AddCircle p.r) = Y (max u 0) ω := fun u ω =>
    (circleLift_spec p.r _).2 _
  have hS : ∀ u ω, Tendsto (fun m : ℕ => circRep p.r (Y 0 ω) + ∑ i ∈ Finset.range m,
      circRep p.r (Y (tgrid 0 (max u 0) m (i + 1)) ω - Y (tgrid 0 (max u 0) m i) ω)) atTop
      (𝓝 (L u ω)) := by
    intro u ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_sum_rep_eq (r := p.r) (le_max_right u 0)
      (Lp ω).continuous.continuousOn] with m hm
    have h0 : Lp ω 0 = circRep p.r (Y 0 ω) := (circleLift_spec p.r _).1
    have hcoe : ∀ x, ((Lp ω x : ℝ) : AddCircle p.r) = Y x ω := fun x =>
      (circleLift_spec p.r _).2 x
    simp only [AddCircle.coe_sub, hcoe] at hm
    simp only [L]
    rw [hm, h0]; ring
  have hSm : ∀ {m₀ : MeasurableSpace (PlanePair p)} (u : ℝ),
      (∀ x, 0 ≤ x → x ≤ max u 0 → Measurable[m₀] (Y x)) → Measurable[m₀] (L u) := by
    intro m₀ u hY
    refine measurable_of_tendsto_metrizable (fun m => ?_) (tendsto_pi_nhds.2 (hS u))
    refine ((measurable_circRep p.r).comp (hY 0 le_rfl (le_max_right u 0))).add
      (Finset.measurable_sum _ fun i hi => (measurable_circRep p.r).comp ?_)
    have hle : ∀ j ≤ m, 0 ≤ tgrid 0 (max u 0) m j ∧ tgrid 0 (max u 0) m j ≤ max u 0 :=
      fun j hj => ⟨tgrid_ge 0 _ (le_max_right u 0) m j, by
        rcases Nat.eq_zero_or_pos m with h | h
        · simp [tgrid, h]
        · exact tgrid_le 0 _ (le_max_right u 0) hj h⟩
    have hi' := Finset.mem_range.1 hi
    exact (hY _ (hle (i + 1) hi').1 (hle (i + 1) hi').2).sub
      (hY _ (hle i hi'.le).1 (hle i hi'.le).2)
  have hLm : ∀ u, Measurable (L u) := fun u => hSm u fun x _ _ => hYm x
  refine ⟨L, hLm, fun u hu => hSm u fun x hx hxu => ?_, fun ω => ?_, fun u hu => ?_,
    fun s t hs hst l A hA => ?_⟩
  · have hxu' : x ≤ u := hxu.trans_eq (max_eq_left hu)
    exact (measurable_readSigma_of_ae J _ (hYm x) (hYad x)).mono
      ((recFilt J p.ρ).mono hxu') le_rfl
  · exact (Lp ω).continuous.comp (continuous_id.max continuous_const)
  · filter_upwards [hYeq u] with ω h
    rw [hLY, max_eq_left hu, h]
  · refine setIntegral_exp_lift (𝓖 := fun u => recFilt J p.ρ u)
      (fun a b hab => (recFilt J p.ρ).mono hab)
      (recFilt J p.ρ).le (N := fun u x => centerValue x.1 p u) (T := t)
      (fun u _ => aestronglyMeasurable_coe_center_all hJ hr u)
      (fun n s t hst _ A hA => setIntegral_exp_center_all hJ hr n hst hA) hLm hst le_rfl
      (fun ω => ?_) (fun u hu => ?_) l hA
    · exact ((Lp ω).continuous.comp (continuous_id.max continuous_const)).continuousOn
    · filter_upwards [hYeq u] with ω h
      rw [hLY, max_eq_left (hs.trans hu.1), h]

/-- The record filtration indexed by `ℝ≥0`. -/
def recFiltNN (J : Measure (PlanePair p)) (ρ : ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlanePair p)) where
  seq t := recFilt J ρ t
  mono' _ _ h := (recFilt J ρ).mono (NNReal.coe_le_coe.2 h)
  le' t := (recFilt J ρ).le t

include hJ hr in
/-- **The centre is a filtered Brownian motion** (IG.tex 9180-9187): its continuous real lift
`L` satisfies `L_u ≡ N_u` mod `r` a.s., and `L_t − L_0` is a Brownian motion in the record
filtration. -/
theorem isFilteredBrownianReal_center :
    ∃ L : ℝ → PlanePair p → ℝ, (∀ u, Measurable (L u)) ∧ (∀ ω, Continuous fun u => L u ω) ∧
      (∀ u, 0 ≤ u → ∀ᵐ ω ∂J, (L u ω : AddCircle p.r) = centerValue ω.1 p u) ∧
      InteractingSLE.IsFilteredBrownianReal (recFiltNN J p.ρ)
        (fun t ω => L t ω - L 0 ω) J := by
  haveI : IsProbabilityMeasure J := hJ.1
  obtain ⟨L, hLm, hLad, hLc, hLN, hLchar⟩ := exists_lift_center_all hJ hr
  refine ⟨L, hLm, hLc, hLN, Semimart.isFilteredBrownianReal_of_char (fun t => ?_)
    (Eventually.of_forall fun ω => by simp) (Eventually.of_forall fun ω => ?_)
    fun ξ s t hst A hA => ?_⟩
  · exact (hLad t t.2).sub ((hLad 0 le_rfl).mono ((recFilt J p.ρ).mono t.2) le_rfl)
  · exact ((hLc ω).comp NNReal.continuous_coe).sub continuous_const
  · have h := hLchar s t s.2 (NNReal.coe_le_coe.2 hst) ξ A hA
    convert h using 2
    · ext ω; congr 1; push_cast; ring
    · congr 1; push_cast; ring

end All

end IGBlueprint.Lib.N21_3
