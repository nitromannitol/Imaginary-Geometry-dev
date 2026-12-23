import IGBlueprint.Lib.N79_1RulCryEng

/-!
# `CarryStep`: exponential moments of selected pairings, for fields on a window `U`

`one_side_of`: `N25_4Fin.one_side` for an arbitrary measurable selection and arbitrary pairings. `cg_on`: the residual of a mean on `U` is
conditionally Gaussian on every test of `U`. `tst U φ` is a test of the plane read as a test of `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Cry

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_4Fin
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N25_1Fin N25_3Fin N22_1Fin N2_3
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest tsupport_bumpFun_subset)

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}

/-- **The selected pairing has a bounded exponential moment.** -/
theorem one_side_of (hG : G ≤ mΩ) {A : Ω → Window} (hA : ∀ B, MeasurableSet B → Known P G (A ⁻¹' B)) {Z : ℕ → Ω → ℝ} {vr : ℕ → Window → ℝ}
    (hv : ∀ n, Measurable (vr n)) (hZ : ∀ n, CG P G (Z n) fun x => vr n (A x)) {R : ℕ → Set Window} (hR : ∀ n, MeasurableSet (R n)) (s c : ℝ) :
    ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧ ∫⁻ x, Y x ∂P ≤ 2 * ENNReal.ofReal (Real.exp (c ^ 2 * s / 2)) ∧
      ∀ᵐ x ∂P, ∀ n, A x ∈ disjointed R n → vr n (A x) ≤ s → ENNReal.ofReal (Real.exp |c * Z n x|) ≤ Y x := by
  let D : ℕ → Set Window := fun n => disjointed R n ∩ {V | vr n V ≤ s}
  have hD : ∀ n, MeasurableSet (D n) := fun n => (MeasurableSet.disjointed hR n).inter (measurableSet_le (hv n) measurable_const)
  have hDd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
    (disjoint_disjointed R hij).mono inter_subset_left inter_subset_left
  choose S hS hSA using fun n => hA (D n) (hD n)
  let E : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal (Real.exp |c * Z n x|)
  have hE : ∀ n, AEMeasurable (E n) P := fun n =>
    (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp |c * y|)).comp_aemeasurable (hZ n).meas
  have hSE : ∀ n, AEMeasurable ((S n).indicator (E n)) P := fun n => (hE n).indicator (hG _ (hS n))
  refine ⟨fun x => ∑' n, (S n).indicator (E n) x, AEMeasurable.tsum hSE, ?_, ?_⟩
  · rw [lintegral_tsum hSE]
    have h1 : ∀ n, ∫⁻ x, (S n).indicator (E n) x ∂P ≤ 2 * ENNReal.ofReal (Real.exp (c ^ 2 * s / 2)) * P (S n) := fun n => by
      rw [lintegral_indicator (hG _ (hS n))]
      refine exp_on hG (hZ n) (hS n) ?_ c
      filter_upwards [hSA n] with x hx hxS
      exact (hx.2 hxS).2
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_of_le_one_right zero_le ?_
    have h2 : Pairwise (Function.onFun (AEDisjoint P) S) := fun i j hij => by
      have : ∀ᵐ x ∂P, ¬ (x ∈ S i ∧ x ∈ S j) := by
        filter_upwards [hSA i, hSA j] with x h1 h2 h3
        exact disjoint_left.1 (hDd hij) (h1.2 h3.1) (h2.2 h3.2)
      exact measure_eq_zero_iff_ae_notMem.2 this
    rw [← measure_iUnion₀ h2 fun n => (hG _ (hS n)).nullMeasurableSet]
    exact prob_le_one
  · filter_upwards [ae_all_iff.2 hSA] with x hx n h1 h2
    have h3 : x ∈ S n := (hx n).1 ⟨h1, h2⟩
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
    rw [indicator_of_mem h3]

/-! ### Tests of `U` -/

/-- A test of `U` as a test of the plane. -/
def wide (ψ : Test U) : TestC := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩

theorem wide_coe (ψ : Test U) : (wide ψ : ℂ → ℝ) = ψ := rfl

/-- A test of the plane read as a test of `U`. -/
def tst (U : Window) (φ : TestC) : Test U := asTest U φ

theorem tst_coe {φ : TestC} (h : tsupport (φ : ℂ → ℝ) ⊆ points U) : (tst U φ : ℂ → ℝ) = φ := by
  have h1 : ∃ ψ : Test U, ∀ z, ψ z = φ z := ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩, fun _ => rfl⟩
  exact funext (Classical.epsilon_spec h1)

/-- **The residual on the tests of `U`.** -/
theorem cg_on (hG : G ≤ mΩ) {A : Ω → Window} {X : Ω → Fld U} (hXm : AEMeasurable X P) (hA : ∀ᵐ x ∂P, ZBAdmissible (A x))
    (hX : GreenGiven P G X (fun _ => 0) (points ∘ A)) (ψ : Test U) : CG P G (fun x => X x ψ) fun x => greenCov (points (A x)) ψ ψ := by
  have hm : ∀ χ : Test U, AEMeasurable (fun x => X x χ) P := fun χ => (measurable_distOn_apply χ).comp_aemeasurable hXm
  have hc : ∀ χ : Test U, condExp G P (fun x => cis (X x χ)) =ᵐ[P] fun x => egau (greenCov (points (A x)) χ χ) := fun χ =>
    (hX.2.2 χ).trans (ae_of_all _ fun x => charGaussian_zero _)
  refine ⟨hm ψ, ?_, ?_, fun s S hS => ?_⟩
  · have h1 : StronglyMeasurable[G] (condExp G P fun x => cis (X x ψ)) := stronglyMeasurable_condExp
    refine ⟨fun x => -2 * Real.log ‖condExp G P (fun x => cis (X x ψ)) x‖, ?_, ?_⟩
    · exact ((Real.measurable_log.comp h1.norm.measurable).const_mul (-2)).stronglyMeasurable
    · filter_upwards [hc ψ] with x hx
      rw [hx, egau, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]; ring
  · filter_upwards [hA] with x hx
    have := norm_rv_sq hx (wide ψ)
    show 0 ≤ greenCov ((A x : Set ℂ)) (wide ψ) (wide ψ)
    rw [← this]; positivity
  · have e1 : (fun x => cis (s * X x ψ)) = fun x => cis (X x (s • ψ)) := by
      funext x; rw [map_smul, smul_eq_mul]
    rw [e1, ← setIntegral_condExp hG (N25_1Fin.integrable_cis (hm _)) hS]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hc (s • ψ), hA] with x hx hAx
    rw [hx]
    have h2 := norm_rv_sq hAx (s • wide ψ)
    rw [rv_smul hAx, norm_smul, mul_pow, norm_rv_sq hAx, Real.norm_eq_abs, sq_abs] at h2
    show egau (greenCov ((A x : Set ℂ)) (s • wide ψ : TestC) (s • wide ψ : TestC)) = _
    rw [← h2]; rfl

theorem lapT_supp {n : ℕ} {W : Window} (h : kSet (ix n).1 ⊆ points W) : tsupport (lapT n : ℂ → ℝ) ⊆ points W :=
  (tsupport_cmTest_subset (fam n).2).trans (fam_subset h)

/-- A distribution on `U` which is harmonic in `W` does not see Laplacians of tests in `W`. -/
theorem kills {T : Fld U} {W : Window} (hWU : W ≤ U) (hT : HarmonicDist T (points W)) {n : ℕ} (h : kSet (ix n).1 ⊆ points W) :
    T (tst U (lapT n)) = 0 := by
  obtain ⟨g, hg, hr⟩ := hT
  have h1 := lapT_supp h
  have h2 := tst_coe (h1.trans hWU)
  rw [hr _ (by rw [h2]; exact h1), h2]
  exact HarmLoc.integral_mul_cmTest_of_harmonic W.isOpen hg (zsTest (fam n).2) (fam_subset h)

/-! ### The bump field on `U` -/

/-- The part of a disk at distance at least `t/2` from the complement of `U`. -/
def Qs (U : Window) (q : ℂ) (R t : ℝ) : Set ℂ := closedBall q R ∩ {y | ∀ u ∉ U, t / 2 ≤ dist y u}

theorem isCompact_Qs (U : Window) (q : ℂ) (R t : ℝ) : IsCompact (Qs U q R t) := by
  refine (isCompact_closedBall q R).inter_right ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem Qs_sub (U : Window) (q : ℂ) (R : ℝ) {t : ℝ} (ht : 0 < t) : cthickening (t / 16) (Qs U q R t) ⊆ points U := fun x hx => by
  rw [(isCompact_Qs U q R t).cthickening_eq_biUnion_closedBall (by positivity)] at hx
  simp only [mem_iUnion, mem_closedBall] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  by_contra hn
  have := hy.2 x hn
  rw [dist_comm] at this
  linarith

theorem bump_tst {q : ℂ} {R t : ℝ} (ht : 0 < t) (hδ : 0 < t / 16) (T : Fld U) {y : ℂ} (hy : y ∈ Qs U q R t) :
    N26_2.bumpField (Qs U q R t) hδ (Qs_sub U q R ht) T y = T (tst U (nb y ht)) := by
  have hs : closedBall y (t / 16) ⊆ points U := (closedBall_subset_cthickening hy _).trans (Qs_sub U q R ht)
  have hsupp : tsupport (nb y ht : ℂ → ℝ) ⊆ points U := by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall : tsupport (nb y ht : ℂ → ℝ) ⊆ closedBall y (t / 16)).trans hs
    exact (nb_supp y ht hx).le
  have e : tst U (nb y ht) = ((t / 16) ^ 2 * bumpMass)⁻¹ • (bumpTest y hδ hs : Test U) := by
    refine DFunLike.ext _ _ fun x => ?_
    rw [tst_coe hsupp]; rfl
  unfold N26_2.bumpField
  rw [dite_eq_left hy, e, map_smul, smul_eq_mul, div_eq_inv_mul]

end IGBlueprint.Lib.N79_1Rul.Cry
