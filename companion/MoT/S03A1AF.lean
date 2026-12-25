import LQGMetric.Papers.DFGPS.L2_1Cont
import MoT.S10BrA
import MoT.S03A1ADef
import MoT.S03F1B

/-!
# A1a, part F: the smooth averages `(h, φ_{ε,z})`

Support, mass and scaling of `atScale φ x s`; `(s, z, h) ↦ h (atScale φ z s)` is continuous in `(s, z)` where the
disk is inside the domain, so it is jointly measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Distributions

namespace MoT.S03A1A

variable {φ : ℂ → ℝ}

theorem exp_cancel (s : ℝ) : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp

theorem atScale_off (H : IsMoll φ) {x : ℂ} {s : ℝ} {w : ℂ} (h : Real.exp (-s) ≤ ‖w - x‖) : atScale φ x s w = 0 := by
  unfold atScale
  rw [H.supp, mul_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
  nlinarith [exp_cancel s, Real.exp_pos s, mul_le_mul_of_nonneg_left h (Real.exp_pos s).le]

theorem atScale_smooth (H : IsMoll φ) (x : ℂ) (s : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale φ x s) := by
  unfold atScale
  exact contDiff_const.mul (H.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem atScale_nonneg (H : IsMoll φ) (x : ℂ) (s : ℝ) (w : ℂ) : 0 ≤ atScale φ x s w :=
  mul_nonneg (sq_nonneg _) (H.nonneg _)

theorem atScale_tsupport (H : IsMoll φ) (x : ℂ) (s : ℝ) :
    tsupport (atScale φ x s) ⊆ Metric.closedBall x (Real.exp (-s)) := by
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
  by_contra h
  rw [mem_closedBall_iff_norm, not_le] at h
  exact hw (atScale_off H h.le)

theorem atScale_compact (H : IsMoll φ) (x : ℂ) (s : ℝ) : HasCompactSupport (atScale φ x s) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (atScale_tsupport H x s)

/-- The test `φ_{ε,x}`, `ε = e^{-s}`. -/
def mt (U : Window) (φ : ℂ → ℝ) (s : ℝ) (x : ℂ) : Test U := asTest U (atScale φ x s)

theorem mt_coe (H : IsMoll φ) {U : Window} {x : ℂ} {s : ℝ} (h : Metric.closedBall x (Real.exp (-s)) ⊆ points U) (w : ℂ) :
    mt U φ s x w = atScale φ x s w :=
  S10.asTest_coe (atScale_smooth H x s) (atScale_compact H x s) ((atScale_tsupport H x s).trans h) w

/-- Scaling in integrals. -/
theorem integral_atScale (φ : ℂ → ℝ) (x : ℂ) (s : ℝ) (F : ℂ → ℝ) :
    ∫ w, F w * atScale φ x s w = ∫ z, F (x + (Real.exp (-s) : ℝ) * z) * φ z := by
  have h1 := Measure.integral_comp_smul (volume : Measure ℂ)
    (fun z : ℂ => F (x + (Real.exp (-s) : ℝ) * z) * φ z) (Real.exp s)
  have h2 : ∫ w, F w * atScale φ x s w = ∫ w, F (w + x) * atScale φ x s (w + x) :=
    (integral_add_right_eq_self (fun w => F w * atScale φ x s w) x).symm
  have hc : ((Real.exp (-s) : ℝ) : ℂ) * ((Real.exp s : ℝ) : ℂ) = 1 := by exact_mod_cast exp_cancel s
  rw [h2]
  have h3 : ∀ w : ℂ, F (w + x) * atScale φ x s (w + x) =
      Real.exp s ^ 2 * (fun z : ℂ => F (x + (Real.exp (-s) : ℝ) * z) * φ z) (Real.exp s • w) := fun w => by
    simp only [Complex.real_smul]
    rw [← mul_assoc ((Real.exp (-s) : ℝ) : ℂ), hc, one_mul, add_comm x w]
    unfold atScale
    rw [add_sub_cancel_right]; ring
  simp_rw [h3]
  rw [integral_const_mul, h1, Complex.finrank_real_complex, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem integral_atScale_one (H : IsMoll φ) (x : ℂ) (s : ℝ) : ∫ w, atScale φ x s w = 1 := by
  have := integral_atScale φ x s fun _ => 1
  simpa [H.mass] using this

theorem integrable_atScale (H : IsMoll φ) (x : ℂ) (s : ℝ) : Integrable (atScale φ x s) :=
  (atScale_smooth H x s).continuous.integrable_of_hasCompactSupport (atScale_compact H x s)

/-- The points and scales with the disk inside the domain. -/
def good (U : Window) : Set (ℝ × ℂ) := {p | Metric.closedBall p.2 (Real.exp (-p.1)) ⊆ points U}

/-- Near a point of `good U` all disks are in one compact subset of `U`. -/
theorem good_nhds {U : Window} {p₀ : ℝ × ℂ} (h : p₀ ∈ good U) :
    ∃ δ > 0, ∃ R : ℝ, Metric.closedBall p₀.2 R ⊆ points U ∧
      ∀ p ∈ Metric.closedBall p₀ δ, Metric.closedBall p.2 (Real.exp (-p.1)) ⊆ Metric.closedBall p₀.2 R := by
  obtain ⟨η, hη, hηU⟩ := (isCompact_closedBall p₀.2 (Real.exp (-p₀.1))).exists_cthickening_subset_open U.isOpen h
  have hR : Metric.closedBall p₀.2 (Real.exp (-p₀.1) + η) ⊆ points U := by
    rw [cthickening_closedBall hη.le (Real.exp_pos _).le, add_comm] at hηU
    exact hηU
  have hc : Continuous fun p : ℝ × ℂ => Real.exp (-p.1) + dist p.2 p₀.2 := by fun_prop
  have h1 : ∀ᶠ p in 𝓝 p₀, Real.exp (-p.1) + dist p.2 p₀.2 < Real.exp (-p₀.1) + η :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp [hη])
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  exact ⟨δ, hδ, _, hR, fun p hp => Metric.closedBall_subset_closedBall' (hδ' hp).le⟩

theorem isOpen_good (U : Window) : IsOpen (good U) := by
  rw [isOpen_iff_mem_nhds]
  intro p₀ h
  obtain ⟨δ, hδ, R, hR, hs⟩ := good_nhds h
  exact mem_of_superset (Metric.closedBall_mem_nhds _ hδ) fun p hp => (hs p hp).trans hR

theorem family_smooth (H : IsMoll φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry fun (p : ℝ × ℂ) (y : ℂ) => atScale φ p.2 p.1 y) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : (ℝ × ℂ) × ℂ => Real.exp q.1.1 :=
    Real.contDiff_exp.comp (contDiff_fst.comp contDiff_fst)
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : (ℝ × ℂ) × ℂ => ((Real.exp q.1.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp h1
  exact (h1.pow 2).mul (H.smooth.comp (h3.mul (contDiff_snd.sub (contDiff_snd.comp contDiff_fst))))

theorem continuousOn_eval (H : IsMoll φ) {U : Window} (h : Fld U) :
    ContinuousOn (fun p : ℝ × ℂ => h (mt U φ p.1 p.2)) (good U) := by
  intro p₀ hp₀
  obtain ⟨δ, hδ, R, hR, hsub⟩ := good_nhds hp₀
  refine ContinuousAt.continuousWithinAt ?_
  let S := Metric.closedBall p₀ δ
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : TopologicalSpace.Compacts ℂ := ⟨_, isCompact_closedBall p₀.2 R⟩
  have hKU : (K : Set ℂ) ⊆ (U : Set ℂ) := hR
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale φ (x : ℝ × ℂ).2 (x : ℝ × ℂ).1) :=
    fun x => atScale_smooth H _ _
  have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), atScale φ (x : ℝ × ℂ).2 (x : ℝ × ℂ).1 y = 0 := by
    intro x y hy
    refine atScale_off H ?_
    by_contra hlt
    exact hy (hsub _ x.2 (mem_closedBall_iff_norm.2 (not_le.1 hlt).le))
  have hD : ∀ i : ℕ, Continuous fun p : S × ℂ =>
      iteratedFDeriv ℝ i (atScale φ (p.1 : ℝ × ℂ).2 (p.1 : ℝ × ℂ).1) p.2 := fun i =>
    (LQGMetric.DFGPS.continuous_iteratedFDeriv_snd_rc (family_smooth H) i).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc := LQGMetric.continuous_testFamK K (fun x : S => atScale φ (x : ℝ × ℂ).2 (x : ℝ × ℂ).1) hs hK hD
  have hc2 : Continuous fun x : S => h (TestFunction.ofSupportedIn hKU
      (LQGMetric.testFamK K (fun x : S => atScale φ (x : ℝ × ℂ).2 (x : ℝ × ℂ).1) hs hK x)) :=
    (h.continuous.comp (TestFunction.continuous_ofSupportedIn hKU)).comp hc
  have he : (fun x : S => h (TestFunction.ofSupportedIn hKU
      (LQGMetric.testFamK K (fun x : S => atScale φ (x : ℝ × ℂ).2 (x : ℝ × ℂ).1) hs hK x))) =
      S.domRestrict fun p : ℝ × ℂ => h (mt U φ p.1 p.2) := by
    funext x
    show _ = h (mt U φ (x : ℝ × ℂ).1 (x : ℝ × ℂ).2)
    congr 1
    ext y
    rw [mt_coe H ((hsub _ x.2).trans hR)]
    rfl
  rw [he, ← continuousOn_iff_continuous_domRestrict] at hc2
  exact hc2.continuousAt (Metric.closedBall_mem_nhds _ hδ)

open Classical in
/-- `(h, φ_{ε,z})`, zero where the disk is not inside the domain. -/
def ev (U : Window) (φ : ℂ → ℝ) (p : (ℝ × ℂ) × Fld U) : ℝ := if p.1 ∈ good U then p.2 (mt U φ p.1.1 p.1.2) else 0

theorem measurable_ev (H : IsMoll φ) (U : Window) : Measurable (ev U φ) := by
  have hG : MeasurableSet (good U) := (isOpen_good U).measurableSet
  have h1 : Measurable fun q : (good U) × Fld U => q.2 (mt U φ (q.1 : ℝ × ℂ).1 (q.1 : ℝ × ℂ).2) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (p : good U) (h : Fld U) => h (mt U φ (p : ℝ × ℂ).1 (p : ℝ × ℂ).2))
      (fun h => continuousOn_iff_continuous_domRestrict.1 (continuousOn_eval H h)) (fun p => S03F1.measurable_eval _)
  have hS : MeasurableSet {q : (ℝ × ℂ) × Fld U | q.1 ∈ good U} := measurable_fst hG
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · have h2 : Measurable fun q : {q : (ℝ × ℂ) × Fld U | q.1 ∈ good U} => ((⟨q.1.1, q.2⟩ : good U), q.1.2) :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe)
    convert h1.comp h2 using 1
    funext q
    exact ite_eq_left q.2
  · convert measurable_const (a := (0 : ℝ)) using 1
    funext q
    exact ite_eq_right q.2

open Classical in
theorem molDens_eq (γ : ℝ) (φ : ℂ → ℝ) {U : Window} (h : Fld U) (s : ℝ) (z : ℂ) :
    molDens γ φ h s z = if (s, z) ∈ good U then
      Real.exp (-(γ ^ 2 / 2) * (s + logEnergy φ)) * Real.exp (γ * ev U φ ((s, z), h)) else 0 := by
  unfold molDens ev
  by_cases hp : (s, z) ∈ good U
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact ite_eq_left hp
  · rw [ite_eq_right hp]
    exact ite_eq_right hp

theorem measurable_molDens (H : IsMoll φ) (γ : ℝ) (U : Window) :
    Measurable fun p : (ℝ × ℂ) × Fld U => molDens γ φ p.2 p.1.1 p.1.2 := by
  classical
  simp_rw [molDens_eq]
  refine Measurable.ite (measurable_fst (isOpen_good U).measurableSet) ?_ measurable_const
  refine Measurable.mul (by fun_prop) (((measurable_ev H U).const_mul γ).exp)

theorem molDens_nonneg (γ : ℝ) (φ : ℂ → ℝ) {U : Window} (h : Fld U) (s : ℝ) (z : ℂ) : 0 ≤ molDens γ φ h s z := by
  unfold molDens; split_ifs <;> positivity

end MoT.S03A1A
