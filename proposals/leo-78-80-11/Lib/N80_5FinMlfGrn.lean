import IGBlueprint.Lib.N80_5FinFix
import IGBlueprint.Lib.N80_5FinJnGrt
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N28_3BoundaryFourier
import IGBlueprint.Lib.N34_4LensWindow
import IGBlueprint.Lib.N21_2FinLevel

/-!
# Node 80.5, `MeanLimitF`: the Green term under changes of the source and of the domain

* `cross_zero`: a test in an open-and-closed piece and a test in the rest have covariance 0;
* `green_lim`: domains which exhaust, sources with supports in one compact set which converge uniformly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib LQGMetric N26_1Fin

variable {U A : Window}

/-- A test of a window as a test of the plane. -/
def wide (φ : Test U) : PlaneTest := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun _ _ => trivial⟩

theorem wide_apply (φ : Test U) (z : ℂ) : wide φ z = φ z := rfl

theorem cross_zero (hU : ZBAdmissible U) (hAU : A ≤ U) {C : Set ℂ} (hC : IsOpen C) (hCA : C ⊆ points A)
    (hAC : IsOpen (points A \ C)) (φ S : Test U) (hφ : tsupport φ ⊆ C) (hS : tsupport S ⊆ points A \ C) :
    greenCov (points A) φ S = 0 := by
  rcases C.eq_empty_or_nonempty with he | hne
  · have h0 : φ = (0 : ℝ) • φ := test_ext fun z => by
      show φ z = 0 * φ z
      rw [zero_mul]
      exact image_eq_zero_of_notMem_tsupport fun h => by simpa [he] using hφ h
    rw [h0, greenCov_smul_left hU hAU, zero_mul]
  have hd : Disjoint (tsupport S) (closure C) :=
    disjoint_left.2 fun z hz hzC => by
      obtain ⟨w, hw, hwC⟩ := mem_closure_iff.1 hzC _ hAC (hS hz)
      exact hw.2 hwC
  have h1 := N34_4.greenCov_add_of_split hC hAC hCA hne (wide φ) (wide S) (wide ((1 : ℝ) • φ + S)) hφ hd
    fun u => by show 1 * φ u + S u = φ u + S u; rw [one_mul]
  have hφ' : tsupport (wide ((-1 : ℝ) • φ)) ⊆ C := by
    refine (closure_mono fun z hz => ?_ : _ ⊆ tsupport φ).trans hφ
    intro h
    exact hz (show -1 * φ z = 0 by rw [h, mul_zero])
  have h2 := N34_4.greenCov_add_of_split hC hAC hCA hne (wide ((-1 : ℝ) • φ)) (wide S)
    (wide ((-1 : ℝ) • φ + S)) hφ' hd fun u => rfl
  have h3 : greenCov C (wide ((-1 : ℝ) • φ)) (wide ((-1 : ℝ) • φ)) = greenCov C (wide φ) (wide φ) := by
    have := N21_2Fin.greenCov_neg C (φ : ℂ → ℝ)
    have e : (wide ((-1 : ℝ) • φ) : ℂ → ℝ) = -(φ : ℂ → ℝ) := funext fun z => by
      show -1 * φ z = -φ z; ring
    rw [e]; exact this
  have q1 := greenCov_quad hU hAU 1 φ S
  have q2 := greenCov_quad hU hAU (-1) φ S
  have e1 : greenCov (points A) ((1 : ℝ) • φ + S : Test U) ((1 : ℝ) • φ + S : Test U) =
    greenCov C (wide φ) (wide φ) + greenCov (points A \ C) (wide S) (wide S) := h1
  have e2 : greenCov (points A) ((-1 : ℝ) • φ + S : Test U) ((-1 : ℝ) • φ + S : Test U) =
    greenCov C (wide φ) (wide φ) + greenCov (points A \ C) (wide S) (wide S) := by rw [← h3]; exact h2
  rw [e1] at q1
  rw [e2] at q2
  linarith

/-- The covariance of a test in an open-and-closed piece is the covariance in the piece. -/
theorem inside_eq {B : Window} (hBA : B ≤ A)
    (hAB : IsOpen (points A \ points B)) (φ S : Test U) (hφ : tsupport φ ⊆ points B) (hS : tsupport S ⊆ points B) :
    greenCov (points A) S φ = greenCov (points B) S φ := by
  have h := N21_2.greenCov_clopen_inter (V := points A) (U := points B) A.isOpen B.isOpen hAB (wide S) (wide φ) hS hφ
  rw [show points A ∩ points B = points B from inter_eq_right.2 hBA] at h
  exact h

theorem abs_cov_le (hU : ZBAdmissible U) (hAU : A ≤ U) (φ ψ : Test U) :
    |greenCov (points A) φ ψ| ≤
      Real.sqrt (greenCov (points U) φ φ) * Real.sqrt (greenCov (points U) ψ ψ) := by
  have h : |greenCov (points A) φ ψ| ≤
      Real.sqrt (greenCov (points A) φ φ) * Real.sqrt (greenCov (points A) ψ ψ) := by
    rw [greenCov_eq hU hAU, greenCov_eq hU hAU, greenCov_eq hU hAU, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt (greenCov_le hU hAU φ))
    (Real.sqrt_le_sqrt (greenCov_le hU hAU ψ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The polarized form of `greenCov_exhaust`. -/
theorem cov_exhaust (hU : ZBAdmissible U) (S φ : Test U) (hAU : A ≤ U) (B : ℕ → Window) (hB : ∀ n, B n ≤ A)
    (hex : ∀ C : Set ℂ, IsCompact C → C ⊆ points A → ∀ᶠ n in atTop, C ⊆ points (B n)) :
    Tendsto (fun n => greenCov (points (B n)) S φ) atTop (𝓝 (greenCov (points A) S φ)) := by
  have key : ∀ ψ : Test U, Tendsto (fun n => greenCov (points (B n)) ψ ψ) atTop (𝓝 (greenCov (points A) ψ ψ)) :=
    fun ψ => Root80_5.greenCov_exhaust hU ψ hAU (fun n => points (B n)) (fun n => (B n).isOpen) hB hex A.isOpen
  have hf : ∀ {D : Window}, D ≤ U → greenCov (points D) S φ =
      (greenCov (points D) ((1 : ℝ) • S + φ : Test U) ((1 : ℝ) • S + φ : Test U) -
        greenCov (points D) S S - greenCov (points D) φ φ) / 2 := fun hD => by
    rw [greenCov_quad hU hD]; ring
  rw [hf hAU]
  refine ((((key _).sub (key S)).sub (key φ)).div_const 2).congr fun n => ?_
  rw [hf ((hB n).trans hAU)]

/-- **The Green term is continuous**: the domains exhaust, the sources converge uniformly, their supports stay in a compact set. -/
theorem green_lim (hU : ZBAdmissible U) (hAU : A ≤ U) (B : ℕ → Window) (hB : ∀ n, B n ≤ A)
    (hex : ∀ C : Set ℂ, IsCompact C → C ⊆ points A → ∀ᶠ n in atTop, C ⊆ points (B n))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) (s : ℕ → Test U) (S φ : Test U)
    (hs : ∀ n, ∀ z ∉ K, s n z = S z) (hl : TendstoUniformlyOn (fun n => (s n : ℂ → ℝ)) S atTop K) :
    Tendsto (fun n => greenCov (points (B n)) (s n) φ) atTop (𝓝 (greenCov (points A) S φ)) := by
  obtain ⟨χ, -, hχ0, hχ1⟩ : ∃ χ : Test U, True ∧ (∀ z, 0 ≤ χ z) ∧ ∀ z ∈ K, χ z = 1 := by
    obtain ⟨g, hg⟩ := exists_plateau (U := U) hK hKU
    obtain ⟨V, -, hKV, hV⟩ := hg.2.2.2
    refine ⟨⟨fun z => g z ^ 2, hg.1.pow 2, hg.2.1.comp_left (g := fun x : ℝ => x ^ 2) (by simp), ?_⟩, trivial,
      fun z => sq_nonneg _, fun z hz => ?_⟩
    · refine Subset.trans (closure_mono (Function.support_subset_iff'.2 fun z hz => ?_)) hg.2.2.1
      show g z ^ 2 = 0
      rw [Function.notMem_support.1 hz]; ring
    · show g z ^ 2 = 1
      rw [hV (hKV hz)]; ring
  set d : ℕ → Test U := fun n => (-1 : ℝ) • S + s n with hd
  have hdz : ∀ n z, d n z = s n z - S z := fun n z => by
    show -1 * S z + s n z = _; ring
  have h0 : Tendsto (fun n => greenCov (points (B n)) (d n) φ) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    set a := Real.sqrt (greenCov (points U) χ χ) * Real.sqrt (greenCov (points U) φ φ) with ha
    have ha0 : 0 ≤ a := by positivity
    have hδ : 0 < ε / (a + 1) := by positivity
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hl _ hδ)
    refine ⟨n0, fun n hn => ?_⟩
    set δ := ε / (a + 1) with hδd
    have h1 : greenCov (points U) (d n) (d n) ≤ greenCov (points U) (δ • χ : Test U) (δ • χ : Test U) := by
      refine N28_3.greenCov_le_of_abs_test_le hU (fun z => mul_nonneg hδ.le (hχ0 z)) fun z => ?_
      show |d n z| ≤ δ * χ z
      rw [hdz]
      by_cases hz : z ∈ K
      · have h := hn0 n hn.le z hz
        rw [hχ1 z hz, mul_one, ← Real.dist_eq, dist_comm]
        exact h.le
      · rw [hs n z hz, sub_self, abs_zero]
        exact mul_nonneg hδ.le (hχ0 z)
    have h2 : greenCov (points U) (δ • χ : Test U) (δ • χ : Test U) = δ ^ 2 * greenCov (points U) χ χ := by
      rw [greenCov_smul_left hU le_rfl, greenCov_comm hU le_rfl, greenCov_smul_left hU le_rfl]; ring
    have h3 : Real.sqrt (greenCov (points U) (d n) (d n)) ≤ δ * Real.sqrt (greenCov (points U) χ χ) := by
      refine (Real.sqrt_le_sqrt (h1.trans_eq h2)).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le]
    rw [Real.dist_eq, sub_zero]
    refine (abs_cov_le hU ((hB n).trans hAU) (d n) φ).trans_lt ?_
    calc _ ≤ δ * a := by
          rw [ha, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ < δ * (a + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have h1 := (cov_exhaust hU S φ hAU B hB hex).add h0
  rw [add_zero] at h1
  refine h1.congr fun n => ?_
  have hBU := (hB n).trans hAU
  rw [hd, greenCov_add_left hU hBU, greenCov_smul_left hU hBU]
  ring

end IGBlueprint.Lib.N80_5FinMlf
