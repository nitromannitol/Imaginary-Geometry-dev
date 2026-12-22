import IGBlueprint.Lib.N21_1SurvivorDet
import IGBlueprint.Lib.N21_1SurvivorMean

/-!
# Node 21.1, survivor mean: the formula along one path

`path_ito`: for one solution of the radial equation whose noise has the clock as its quadratic
variation along a sequence of partitions of `[0, T]`, and a test supported in the domain at time `T`,
the left-point sums of the tested Poisson factor converge to the initial mean minus the explicit
mean at time `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Survivor

open IGBlueprint.Lib.N21_1Pair

variable {T : ℝ≥0} {K : Set ℂ} {q b C : ℝ} {a : CircleWord} {r : Radial} {B : Angle}

theorem against_eq_setIntegral (f : ℂ → ℝ) (φ : DiskTest) :
    against f φ = ∫ z in tsupport φ, f z * φ z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]).symm

theorem JCont.continuous_param {Z : Type*} [PseudoMetricSpace Z] {T : ℝ} {g : Z → ℝ → ℝ → ℝ}
    (hg : JCont T g) {u : ℝ} (hu : u ∈ Icc 0 T) (w : ℝ) : Continuous fun z => g z u w :=
  ContinuousOn.comp_continuous hg (f := fun z => (z, u, w)) (by fun_prop)
    fun _ => ⟨mem_univ _, hu, mem_univ _⟩

/-- The variance coefficient on the plane. -/
def varC (r : Radial) (q : ℝ) (u : ℝ) (z : ℂ) : ℝ :=
  varCoef r q (⟨z, mem_univ z⟩ : (univ : Set ℂ)) u

theorem varC_continuousOn (hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)))
    (hK : K ⊆ radialDomain r.W T) {u : ℝ} (hu : u ∈ Icc 0 (T:ℝ)) : ContinuousOn (varC r q u) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_const.mul ((jcont_angWW hW hK q 2).continuous_param hu _)

theorem poisson_continuousOn (hq : 0 < q)
    (hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)))
    (hK : K ⊆ radialDomain r.W T) {u : ℝ} (hu : u ∈ Icc 0 (T:ℝ)) :
    ContinuousOn (r.poisson u.toNNReal) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_const.mul ((jcont_angW hW hK q 2).continuous_param hu
    (r.W u.toNNReal))).neg.congr (f := fun z : K => -(Real.sqrt q * angW r.W q 2 z u (r.W u.toNNReal)))
    fun z => ?_
  rw [angW_noise hq hK z hu, neg_neg]
  rfl

theorem survivorMean_continuousOn (hc : Continuous r.W) (hK : K ⊆ radialDomain r.W T) {u : ℝ}
    (hu : u ∈ Icc 0 (T:ℝ)) : ContinuousOn (r.survivorMean a q b C u.toNNReal) K := by
  intro z hz
  have h := survivorMean_harmonic r hc a q b C u.toNNReal z
    (dom_mono (Real.toNNReal_le_iff_le_coe.2 hu.2) (hK hz))
  exact h.1.continuousAt.continuousWithinAt

/-- A tested family of functions is continuous in time. -/
theorem continuousOn_tested (hKc : IsCompact K) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    {g : K → ℝ → ℝ → ℝ} (hg : JCont (T:ℝ) g) {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 (T:ℝ)))
    {f : ℝ → ℂ → ℝ} {κ : ℝ} (hf : ∀ z : K, ∀ u ∈ Icc 0 (T:ℝ), f u z = κ * g z u (V u)) :
    ContinuousOn (fun u => ∫ z in K, f u z * ψ z) (Icc 0 (T:ℝ)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hψ.continuousOn
  have hM' : ∀ z ∈ K, |ψ z| ≤ |M| := fun z hz => (hM z hz).trans (le_abs_self M)
  obtain ⟨L, hL0, hL⟩ := hg.bdd hV
  refine continuousOn_of_dominated (bound := fun _ => |κ| * L * |M|) (fun u hu => ?_)
    (fun u hu => ?_) (integrableOn_const hKc.measure_lt_top.ne) ?_
  · have : ContinuousOn (f u) K := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_const.mul (hg.continuous_param hu (V u))).congr fun z => (hf z u hu).symm
    exact ((this.mul hψ.continuousOn).integrableOn_compact hKc).aestronglyMeasurable
  · refine (ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_mul, hf ⟨z, hz⟩ u hu, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hL ⟨z, hz⟩ u hu) (abs_nonneg _)) (hM' z hz)
      (abs_nonneg _) (by positivity)
  · refine (ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun z hz => ?_)
    exact ((continuousOn_const.mul (hg.along hV (⟨z, hz⟩ : K))).congr fun u hu =>
      hf ⟨z, hz⟩ u hu).mul continuousOn_const

/-- The tested Poisson factor is continuous in time while the test survives. -/
theorem poisson_tested_continuousOn (hq : 0 < q)
    (hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ))) (φ : DiskTest)
    (hφ : tsupport φ ⊆ r.dom T) :
    ContinuousOn (fun u : ℝ => against (r.poisson u.toNNReal) φ) (Icc 0 (T:ℝ)) := by
  refine (continuousOn_tested (K := tsupport φ) φ.hasCompactSupport φ.continuous
    (jcont_angW hW hφ q 2) hW (f := fun u => r.poisson u.toNNReal) (κ := -Real.sqrt q)
    fun z u hu => ?_).congr fun u _ => against_eq_setIntegral _ φ
  rw [neg_mul, angW_noise hq hφ z hu, neg_neg]

/-- At time zero the explicit mean is the initial harmonic profile. -/
theorem survivorMean_zero (hB0 : B 0 = 0) (h : r.solves q (b/Real.sqrt q) a B)
    (hK : K ⊆ radialDomain r.W T) (z : K) :
    r.survivorMean a q b C (0:ℝ).toNNReal z = a.harmonic q C z := by
  have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)) :=
    (h.1.1.comp continuous_real_toNNReal).continuousOn
  have h0 := h.2 0 (by simp)
  have hw0 : r.W 0 = a.w := by rw [h0.2.2.2, hB0]; simp [cotInt]
  have hv0 : ∀ i : a.Idx, r.V i.val 0 = a.v i := fun i => by rw [(h0.2.2.1 i).2]; simp [cotInt]
  have hg : gz r.W z 0 = z := by
    obtain ⟨y, hy⟩ := hK z.2
    exact (IGBlueprint.Lib.N21_3.radialMap_toNNReal hy ⟨le_rfl, T.2⟩).trans hy.1
  rw [survivorMean_expr hW hK z ⟨le_rfl, T.2⟩, word_harmonic_angle_terms]
  simp only [angF, hg, Real.toNNReal_zero, hw0, hv0, intervalIntegral.integral_same, add_zero,
    Complex.add_im, Complex.im_sum]

theorem integral_four {μ : Measure ℂ} {f₁ f₂ f₃ f₄ : ℂ → ℝ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) {x y : ℝ} :
    ∫ z, f₁ z ∂μ - ∫ z, f₂ z ∂μ + (∫ z, f₃ z ∂μ) * x - (∫ z, f₄ z ∂μ) * y =
      ∫ z, (f₁ z - f₂ z + f₃ z * x - f₄ z * y) ∂μ := by
  have h12 : Integrable (fun z => f₁ z - f₂ z) μ := h₁.sub h₂
  have h3 : Integrable (fun z => f₃ z * x) μ := h₃.mul_const x
  have h123 : Integrable (fun z => f₁ z - f₂ z + f₃ z * x) μ := h12.add h3
  rw [integral_sub h123 (h₄.mul_const y), integral_add h12 h3, integral_sub h₁ h₂,
    integral_mul_const, integral_mul_const]

/-- **The survivor mean along one path.** -/
theorem path_ito (hq : 0 < q) (hB0 : B 0 = 0) (h : r.solves q (b/Real.sqrt q) a B)
    (hT : (T:ℝ≥0∞) ≤ r.life) (φ : DiskTest) (hφ : tsupport φ ⊆ r.dom T)
    (hB : ContinuousOn (fun u : ℝ => B u.toNNReal) (Icc 0 (T:ℝ)))
    {s : ℕ → ℕ → ℝ} {N : ℕ → ℕ} (hP : Parts T s N)
    (hQ : ∀ M j : ℕ, j ≤ M+1 → Tendsto (fun k => qv (fun u : ℝ => B u.toNNReal) (s k) (N k)
      (divPt T M j)) atTop (𝓝 (divPt T M j))) :
    Tendsto (fun k => ∑ i ∈ Finset.range (N k), against (r.poisson (s k i).toNNReal) φ *
      (B (s k (i+1)).toNNReal - B (s k i).toNNReal)) atTop
      (𝓝 (against (a.harmonic q C) φ - against (r.survivorMean a q b C T) φ)) := by
  set K := tsupport φ with hKdef
  have hKc : IsCompact K := φ.hasCompactSupport
  have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)) :=
    (h.1.1.comp continuous_real_toNNReal).continuousOn
  have hφc : Continuous φ := φ.continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hφc.continuousOn
  have hM' : ∀ z ∈ K, |φ z| ≤ |M| := fun z hz => (hM z hz).trans (le_abs_self M)
  have hvol : volume K < ⊤ := hKc.measure_lt_top
  set A := |M| * volume.real K with hA
  have hA0 : 0 ≤ A := by positivity
  let H (u : ℝ) : ℝ := ∫ z in K, r.survivorMean a q b C u.toNNReal z * φ z
  let p (u : ℝ) : ℝ := ∫ z in K, r.poisson u.toNNReal z * φ z
  let c (u : ℝ) : ℝ := ∫ z in K, varC r q u z * φ z
  have hint : ∀ {f : ℂ → ℝ}, ContinuousOn f K → IntegrableOn (fun z => f z * φ z) K := fun hf =>
    (hf.mul hφc.continuousOn).integrableOn_compact hKc
  have hc : ContinuousOn c (Icc 0 (T:ℝ)) :=
    continuousOn_tested hKc hφc (jcont_angWW hW hφ q 2) hW (κ := q/2) fun z u _ => rfl
  have key := tendsto_left_sums hP T.2 hB hQ (H := H) (p := p) (c := c) (α := ctrl r a q b) hc
    (ctrl_integrable h hT) ?_
  · have e0 : H 0 = against (a.harmonic q C) φ := by
      rw [against_eq_setIntegral]
      refine setIntegral_congr_fun hKc.measurableSet fun z hz => ?_
      rw [survivorMean_zero hB0 h hφ ⟨z, hz⟩]
    have eT : H T = against (r.survivorMean a q b C T) φ := by
      rw [against_eq_setIntegral]
      simp only [H, Real.toNNReal_coe]
      rfl
    rw [e0, eT] at key
    refine key.congr fun k => Finset.sum_congr rfl fun i _ => ?_
    rw [against_eq_setIntegral]
  · intro ε hε
    obtain ⟨δ, hδ, hloc⟩ := local_survivorMean (C := C) hq h hT hKc hφ hB
      (div_pos hε (by positivity : 0 < A + 1))
    refine ⟨δ, hδ, fun u v hu huv hv hd => ?_⟩
    have huI : u ∈ Icc 0 (T:ℝ) := ⟨hu, huv.trans hv⟩
    have hvI : v ∈ Icc 0 (T:ℝ) := ⟨hu.trans huv, hv⟩
    set x := B v.toNNReal - B u.toNNReal with hx
    set E := (v-u) + (∫ s in u..v, ctrl r a q b s) + x^2 with hE
    have hE0 : 0 ≤ E := by
      have : 0 ≤ ∫ s in u..v, ctrl r a q b s := intervalIntegral.integral_nonneg huv fun s _ =>
        add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
      have := sub_nonneg.2 huv
      positivity
    have i1 := hint (survivorMean_continuousOn (a := a) (q := q) (b := b) (C := C) h.1.1 hφ hvI)
    have i2 := hint (survivorMean_continuousOn (a := a) (q := q) (b := b) (C := C) h.1.1 hφ huI)
    have i3 := hint (poisson_continuousOn hq hW hφ huI)
    have i4 := hint (varC_continuousOn (q := q) hW hφ huI)
    have hEq : H v - H u + p u * x - c u * (x^2 - (v-u)) =
        ∫ z in K, (r.survivorMean a q b C v.toNNReal z - r.survivorMean a q b C u.toNNReal z +
          r.poisson u.toNNReal z * x - varC r q u z * (x^2 - (v-u))) * φ z := by
      have e : ∀ z, (r.survivorMean a q b C v.toNNReal z - r.survivorMean a q b C u.toNNReal z +
          r.poisson u.toNNReal z * x - varC r q u z * (x^2 - (v-u))) * φ z =
          r.survivorMean a q b C v.toNNReal z * φ z - r.survivorMean a q b C u.toNNReal z * φ z +
          r.poisson u.toNNReal z * φ z * x - varC r q u z * φ z * (x^2 - (v-u)) := fun z => by ring
      simp only [e]
      exact integral_four i1 i2 i3 i4
    rw [hEq]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K)
      (f := fun z => (r.survivorMean a q b C v.toNNReal z - r.survivorMean a q b C u.toNNReal z +
          r.poisson u.toNNReal z * x - varC r q u z * (x^2 - (v-u))) * φ z)
      (C := ε/(A+1) * E * |M|) hvol (fun z hz => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hloc ⟨z, hz⟩ u v hu huv hv hd) (hM' z hz) (abs_nonneg _) (by positivity))
    rw [Real.norm_eq_abs] at hb
    refine hb.trans ?_
    calc ε/(A+1) * E * |M| * volume.real K = ε * E * (A/(A+1)) := by rw [hA]; ring
      _ ≤ ε * E * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by positivity)]; linarith)
          (by positivity)
      _ = ε * E := mul_one _

end IGBlueprint.Lib.N21_1Survivor
