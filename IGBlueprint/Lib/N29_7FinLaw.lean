import IGBlueprint.Lib.N29_7FinGauss
import IGBlueprint.Lib.N25_6FinCollar
import IGBlueprint.Lib.N25_6FinRay

/-! A field with the Gaussian characters of a clean ray, read through the based lenses: every pulled
field has the law of the cone, and lenses of distinct components give independent fields. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin LQGMetric

variable {p : Seed} {e : PlaneRay} {θ θ' : ℝ} {l : Lens} {J : Measure PlaneField}

/-! ### The mean of the cone -/

theorem cone_valid (p : Seed) (d : ℝ) : (coneHeights p d).valid := by
  intro y hy
  have hy0 : y ≠ 0 := fun h => hy (by rw [h]; exact Finset.mem_singleton_self _)
  rcases lt_or_gt_of_ne hy0 with h | h
  · filter_upwards [Iio_mem_nhds h] with z hz
    show (if z < 0 then _ else _) = if y < 0 then _ else _
    rw [ite_eq_left (show z < 0 from hz), ite_eq_left h]
  · filter_upwards [Ioi_mem_nhds h] with z hz
    show (if z < 0 then _ else _) = if y < 0 then _ else _
    rw [ite_eq_right (not_lt.2 (le_of_lt hz)), ite_eq_right (not_lt.2 h.le)]

/-- **The mean with the heights of the cone is affine in the argument.** -/
theorem cone_mean (p : Seed) (d : ℝ) : EqOn (coneHeights p d).mean (fun ζ => cone0 p ζ + d) H := by
  have hfin : ((coneHeights p d).changes : Set ℝ).Finite := Finset.finite_toSet _
  refine N37_3K0.eqOn_of_isBHE hfin hfin (N25_6Fin.mean_spec (cone_valid p d)) ⟨fun z hz => ?_, ?_, fun x hx => ?_⟩
  · have h1 : InnerProductSpace.HarmonicAt Complex.arg z := N25_6Fin.harmonicAt_arg (Or.inr (ne_of_gt hz))
    have h2 := ((h1.const_smul (c := (2 * lam p.q - p.r) / π)).add
      (InnerProductSpace.harmonicAt_const (-lam p.q + d) : InnerProductSpace.HarmonicAt (fun _ : ℂ => -lam p.q + d) z))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 h2
    show (2 * lam p.q - p.r) / π * Complex.arg w + (-lam p.q + d) = _
    unfold cone0; ring
  · refine ⟨|(-lam p.q)| + |(2 * lam p.q - p.r) / π| * π + |d|, fun z _ => ?_⟩
    have h1 : |cone0 p z| ≤ |(-lam p.q)| + |(2 * lam p.q - p.r) / π| * π := by
      unfold cone0
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi z) (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add h1 le_rfl)
  · have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact Finset.mem_coe.2 (Finset.mem_singleton_self _))
    have h1 : Tendsto Complex.arg (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (Complex.arg x)) := by
      have h2 := contOn_arg (x : ℂ) ⟨by simp, by exact_mod_cast hx0⟩
      refine h2.mono_left (nhdsWithin_mono _ fun w hw => ?_)
      have hw' : 0 < w.im := hw
      exact ⟨hw'.le, fun h => by rw [h] at hw'; simp at hw'⟩
    have h3 : Tendsto (fun z => cone0 p z + d) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (cone0 p x + d)) :=
      ((h1.const_mul _).const_add _).add_const _
    have h4 : (coneHeights p d).value x = cone0 p x + d := by
      show (if x < 0 then lam p.q - p.r + d else -lam p.q + d) = _
      unfold cone0
      rcases lt_or_gt_of_ne hx0 with h | h
      · rw [ite_eq_left h, Complex.arg_ofReal_of_neg h, div_mul_cancel₀ _ Real.pi_pos.ne']; ring
      · rw [ite_eq_right (not_lt.2 h.le), Complex.arg_ofReal_of_nonneg h.le]; ring
    rw [h4]; exact h3

/-! ### Pulling back through a lens -/

/-- The correction term of the pulled field. -/
def corr (p : Seed) (l : Lens) (θ : ℝ) (z : ℂ) : ℝ :=
  θ * p.σ - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z

theorem corr_cont (hf : Fine e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) (θ' : ℝ) :
    ContinuousOn (corr p l θ') H := by
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap hf p θ hl
  obtain ⟨Θ, hΘ⟩ := C.exists_diag
  have h1 : ContinuousOn l.liftMap H := hL.diff.continuousOn
  have h2 : ContinuousOn l.argument H := by
    have h3 : ContinuousOn (fun z => Θ (z, z)) H :=
      hΘ.cont.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩
    exact h3.congr fun z hz => argument_eq rfl hΘ hz
  unfold corr
  exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub (continuousOn_const.mul h2)

theorem coneMean_corr (p : Seed) (l : Lens) (θ θ' : ℝ) (z : ℂ) :
    coneMean p l z + -(θ * p.σ) + corr p l θ' z = cone0 p z + (θ' - θ) * p.σ := by
  unfold coneMean corr; ring

/-- A lens of a clean ray has a rule for its pulled field. -/
theorem Clean.rule (h : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) (θ' : ℝ) :
    ∃ P : HTest → TestC, (∀ ψ : HTest, IsPush l.project hWin ψ (P ψ)) ∧ (∀ ψ : HTest, tsupport (P ψ : ℂ → ℝ) ⊆ l.physical) ∧
      (∀ (g : PlaneField) (ψ : HTest), l.field p θ' g ψ = g (P ψ) + ∫ z, corr p l θ' z * ψ z) ∧
      ∀ (u : ℂ → ℝ) (ψ : HTest), ∫ y, u y * P ψ y = ∫ z, u (l.project z) * ψ z := by
  obtain ⟨hd, hb, -, -⟩ := h.chart hl
  have hU : MapsTo l.project (points hWin) (points (⊤ : Window)) := fun _ _ => by rw [N29_1.points_top]; trivial
  choose P hP hPs using fun ψ : HTest => exists_push (U := ⊤) (V := hWin) hd hb.injOn hU ψ
  refine ⟨P, hP, fun ψ => (hPs ψ).trans ?_, fun g ψ => ?_, fun u ψ => (hP ψ).integral hd hb.injOn hU u⟩
  · rw [← hb.image_eq]; exact image_mono ψ.tsupport_subset
  · exact (hP ψ).apply hd hb.injOn hU (corr_cont h.fine hl θ') g

theorem measurable_field (h : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) (θ' : ℝ) :
    Measurable (l.field p θ' : PlaneField → HField) := by
  obtain ⟨P, -, -, h1, -⟩ := h.rule hl θ'
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  simp only [h1]
  exact (LQGMetric.measurable_distOn_apply (P ψ)).add_const _

/-- The Green form of a pushed test. -/
theorem Clean.green (h : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    (hS : Pit (slit e)) {ψ : HTest} {φ : TestC} (hP : IsPush l.project hWin ψ φ)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ l.physical) : greenCov (slit e) φ φ = greenCov H ψ ψ := by
  obtain ⟨hd, hb, hsub, ho⟩ := h.chart hl
  rw [green_comp hS (h.comp hl) hsub hφ]
  let U : Window := ⟨l.physical, ho⟩
  obtain ⟨φ', hφ', -⟩ := exists_push (U := U) (V := hWin) hd hb.injOn hb.mapsTo ψ
  have h1 : (φ : ℂ → ℝ) = φ' := hP.unique hd hb.injOn hφ'
  rw [h1]
  have h2 := N24_3Fin.green_push (U := U) (V := hWin) (g := l.project) hd hb isClosed_empty isClosed_empty
    (fun z _ => Iff.rfl) hφ' hφ'
  rwa [sdiff_empty, sdiff_empty] at h2

/-! ### The laws of the pulled fields -/

/-- The characters of the pulled field. -/
theorem Clean.field_char (h : Clean e) (hp : p.good) (hb : l.based p θ e.sequence) (hS : Pit (slit e))
    (hJ : GaussOn J (slit e) l.physical fun z => mlim p e z + -(θ * p.σ)) (θ' : ℝ) (ψ : HTest) :
    ∫ g, cis (l.field p θ' g ψ) ∂J =
      charGaussian (∫ z, (coneHeights p ((θ' - θ) * p.σ)).mean z * ψ z) (greenCov H ψ ψ) := by
  obtain ⟨P, h1, h2, h3, h4⟩ := h.rule hb.1 θ'
  have hcr := corr_cont h.fine hb.1 θ'
  have hcone : ContinuousOn (fun ζ => cone0 p ζ + (θ' - θ) * p.σ) H := by
    have h5 : ContinuousOn (coneHeights p ((θ' - θ) * p.σ)).mean H := fun z hz =>
      ((N25_6Fin.mean_spec (cone_valid p ((θ' - θ) * p.σ))).1 z hz).1.continuousAt.continuousWithinAt
    exact h5.congr fun z hz => (cone_mean p _ hz).symm
  have e1 : ∀ g : PlaneField, cis (l.field p θ' g ψ) = cis (g (P ψ)) * cis (∫ z, corr p l θ' z * ψ z) := fun g => by
    rw [h3, N42_1Fin.cis_add]
  simp_rw [e1]
  rw [integral_mul_const, hJ (P ψ) (h2 ψ), ← N24_3Fin.charG_add, h.green hb.1 hS (h1 ψ) (h2 ψ), h4]
  congr 1
  have h0 : ∀ z ∉ H, ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hn => hz (ψ.tsupport_subset hn)
  have e2 : ∫ z, (mlim p e (l.project z) + -(θ * p.σ)) * ψ z =
      ∫ z, ((cone0 p z + (θ' - θ) * p.σ) * ψ z - corr p l θ' z * ψ z) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ H
    · show (mlim p e (l.project z) + -(θ * p.σ)) * ψ z = (cone0 p z + (θ' - θ) * p.σ) * ψ z - corr p l θ' z * ψ z
      rw [h.mlim_eq hp hb hz, ← coneMean_corr p l θ θ' z]; ring
    · simp only [h0 z hz, mul_zero, sub_zero]
  rw [e2, integral_sub (N21_2Fin.integrable_mul_test (V := hWin) hcone ψ)
    (N21_2Fin.integrable_mul_test (V := hWin) hcr ψ), sub_add_cancel]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ H
  · show _ * ψ z = _ * ψ z
    rw [cone_mean p _ hz]
  · simp only [h0 z hz, mul_zero]

/-- **The field pulled back by a based lens has the law with the heights of the cone.** -/
theorem Clean.field_law [IsProbabilityMeasure J] (h : Clean e) (hp : p.good) (hb : l.based p θ e.sequence)
    (hS : Pit (slit e)) (hJ : GaussOn J (slit e) l.physical fun z => mlim p e z + -(θ * p.σ)) (θ' : ℝ) :
    HasLawOn J (l.field p θ') (coneHeights p ((θ' - θ) * p.σ)).law := by
  have hm := measurable_field h hb.1 θ'
  refine ⟨hm.aemeasurable, ?_⟩
  set m := (coneHeights p ((θ' - θ) * p.σ)).mean with hmdef
  have hmc : ContinuousOn m H := fun z hz =>
    ((N25_6Fin.mean_spec (cone_valid p ((θ' - θ) * p.σ))).1 z hz).1.continuousAt.continuousWithinAt
  have hli : LocallyIntegrableOn m (points hWin) := hmc.locallyIntegrableOn hWin.isOpen.measurableSet
  have hP1 : IsProbabilityMeasure (J.map (l.field p θ')) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hP2 : IsProbabilityMeasure (gffLaw hWin m) := (N25_2.gff_gffLaw N4_1.hWin_adm' hli).1
  show J.map (l.field p θ') = gffLaw hWin m
  refine N37_3.fld_ext fun ψ => ?_
  rw [N37_3.integral_exp_gffLaw hli, integral_map hm.aemeasurable (by
    have := (N42_1Fin.measurable_cis.comp (LQGMetric.measurable_distOn_apply ψ)).aestronglyMeasurable (μ := J.map (l.field p θ'))
    refine this.congr (ae_of_all _ fun T => ?_)
    exact N42_1Fin.cis_eq _)]
  have h1 := h.field_char hp hb hS hJ θ' ψ
  simp_rw [N42_1Fin.cis_eq] at h1
  rw [h1, charGaussian]
  congr 1
  rw [← hmdef]
  push_cast
  congr 1
  show ((greenCov H ψ ψ : ℝ) : ℂ) / 2 = _
  rw [show (greenCov H ψ ψ) = QuantumZipper.zeroGFFTestCov (hWin : Set ℂ) ψ ψ from rfl]
  ring

end IGBlueprint.Lib.N29_7Fin
