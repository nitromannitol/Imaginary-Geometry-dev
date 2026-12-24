import IGBlueprint.S01
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Couplings
import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import IGBlueprint.Lib.N11_1FinGau

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- A domain and a mean for which the Gaussian field exists. -/
def FieldData (U : Set ℂ) (m : ℂ → ℝ) : Prop :=
  (∃ h : IsOpen U, LQGMetric.ZBAdmissible ⟨U, h⟩) ∧ Harmonic U m

/-- Generic: Gaussian fields with harmonic means, measurably in the parameter. The mean `regular ⊤ (m t)` is a
distribution whatever `m t` is; what is needed is (1) for one admissible `U` a random distribution on the whole plane
with variance `greenCov U φ φ` (zero-boundary part of the Markov decomposition, extended by zero; compare
`exists_zb` in Lib/N25_2GffLaw, which gives it on `U` only), (2) measurability in `t` from the characteristic
functions of finitely many tests. -/
def Piece.pol (g : PlaneTest → PlaneTest → ℝ) (a b : PlaneTest) : ℝ :=
  (g (a + b) (a + b) - g (a - b) (a - b)) / 4

namespace Piece

/-- The zero-boundary covariance as a form on plane tests. -/
def gc (U : Set ℂ) (a b : PlaneTest) : ℝ := greenCov U a b

/-- The values of a field at the tests of a finite set. -/
def proj (I : Finset PlaneTest) (T : PlaneField) : I → ℝ := fun i => T i

theorem measurable_proj (I : Finset PlaneTest) : Measurable (proj I) :=
  measurable_pi_iff.2 fun i => LQGMetric.measurable_distOn_apply (i : PlaneTest)

/-- The mean vector of a field on a finite set of tests. -/
def mean (M : PlaneField) (I : Finset PlaneTest) : EuclideanSpace ℝ I := WithLp.toLp 2 fun i => M i

/-- The polarised covariance matrix on a finite set of tests. -/
def mat (g : PlaneTest → PlaneTest → ℝ) (I : Finset PlaneTest) : Matrix I I ℝ := fun i j => pol g i j

/-- The Gaussian vector on a finite set of tests with mean `M` and the polarised matrix of `g`. -/
def gauss (M : PlaneField) (g : PlaneTest → PlaneTest → ℝ) (I : Finset PlaneTest) : Measure (I → ℝ) :=
  (multivariateGaussian (mean M I) (mat g I)).map (fun x : EuclideanSpace ℝ I => fun j => x j)

/-- The characteristic function of a multivariate Gaussian vector, written with coordinates. -/
theorem mvg_char {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℝ) (S : Matrix ι ι ℝ)
    (hS : S.PosSemidef) (u : ι → ℝ) :
    ∫ x, Complex.exp (((∑ j, u j * x j : ℝ) : ℂ) * Complex.I)
        ∂((multivariateGaussian (WithLp.toLp 2 m) S).map (fun x : EuclideanSpace ℝ ι => fun j => x j)) =
      Complex.exp (((∑ j, u j * m j : ℝ) : ℂ) * Complex.I - ((∑ i, ∑ j, u i * u j * S i j : ℝ) : ℂ) / 2) := by
  have hT : Measurable (fun x : EuclideanSpace ℝ ι => fun j => x j) := by fun_prop
  rw [integral_map hT.aemeasurable (IGBlueprint.Lib.N11_1FinAff.measurable_cis u).aestronglyMeasurable]
  have h := charFun_multivariateGaussian (μ := WithLp.toLp 2 m) hS (WithLp.toLp 2 u)
  rw [charFun_apply] at h
  have e1 : ∀ x : EuclideanSpace ℝ ι, inner ℝ x (WithLp.toLp 2 u) = ∑ j, u j * x j := by
    intro x
    simp [PiLp.inner_apply]
  simp only [e1] at h
  rw [h]
  congr 1
  congr 1
  · congr 2
    simp [PiLp.inner_apply, mul_comm]
  · congr 2
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- For an admissible domain the zero-boundary covariance is the covariance of a Gaussian field, so its
quadratic form is expanded by the polarised values, polarisation is symmetric, and the diagonal is nonnegative. -/
theorem cov_facts {V : Window} (hV : LQGMetric.ZBAdmissible V) :
    (∀ (I : Finset PlaneTest) (u : I → ℝ),
      gc (points V) (∑ i, u i • (i : PlaneTest)) (∑ i, u i • (i : PlaneTest)) =
        ∑ i, ∑ j, u i * u j * pol (gc (points V)) i j) ∧
    (∀ a b : PlaneTest, pol (gc (points V)) a b = pol (gc (points V)) b a) ∧
    (∀ a : PlaneTest, 0 ≤ gc (points V) a a) := by
  obtain ⟨ν, hP, hZ, -⟩ := IGBlueprint.Lib.N22_1.exists_plane_ambient_zb_law hV
  -- Every evaluation of the field is a square integrable Gaussian variable.
  have hL : ∀ a : PlaneTest, MemLp (fun T : PlaneField => T a) 2 ν := fun a =>
    (hZ.gaussian.hasGaussianLaw_eval a).memLp_two
  have hc : ∀ a b : PlaneTest,
      gc (points V) a b = cov[fun T : PlaneField => T a, fun T => T b; ν] := fun a b =>
    (hZ.covariance_eq' a b).symm
  -- Polarisation of the covariance of the linear evaluations.
  have hpol : ∀ a b : PlaneTest,
      pol (gc (points V)) a b = cov[fun T : PlaneField => T a, fun T => T b; ν] := by
    intro a b
    have e1 : (fun T : PlaneField => T (a + b)) = (fun T => T a) + (fun T => T b) :=
      funext fun T => map_add T a b
    have e2 : (fun T : PlaneField => T (a - b)) = (fun T => T a) - (fun T => T b) :=
      funext fun T => map_sub T a b
    unfold pol
    rw [hc, hc, e1, e2, covariance_add_left (hL a) (hL b) ((hL a).add (hL b)),
      covariance_add_right (hL a) (hL a) (hL b), covariance_add_right (hL b) (hL a) (hL b),
      covariance_sub_left (hL a) (hL b) ((hL a).sub (hL b)),
      covariance_sub_right (hL a) (hL a) (hL b), covariance_sub_right (hL b) (hL a) (hL b),
      covariance_comm (X := fun T : PlaneField => T b) (Y := fun T : PlaneField => T a)]
    ring
  refine ⟨fun I u => ?_, fun a b => ?_, fun a => ?_⟩
  · -- The evaluation at a combination of tests is the same combination of evaluations.
    have e : (fun T : PlaneField => T (∑ i, u i • (i : PlaneTest))) =
        fun T => ∑ i : I, u i * T i :=
      funext fun T => by simp only [map_sum, map_smul, smul_eq_mul]
    rw [hc, e, covariance_fun_sum_fun_sum (fun i : I => (hL (i : PlaneTest)).const_mul (u i))
      (fun i : I => (hL (i : PlaneTest)).const_mul (u i))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    rw [hpol]
    ring
  · rw [hpol, hpol, covariance_comm]
  · rw [hc, covariance_self (hL a).aestronglyMeasurable.aemeasurable]
    exact variance_nonneg _ _

/-- The plane field of an admissible domain shifted by a fixed distribution has the expected Gaussian
characteristic functional. -/
theorem shifted_law {V : Window} (hV : LQGMetric.ZBAdmissible V) (M : PlaneField) :
    ∃ μ : Measure PlaneField, IsProbabilityMeasure μ ∧
      ∀ φ : PlaneTest, ∫ T, cis (T φ) ∂μ = charGaussian (M φ) (greenCov (points V) φ φ) := by
  obtain ⟨ν, hP, -, hχ⟩ := IGBlueprint.Lib.N22_1.exists_plane_ambient_zb_law hV
  exact ⟨ν.map (fun T => T + M), inferInstance,
    fun φ => IGBlueprint.Lib.N22_1.ambient_shift_char hχ M φ⟩

/-- A form whose quadratic values are expanded by its polarisation gives a positive semidefinite matrix. -/
theorem mat_psd (g : PlaneTest → PlaneTest → ℝ)
    (hgram : ∀ (I : Finset PlaneTest) (u : I → ℝ),
      g (∑ i, u i • (i : PlaneTest)) (∑ i, u i • (i : PlaneTest)) = ∑ i, ∑ j, u i * u j * pol g i j)
    (hsymm : ∀ a b, pol g a b = pol g b a) (hnn : ∀ a, 0 ≤ g a a) (I : Finset PlaneTest) :
    (mat g I).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · ext i j
    exact hsymm _ _
  · have h := hnn (∑ i, u i • (i : PlaneTest))
    rw [hgram I u] at h
    refine h.trans (le_of_eq ?_)
    change _ = ∑ i, u i * ∑ j, mat g I i j * u j
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold mat
    ring

/-- A law on fields with Gaussian characteristic functional has Gaussian finite dimensional marginals,
with the polarised covariance matrix. -/
theorem marginal_eq (μ : Measure PlaneField) [IsProbabilityMeasure μ] (M : PlaneField)
    (g : PlaneTest → PlaneTest → ℝ)
    (hgram : ∀ (I : Finset PlaneTest) (u : I → ℝ),
      g (∑ i, u i • (i : PlaneTest)) (∑ i, u i • (i : PlaneTest)) = ∑ i, ∑ j, u i * u j * pol g i j)
    (hsymm : ∀ a b, pol g a b = pol g b a) (hnn : ∀ a, 0 ≤ g a a)
    (hc : ∀ φ : PlaneTest, ∫ T, cis (T φ) ∂μ = charGaussian (M φ) (g φ φ)) (I : Finset PlaneTest) :
    μ.map (proj I) = gauss M g I := by
  have hS := mat_psd g hgram hsymm hnn I
  have : IsProbabilityMeasure (μ.map (proj I)) := inferInstance
  have : IsProbabilityMeasure (gauss M g I) := by
    unfold gauss
    infer_instance
  refine IGBlueprint.Lib.N11_1FinAff.ext_char fun u => ?_
  rw [integral_map (measurable_proj I).aemeasurable
    (IGBlueprint.Lib.N11_1FinAff.measurable_cis u).aestronglyMeasurable]
  unfold gauss mean
  rw [mvg_char _ _ hS u]
  -- The exponent is the field evaluated at a combination of the tests.
  have e : ∀ T : PlaneField, Complex.exp (((∑ j, u j * proj I T j : ℝ) : ℂ) * Complex.I) =
      cis (T (∑ j, u j • (j : PlaneTest))) := by
    intro T
    simp only [cis, proj, map_sum, map_smul, smul_eq_mul]
  have hm : M (∑ j, u j • (j : PlaneTest)) = ∑ j, u j * M j := by
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [e]
  rw [hc, hgram I u, hm]
  unfold charGaussian
  rw [mul_comm Complex.I]
  rfl

/-- The Gaussian vectors depend measurably on the parameter when the mean and the diagonal of the form do. -/
theorem measurable_gauss {θ : Type} [MeasurableSpace θ] (M : θ → PlaneField) (hM : Measurable M)
    (g : θ → PlaneTest → PlaneTest → ℝ) (hg : ∀ φ, Measurable fun t => g t φ φ)
    (I : Finset PlaneTest) {S : Set (I → ℝ)} (hS : MeasurableSet S) :
    Measurable fun t => gauss (M t) (g t) I S := by
  have h1 : Measurable fun t => (mean (M t) I, mat (g t) I) := by
    refine Measurable.prodMk ?_ ?_
    · exact (WithLp.measurable_toLp 2 (I → ℝ)).comp
        (measurable_pi_iff.2 fun i => (LQGMetric.measurable_distOn_apply (i : PlaneTest)).comp hM)
    · refine Measurable.of_eval_matrix _ fun i j => ?_
      exact ((hg ((i : PlaneTest) + j)).sub (hg ((i : PlaneTest) - j))).div_const 4
  have hT : Measurable (fun x : EuclideanSpace ℝ I => fun j => x j) := by fun_prop
  exact (Measure.measurable_coe hS).comp
    ((Measure.measurable_map _ hT).comp (measurable_multivariateGaussian.comp h1))

/-- A family of laws on plane fields which on a measurable set of parameters are Gaussian with measurable
mean and measurable variances, and which is a fixed law elsewhere, is measurable in the parameter. -/
theorem measurable_family {θ : Type} [MeasurableSpace θ] (μ : θ → Measure PlaneField)
    [∀ t, IsProbabilityMeasure (μ t)] (G : Set θ) (hG : MeasurableSet G)
    (M : θ → PlaneField) (hM : Measurable M) (g : θ → PlaneTest → PlaneTest → ℝ)
    (hg : ∀ φ, Measurable fun t => g t φ φ)
    (hgram : ∀ t ∈ G, ∀ (I : Finset PlaneTest) (u : I → ℝ),
      g t (∑ i, u i • (i : PlaneTest)) (∑ i, u i • (i : PlaneTest)) =
        ∑ i, ∑ j, u i * u j * pol (g t) i j)
    (hsymm : ∀ t ∈ G, ∀ a b, pol (g t) a b = pol (g t) b a)
    (hnn : ∀ t ∈ G, ∀ a, 0 ≤ g t a a)
    (hc : ∀ t ∈ G, ∀ φ : PlaneTest, ∫ T, cis (T φ) ∂μ t = charGaussian (M t φ) (g t φ φ))
    (hoff : ∀ t ∉ G, μ t = Measure.dirac 0) : Measurable μ := by
  -- The cylinder sets of finitely many tests generate the sigma field and are closed under intersection.
  have hgen : (inferInstance : MeasurableSpace PlaneField) = MeasurableSpace.generateFrom
      {s | ∃ c ∈ measurableCylinders (fun _ : PlaneTest => ℝ),
        (fun (T : PlaneField) (φ : PlaneTest) => T φ) ⁻¹' c = s} := by
    change MeasurableSpace.comap (fun (T : PlaneField) (φ : PlaneTest) => T φ) MeasurableSpace.pi = _
    rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
    rfl
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen
    (isPiSystem_measurableCylinders.comap _) ?_
  rintro _ ⟨c, hc', rfl⟩
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders c).1 hc'
  change Measurable fun t => μ t (proj I ⁻¹' S)
  -- On the good set the mass of a cylinder is that of a Gaussian vector, elsewhere it is constant.
  have e : (fun t => μ t (proj I ⁻¹' S)) =
      G.piecewise (fun t => gauss (M t) (g t) I S) (fun _ => Measure.dirac (0 : PlaneField) (proj I ⁻¹' S)) := by
    funext t
    by_cases ht : t ∈ G
    · rw [Set.piecewise_eq_of_mem _ _ _ ht,
        ← marginal_eq (μ t) (M t) (g t) (hgram t ht) (hsymm t ht) (hnn t ht) (hc t ht) I,
        Measure.map_apply (measurable_proj I) hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht, hoff t ht]
  rw [e]
  exact Measurable.piecewise hG (measurable_gauss M hM g hg I hS) measurable_const

end Piece

theorem gauss_kernel {θ : Type} [MeasurableSpace θ] (U : θ → Set ℂ) (m : θ → ℂ → ℝ) (G : Set θ)
    (hG : MeasurableSet G) (hd : ∀ t ∈ G, FieldData (U t) (m t))
    (hm : Measurable fun t => regular ⊤ (m t))
    (hv : ∀ φ : PlaneTest, Measurable fun t => greenCov (U t) φ φ) :
    ∃ N : Kernel θ PlaneField, IsMarkovKernel N ∧ ∀ t ∈ G, ∀ φ : PlaneTest,
      ∫ h, cis (h φ) ∂N t = charGaussian (regular ⊤ (m t) φ) (greenCov (U t) φ φ) := by
  -- For each parameter choose the shifted Gaussian field on the good set and a point mass elsewhere.
  have hex : ∀ t, ∃ μ : Measure PlaneField, IsProbabilityMeasure μ ∧
      (t ∈ G → ∀ φ : PlaneTest,
        ∫ h, cis (h φ) ∂μ = charGaussian (regular ⊤ (m t) φ) (greenCov (U t) φ φ)) ∧
      (t ∉ G → μ = Measure.dirac 0) := by
    intro t
    by_cases ht : t ∈ G
    · obtain ⟨⟨hU, hA⟩, -⟩ := hd t ht
      have hp : points (⟨U t, hU⟩ : Window) = U t := rfl
      obtain ⟨μ, hμ, hc⟩ := Piece.shifted_law hA (regular ⊤ (m t))
      rw [hp] at hc
      exact ⟨μ, hμ, fun _ => hc, fun h => absurd ht h⟩
    · exact ⟨Measure.dirac 0, inferInstance, fun h => absurd h ht, fun _ => rfl⟩
  choose μ hμP hμc hμo using hex
  have : ∀ t, IsProbabilityMeasure (μ t) := hμP
  -- On the good set the covariance is that of a Gaussian field.
  have hcov : ∀ t ∈ G,
      (∀ (I : Finset PlaneTest) (u : I → ℝ),
        Piece.gc (U t) (∑ i, u i • (i : PlaneTest)) (∑ i, u i • (i : PlaneTest)) =
          ∑ i, ∑ j, u i * u j * Piece.pol (Piece.gc (U t)) i j) ∧
      (∀ a b : PlaneTest, Piece.pol (Piece.gc (U t)) a b = Piece.pol (Piece.gc (U t)) b a) ∧
      (∀ a : PlaneTest, 0 ≤ Piece.gc (U t) a a) := by
    intro t ht
    obtain ⟨⟨hU, hA⟩, -⟩ := hd t ht
    have hp : points (⟨U t, hU⟩ : Window) = U t := rfl
    have h := Piece.cov_facts hA
    rw [hp] at h
    exact h
  have hv' : ∀ φ : PlaneTest, Measurable fun t => Piece.gc (U t) φ φ := hv
  have hμc' : ∀ t ∈ G, ∀ φ : PlaneTest,
      ∫ h, cis (h φ) ∂μ t = charGaussian (regular ⊤ (m t) φ) (Piece.gc (U t) φ φ) := hμc
  have hmeas : Measurable μ :=
    Piece.measurable_family μ G hG (fun t => regular ⊤ (m t)) hm (fun t => Piece.gc (U t)) hv'
      (fun t ht => (hcov t ht).1) (fun t ht => (hcov t ht).2.1) (fun t ht => (hcov t ht).2.2) hμc' hμo
  exact ⟨⟨μ, hmeas⟩, ⟨fun t => hμP t⟩, fun t ht φ => hμc t ht φ⟩

end IGBlueprint.E3

