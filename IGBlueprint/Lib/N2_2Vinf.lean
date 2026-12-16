import IGBlueprint.Lib.N2_2Lin
import IGBlueprint.Lib.N2_2Exp3
import IGBlueprint.Lib.N2_2Noise
import InteractingSLE.Spec.Sec7.LocalExtDCov

/-!
# Node 2.2, item 5: the remaining Green form `G_σ = G_ℍ − ∫₀^σ P ⊗ P`

For the signed coupling, a random time `σ` and tests `φ, ψ`,
`vcov P X σ φ ψ ω = G_ℍ(φ, ψ) − ∫_{(0,σ)} (∫ φ P_u)(∫ ψ P_u) du`. It is bilinear and symmetric in
the tests (`vcov_add_left`, `vcov_smul_left`, `vcov_comm`), nonnegative on the diagonal
(`vcov_self_nonneg`, from the Green bound), and measurable in the sample (`measurable_vcov`). At the
lifetime it is the covariance `G_∞ = lim G_t` of the printed proof; on the countable generating tests
it is a positive semidefinite kernel (`psdOn_vcovKer`), the input of the Gaussian regressions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The time integrand is jointly measurable in time and sample. -/
theorem measurable_integrand_uncurry (hC : SignedCoupling q w P F X B h) (φ : HTest) :
    Measurable fun p : ℝ × Ω => integrand P X φ p.2 p.1 := by
  have hGc := contOn_goodSet hC
  have hW := adaptedBefore_drv hC
  have hG := measurableSet_goodSet hC
  have hφm : Measurable (φ : ℂ → ℝ) := φ.continuous.measurable
  -- the clamped versions
  have hk : ∀ k : ℕ, Measurable fun p : ℝ × Ω =>
      -∫ z, φ z * pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0) p.1 (z, p.2) := by
    intro k
    have hF := measurable_pkW_clamp hGc hW hG (k : ℝ≥0)
    have hF' : Measurable fun q : ℝ × (ℂ × Ω) => pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0)
        q.1 q.2 :=
      hF.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (prod_mono_right _ ((filt F P).le _)))) le_rfl
    have hJ : Measurable fun q : (ℝ × Ω) × ℂ =>
        φ q.2 * pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0) q.1.1 (q.2, q.1.2) := by
      refine (hφm.comp measurable_snd).mul (Measurable.comp
        (g := fun q : ℝ × (ℂ × Ω) => pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0) q.1 q.2)
        (f := fun q : (ℝ × Ω) × ℂ => (q.1.1, (q.2, q.1.2))) hF' ?_)
      exact (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact (hJ.stronglyMeasurable.integral_prod_right').measurable.neg
  refine measurable_of_tendsto_metrizable hk (tendsto_pi_nhds.2 fun p => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈p.1⌉₊] with k hk
  have hpk : p.1 ≤ ((k : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_natCast]
    exact (Nat.le_ceil p.1).trans (by exact_mod_cast hk)
  simp only [integrand, testPk, pkClamp, min_eq_left hpk]

/-- **The remaining Green form before `σ`.** -/
def vcov (P : Measure Ω) (X : Ω → Stage) (σ : Ω → ℝ≥0∞) (φ ψ : HTest) (ω : Ω) : ℝ :=
  greenCov (points hWin) φ ψ -
    ∫ u in below σ ω ∩ Ioi 0, integrand P X φ ω u * integrand P X ψ ω u

theorem isOpen_points : IsOpen (points hWin) := hWin.isOpen

theorem points_subset : points hWin ⊆ QuantumZipper.H := fun _ h => h

theorem greenCov_comm (φ ψ : HTest) :
    greenCov (points hWin) φ ψ = greenCov (points hWin) ψ φ :=
  InteractingSLE.LocalExt.zeroGFFTestCov_comm isOpen_points points_subset φ ψ

theorem greenCov_add_left (φ φ' ψ : HTest) :
    greenCov (points hWin) ⇑(φ + φ') ψ = greenCov (points hWin) φ ψ + greenCov (points hWin) φ' ψ :=
  InteractingSLE.LocalExt.zeroGFFTestCov_add_left isOpen_points points_subset ψ φ φ'

theorem greenCov_smul_left (c : ℝ) (φ ψ : HTest) :
    greenCov (points hWin) ⇑(c • φ) ψ = c * greenCov (points hWin) φ ψ :=
  InteractingSLE.LocalExt.zeroGFFTestCov_smul_left isOpen_points points_subset c ψ φ

theorem integrableOn_mul (hC : SignedCoupling q w P F X B h) (φ ψ : HTest) (ω : Ω)
    (S : Set ℝ) (hS : S ⊆ Ioi 0) :
    IntegrableOn (fun u => integrand P X φ ω u * integrand P X ψ ω u) S := by
  have h1 := (isIntegrand_coupling hC φ).memLp ω
  have h2 := (isIntegrand_coupling hC ψ).memLp ω
  exact IntegrableOn.mono_set (h1.integrable_mul h2) hS

theorem vcov_add_left (hC : SignedCoupling q w P F X B h) (σ : Ω → ℝ≥0∞) (φ φ' ψ : HTest)
    (ω : Ω) : vcov P X σ (φ + φ') ψ ω = vcov P X σ φ ψ ω + vcov P X σ φ' ψ ω := by
  have hS : below σ ω ∩ Ioi 0 ⊆ Ioi 0 := inter_subset_right
  have hae : ∀ᵐ u ∂(volume.restrict (below σ ω ∩ Ioi 0)),
      integrand P X (φ + φ') ω u * integrand P X ψ ω u =
        integrand P X φ ω u * integrand P X ψ ω u + integrand P X φ' ω u * integrand P X ψ ω u := by
    have := ae_integrand_add hC φ φ' ω
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS this] with u hu
    rw [hu]; ring
  unfold vcov
  rw [integral_congr_ae hae, integral_add (integrableOn_mul hC φ ψ ω _ hS)
    (integrableOn_mul hC φ' ψ ω _ hS),
    greenCov_add_left]
  ring

theorem vcov_smul_left (σ : Ω → ℝ≥0∞) (c : ℝ) (φ ψ : HTest) (ω : Ω) :
    vcov P X σ (c • φ) ψ ω = c * vcov P X σ φ ψ ω := by
  unfold vcov
  simp_rw [integrand_smul c φ ω, mul_assoc]
  rw [integral_const_mul, greenCov_smul_left]
  ring

theorem vcov_comm (σ : Ω → ℝ≥0∞) (φ ψ : HTest) (ω : Ω) :
    vcov P X σ φ ψ ω = vcov P X σ ψ φ ω := by
  unfold vcov
  rw [greenCov_comm]
  simp_rw [mul_comm (integrand P X φ ω _)]

theorem vcov_add_right (hC : SignedCoupling q w P F X B h) (σ : Ω → ℝ≥0∞) (φ ψ ψ' : HTest)
    (ω : Ω) : vcov P X σ φ (ψ + ψ') ω = vcov P X σ φ ψ ω + vcov P X σ φ ψ' ω := by
  rw [vcov_comm, vcov_add_left hC, vcov_comm σ ψ, vcov_comm σ ψ']

theorem vcov_smul_right (σ : Ω → ℝ≥0∞) (c : ℝ) (φ ψ : HTest) (ω : Ω) :
    vcov P X σ φ (c • ψ) ω = c * vcov P X σ φ ψ ω := by
  rw [vcov_comm, vcov_smul_left, vcov_comm]

theorem vcov_self_eq (σ : Ω → ℝ≥0∞) (φ : HTest) (ω : Ω) :
    vcov P X σ φ φ ω = greenCov (points hWin) φ φ - N2_2Ito.Qf (integrand P X φ) σ ω := by
  unfold vcov N2_2Ito.Qf
  simp_rw [sq]

theorem Qf_le (hC : SignedCoupling q w P F X B h) (σ : Ω → ℝ≥0∞) (φ : HTest) (ω : Ω) :
    N2_2Ito.Qf (integrand P X φ) σ ω ≤ greenCov (points hWin) φ φ := by
  have hg := isIntegrand_coupling hC φ
  refine le_trans ?_ (hg.bound ω)
  refine setIntegral_mono_set (hg.memLp ω).integrable_sq (Eventually.of_forall fun u => sq_nonneg _)
    (Eventually.of_forall inter_subset_right)

theorem vcov_self_nonneg (hC : SignedCoupling q w P F X B h) (σ : Ω → ℝ≥0∞) (φ : HTest)
    (ω : Ω) : 0 ≤ vcov P X σ φ φ ω := by
  rw [vcov_self_eq]
  linarith [Qf_le hC σ φ ω]

theorem measurable_vcov (hC : SignedCoupling q w P F X B h) {σ : Ω → ℝ≥0∞} (hσ : Measurable σ)
    (φ ψ : HTest) : Measurable (vcov P X σ φ ψ) := by
  have hφ := measurable_integrand_uncurry hC φ
  have hψ := measurable_integrand_uncurry hC ψ
  have hS : MeasurableSet {p : ℝ × Ω | p.1 ∈ below σ p.2 ∩ Ioi 0} :=
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hσ.comp measurable_snd)).inter
      (measurableSet_lt measurable_const measurable_fst)
  have hJ : Measurable fun p : Ω × ℝ => {p : ℝ × Ω | p.1 ∈ below σ p.2 ∩ Ioi 0}.indicator
      (fun p => integrand P X φ p.2 p.1 * integrand P X ψ p.2 p.1) (p.2, p.1) :=
    ((hφ.mul hψ).indicator hS).comp (measurable_snd.prodMk measurable_fst)
  have e : (fun ω => ∫ u in below σ ω ∩ Ioi 0, integrand P X φ ω u * integrand P X ψ ω u) =
      fun ω => ∫ u, {p : ℝ × Ω | p.1 ∈ below σ p.2 ∩ Ioi 0}.indicator
        (fun p => integrand P X φ p.2 p.1 * integrand P X ψ p.2 p.1) (ω, u).swap := by
    funext ω
    rw [← integral_indicator ((measurableSet_below σ ω).inter measurableSet_Ioi)]
    rfl
  have hI : Measurable fun ω =>
      ∫ u in below σ ω ∩ Ioi 0, integrand P X φ ω u * integrand P X ψ ω u := by
    rw [e]
    exact (hJ.stronglyMeasurable.integral_prod_right').measurable
  exact measurable_const.sub hI

/-- Bilinear expansion over finite sums. -/
theorem vcov_sum_sum (hC : SignedCoupling q w P F X B h) (σ : Ω → ℝ≥0∞) {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (φ : ι → HTest) (ω : Ω) :
    vcov P X σ (∑ i ∈ s, a i • φ i) (∑ i ∈ s, a i • φ i) ω =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * vcov P X σ (φ i) (φ j) ω := by
  classical
  have hl : ∀ ψ : HTest, vcov P X σ (∑ i ∈ s, a i • φ i) ψ ω =
      ∑ i ∈ s, a i * vcov P X σ (φ i) ψ ω := by
    intro ψ
    induction s using Finset.induction_on with
    | empty =>
      have : vcov P X σ (0 : HTest) ψ ω = 0 := by
        have := vcov_smul_left (P := P) (X := X) σ 0 (0 : HTest) ψ ω
        simpa using this
      simpa using this
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, vcov_add_left hC, vcov_smul_left, ih, Finset.sum_insert hi]
  have hr : ∀ i, vcov P X σ (φ i) (∑ j ∈ s, a j • φ j) ω =
      ∑ j ∈ s, a j * vcov P X σ (φ i) (φ j) ω := by
    intro i
    rw [vcov_comm, hl]
    exact Finset.sum_congr rfl fun j _ => by rw [vcov_comm]
  rw [hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### The kernel on the generating tests -/

/-- The countable generating tests of the half-plane window. -/
def gen (n : ℕ) : HTest := LQGMetric.distGen hWin (Nat.unpair n)

/-- The remaining Green kernel on the generating tests. -/
def vcovKer (P : Measure Ω) (X : Ω → Stage) (σ : Ω → ℝ≥0∞) (ω : Ω) (n m : ℕ) : ℝ :=
  vcov P X σ (gen n) (gen m) ω

theorem psdOn_vcovKer (hC : SignedCoupling q w P F X B h) (σ : Ω → ℝ≥0∞) (ω : Ω)
    (S : Finset ℕ) : LQGDimension.PSDOn S (vcovKer P X σ ω) := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, vcovKer]
    exact vcov_comm σ _ _ ω
  · have e : dotProduct (star x) (Matrix.mulVec (Matrix.of (fun i j : S => vcovKer P X σ ω i j)) x) =
        vcov P X σ (∑ i : S, x i • gen i) (∑ i : S, x i • gen i) ω := by
      rw [vcov_sum_sum hC]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, vcovKer, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact vcov_self_nonneg hC σ _ ω

theorem measurable_vcovKer (hC : SignedCoupling q w P F X B h) {σ : Ω → ℝ≥0∞}
    (hσ : Measurable σ) (n m : ℕ) : Measurable fun ω => vcovKer P X σ ω n m :=
  measurable_vcov hC hσ _ _

end IGBlueprint.Lib.N2_2Integrand
