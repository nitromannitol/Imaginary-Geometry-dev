import IGBlueprint.Lib.N2_2Kern
import IGBlueprint.Lib.N2_2Mix
import IGBlueprint.Lib.N2_2Law
import InteractingSLE.Spec.Exist.StagedLaw3Main

/-!
# Node 2.2, item 6: the coordinates of the reference field `M_∞ + noise(G_∞)`

On `Ω × ℝ^ℕ` with law `P ⊗ gam`, the reference field has, on the generating test `g_j`, the value
`Y_j = −I_∞(g_j) + Z_j` where `I_∞` is the limit of the predictable sums over all times and
`Z = chol(G_∞) ξ` is the Gaussian noise with the remaining covariance `G_∞` on the generating tests.
Its coordinates `ycoord p c = Σ_j c_j Y_j(p)` (`c` an integer combination of generating tests) have
the finite characteristic functions of a zero-boundary GFF (`integral_cexp_ycoord`): the noise
integrates to `e^{-G_∞/2}` (`N2_2Mix.setIntegral_mix`), and `e^{-i I_∞ − G_∞/2}` integrates to
`e^{-G_ℍ/2}` (`integral_kexp_eq`). Hence the coordinate law is the GFF coordinate law
(`map_ycoord_eq`), and almost surely the coordinates are those of a distribution
(`ae_ycoord_mem_range`).

Also: the limits are linear in the test (`ilimF_add`, `ilimF_smul`, `ilimF_sum`), and the mean of the
coupled field (`mean_ext`, `gff_coupling`, `integral_cexp_field`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-! ### Linearity of the limits -/

theorem memLp_predSum (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) (n : ℕ) :
    MemLp (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n) 2 P := by
  have : IsProbabilityMeasure P := hC.1
  exact (isSqMart_noiseC hC hτ).memLp_elemSum ((isIntegrand_coupling hC φ).adapted n)
    ((isIntegrand_coupling hC φ).abs_coef_le n)

theorem ilimF_add (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ ψ : HTest) :
    ilimF hC hτ (φ + ψ) =ᵐ[P] ilimF hC hτ φ + ilimF hC hτ ψ := by
  obtain ⟨h1, h1L, -⟩ := ilimF_spec hC hτ (φ + ψ)
  obtain ⟨h2, h2L, -⟩ := ilimF_spec hC hτ φ
  obtain ⟨h3, h3L, -⟩ := ilimF_spec hC hτ ψ
  refine ae_eq_of_tendsto_eLpNorm h1 (h2.add h3) (memLp_predSum hC hτ (φ + ψ)) h1L ?_
  have hsum := h2L.add h3L
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    (fun n => ?_)
  rw [predSum_integrand_add hC]
  have e : predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n +
      predSum (stoppedProcess (noiseC P B) τ) (integrand P X ψ) n -
        (ilimF hC hτ φ + ilimF hC hτ ψ) =
      (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n - ilimF hC hτ φ) +
        (predSum (stoppedProcess (noiseC P B) τ) (integrand P X ψ) n - ilimF hC hτ ψ) := by
    abel
  rw [e]
  exact eLpNorm_add_le ((memLp_predSum hC hτ φ n).sub h2).aestronglyMeasurable
    ((memLp_predSum hC hτ ψ n).sub h3).aestronglyMeasurable one_le_two

theorem ilimF_smul (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (c : ℝ) (φ : HTest) :
    ilimF hC hτ (c • φ) =ᵐ[P] fun ω => c * ilimF hC hτ φ ω := by
  obtain ⟨h1, h1L, -⟩ := ilimF_spec hC hτ (c • φ)
  obtain ⟨h2, h2L, -⟩ := ilimF_spec hC hτ φ
  refine ae_eq_of_tendsto_eLpNorm h1 (h2.const_mul c) (memLp_predSum hC hτ (c • φ)) h1L ?_
  have e : ∀ n, predSum (stoppedProcess (noiseC P B) τ) (integrand P X (c • φ)) n -
      (fun ω => c * ilimF hC hτ φ ω) =
      c • (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n - ilimF hC hτ φ) := by
    intro n
    rw [predSum_integrand_smul]
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [e, eLpNorm_const_smul]
  have := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) h2L (Or.inr enorm_ne_top)
  rwa [mul_zero] at this

theorem ilimF_zero (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) : ilimF hC hτ 0 =ᵐ[P] 0 := by
  have h0 := ilimF_smul hC hτ 0 0
  rw [zero_smul] at h0
  filter_upwards [h0] with ω hω
  rw [hω, zero_mul, Pi.zero_apply]

theorem ilimF_sum (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) {ι : Type*} (s : Finset ι) (a : ι → ℝ) (g : ι → HTest) :
    ilimF hC hτ (∑ i ∈ s, a i • g i) =ᵐ[P] fun ω => ∑ i ∈ s, a i * ilimF hC hτ (g i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ilimF_zero hC hτ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ilimF_add hC hτ (a i • g i) (∑ j ∈ s, a j • g j), ilimF_smul hC hτ (a i) (g i),
      ih] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert hi]

/-! ### The mean of the coupled field -/

theorem mean_ext (w : Word) (q : ℝ) :
    IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR w.xL w.xR)
      (forceJumpSet w.xL w.xR) (w.mean q) :=
  Classical.epsilon_spec (p := IsBoundedHarmonicExtension (w.heights q) w.marks)
    ⟨_, Impl.isBoundedHarmonicExtension_forceExt q (Ito.weightWord w.ρL w.ρR) w.xL w.xR⟩

theorem continuousOn_mean (w : Word) (q : ℝ) : ContinuousOn (w.mean q) QuantumZipper.H :=
  fun z hz => ((mean_ext w q).1 z hz).1.continuousAt.continuousWithinAt

theorem gff_coupling (hC : SignedCoupling q w P F X B h) :
    LQGMetric.IsZBGFFProcess hWin (fun φ ω => h ω φ - ∫ z, w.mean q z * φ z) P :=
  hC.2.1.2.2.1 _ (mean_ext w q)

/-- The mean as a distribution. -/
def meanD (w : Word) (q : ℝ) : HField :=
  SupercriticalConformalCovariance.GM24.smoothDist hWin (w.mean q)

theorem meanD_apply (w : Word) (q : ℝ) (φ : HTest) :
    meanD w q φ = ∫ z, w.mean q z * φ z :=
  Coupling.smoothDist_apply_eq (continuousOn_mean w q) φ

theorem integral_cexp_field (hC : SignedCoupling q w P F X B h) (ψ : HTest) :
    ∫ ω, Complex.exp (Complex.I * ((h ω ψ - meanD w q ψ : ℝ) : ℂ)) ∂P =
      charGaussian 0 (greenCov (points hWin) ψ ψ) := by
  have : IsProbabilityMeasure P := hC.1
  have h1 := Exist.StagedLaw.integral_cexp_of_isZBGFFProcess (gff_coupling hC) ψ
  have e : ∀ ω, Complex.exp (Complex.I * ((h ω ψ - meanD w q ψ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (h ω ψ : ℂ)) *
        Complex.exp (-(Complex.I * ((∫ z, w.mean q z * ψ z : ℝ) : ℂ))) := fun ω => by
    rw [← Complex.exp_add, meanD_apply]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [integral_mul_const, h1, ← Complex.exp_add, charGaussian]
  congr 1
  simp only [points]
  push_cast
  ring

/-! ### The reference coordinates -/

/-- The infinite time. -/
def topT : Ω → ℝ≥0∞ := fun _ => ⊤

theorem isStoppingTime_top : IsStoppingTime (filt F P) (topT : Ω → ℝ≥0∞) := by
  intro i
  convert @MeasurableSet.empty Ω (filt F P i)
  ext ω
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact fun h => absurd h (not_le.2 (WithTop.coe_lt_top i))

/-- A measurable version of the limit over all times. -/
def Iinf (hC : SignedCoupling q w P F X B h) (φ : HTest) : Ω → ℝ :=
  (ilimF_spec hC isStoppingTime_top φ).1.1.mk _

theorem measurable_Iinf (hC : SignedCoupling q w P F X B h) (φ : HTest) :
    Measurable (Iinf hC φ) :=
  (ilimF_spec hC isStoppingTime_top φ).1.1.stronglyMeasurable_mk.measurable

theorem Iinf_ae_eq (hC : SignedCoupling q w P F X B h) (φ : HTest) :
    ilimF hC isStoppingTime_top φ =ᵐ[P] Iinf hC φ :=
  (ilimF_spec hC isStoppingTime_top φ).1.1.ae_eq_mk

theorem tendsto_Iinf (hC : SignedCoupling q w P F X B h) (φ : HTest) :
    TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) topT) (integrand P X φ)) atTop
      (Iinf hC φ) :=
  (ilimF_spec hC isStoppingTime_top φ).2.2.congr_right (Iinf_ae_eq hC φ)

/-- The remaining covariance over all times, on the generating tests. -/
def Qinf (P : Measure Ω) (X : Ω → Stage) : Ω → ℕ → ℕ → ℝ := fun ω => vcovKer P X topT ω

theorem measurable_Qinf (hC : SignedCoupling q w P F X B h) (n k : ℕ) :
    Measurable fun ω => Qinf P X ω n k :=
  measurable_vcovKer hC measurable_const n k

theorem psd_Qinf (hC : SignedCoupling q w P F X B h) (ω : Ω) (S : Finset ℕ) :
    LQGDimension.PSDOn S (Qinf P X ω) :=
  psdOn_vcovKer hC topT ω S

/-- The index of a generating test. -/
def pairN (j : ℕ × ℕ) : ℕ := Nat.pair j.1 j.2

theorem unpair_pairN (j : ℕ × ℕ) : Nat.unpair (pairN j) = j := Nat.unpair_pair j.1 j.2

theorem gen_pairN (j : ℕ × ℕ) : gen (pairN j) = LQGMetric.distGen hWin j := by
  rw [gen, unpair_pairN]

/-- The reference value on the generating test `g_j`. -/
def yval (hC : SignedCoupling q w P F X B h) (p : Ω × (ℕ → ℝ)) (j : ℕ × ℕ) : ℝ :=
  -Iinf hC (LQGMetric.distGen hWin j) p.1 + N2_2Mix.zfield (Qinf P X) p (pairN j)

/-- The reference coordinates. -/
def ycoord (hC : SignedCoupling q w P F X B h) (p : Ω × (ℕ → ℝ)) (c : LQGMetric.CoordJ) : ℝ :=
  c.sum fun j k => (k : ℝ) * yval hC p j

theorem measurable_yval (hC : SignedCoupling q w P F X B h) (j : ℕ × ℕ) :
    Measurable fun p : Ω × (ℕ → ℝ) => yval hC p j :=
  ((measurable_Iinf hC _).comp measurable_fst).neg.add
    (N2_2Mix.measurable_zfield (measurable_Qinf hC) _)

theorem measurable_ycoord (hC : SignedCoupling q w P F X B h) :
    Measurable (ycoord hC) := by
  refine measurable_pi_iff.2 fun c => ?_
  simp only [ycoord, Finsupp.sum]
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_yval hC j)

theorem ycoord_eq_sum (hC : SignedCoupling q w P F X B h) (p : Ω × (ℕ → ℝ))
    {c : LQGMetric.CoordJ} {S : Finset (ℕ × ℕ)} (hS : c.support ⊆ S) :
    ycoord hC p c = ∑ j ∈ S, (c j : ℝ) * yval hC p j :=
  Finsupp.sum_of_support_subset c hS _ fun j _ => by simp

/-- An integer combination of generating tests, as a real combination. -/
theorem comb_eq_sum {c : LQGMetric.CoordJ} {S : Finset (ℕ × ℕ)} (hS : c.support ⊆ S) :
    LQGMetric.comb hWin c = ∑ j ∈ S, (c j : ℝ) • LQGMetric.distGen hWin j := by
  rw [LQGMetric.comb, Finsupp.liftAddHom_apply, Finsupp.sum_of_support_subset c hS _
    (fun j _ => by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Int.cast_smul_eq_zsmul]

/-- Reindexing a sum over generating tests by their indices. -/
theorem sum_reindex (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ n ∈ range (S.sup pairN + 1),
        (if Nat.unpair n ∈ S then a (Nat.unpair n) else 0) * f n =
      ∑ j ∈ S, a j * f (pairN j) := by
  classical
  have hinj : Set.InjOn pairN S := fun j _ j' _ e => by
    rw [← unpair_pairN j, ← unpair_pairN j', e]
  have hsub : S.image pairN ⊆ range (S.sup pairN + 1) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hj))
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [unpair_pairN, if_pos hj]
  · intro n _ hn
    have : Nat.unpair n ∉ S := fun h' => hn (Finset.mem_image.2 ⟨_, h', by
      simp [pairN, Nat.pair_unpair]⟩)
    rw [if_neg this, zero_mul]

/-- The test function of a finite combination of coordinates. -/
def psiJ (J : Finset LQGMetric.CoordJ) (u : LQGMetric.CoordJ → ℝ) : HTest :=
  ∑ c ∈ J, u c • LQGMetric.comb hWin c

/-- **The finite characteristic functions of the reference coordinates.** -/
theorem integral_cexp_ycoord (hC : SignedCoupling q w P F X B h) (J : Finset LQGMetric.CoordJ)
    (u : LQGMetric.CoordJ → ℝ) :
    ∫ p, Complex.exp (Complex.I * ((∑ c ∈ J, u c * ycoord hC p c : ℝ) : ℂ)) ∂(P.prod N2_2Noise.gam) =
      charGaussian 0 (greenCov (points hWin) (psiJ J u) (psiJ J u)) := by
  classical
  have : IsProbabilityMeasure P := hC.1
  set S : Finset (ℕ × ℕ) := J.biUnion fun c => c.support with hSdef
  have hS : ∀ c ∈ J, c.support ⊆ S := fun c hc => Finset.subset_biUnion_of_mem _ hc
  set a : ℕ × ℕ → ℝ := fun j => ∑ c ∈ J, u c * (c j : ℝ) with ha
  set g : ℕ × ℕ → HTest := fun j => LQGMetric.distGen hWin j with hg
  set ψ : HTest := ∑ j ∈ S, a j • g j with hψ
  -- the test function
  have hψJ : psiJ J u = ψ := by
    rw [hψ, psiJ]
    simp_rw [ha, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [comb_eq_sum (hS c hc), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  rw [hψJ]
  -- the coordinates as a combination over `S`
  set N : ℕ := S.sup pairN with hN
  set v : ℕ → ℝ := fun n => if Nat.unpair n ∈ S then a (Nat.unpair n) else 0 with hv
  set A : Ω → ℝ := fun ω => ∑ j ∈ S, a j * Iinf hC (g j) ω with hA
  have hlin : ∀ p : Ω × (ℕ → ℝ), ∑ c ∈ J, u c * ycoord hC p c =
      -A p.1 + ∑ n ∈ range (N + 1), v n * N2_2Mix.zfield (Qinf P X) p n := by
    intro p
    have h1 : ∑ c ∈ J, u c * ycoord hC p c = ∑ j ∈ S, a j * yval hC p j := by
      rw [Finset.sum_congr rfl fun c hc => by rw [ycoord_eq_sum hC p (hS c hc)]]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [h1, hv, hN, sum_reindex S a]
    simp only [yval, hA, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, hg]
  simp_rw [hlin]
  -- integrate the noise
  have hF : Integrable (fun ω => Complex.exp (Complex.I * ((-A ω : ℝ) : ℂ))) P := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · have hAm : Measurable A := Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (measurable_Iinf hC _)
      exact (Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp hAm.neg))).aestronglyMeasurable
    · rw [N2_2Mix.norm_cexp_I_mul]
  have hmix := N2_2Mix.setIntegral_mix (measurable_Qinf hC) (psd_Qinf hC) MeasurableSet.univ hF v N
  rw [univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ] at hmix
  have e1 : ∀ p : Ω × (ℕ → ℝ), Complex.exp (Complex.I *
      ((-A p.1 + ∑ n ∈ range (N + 1), v n * N2_2Mix.zfield (Qinf P X) p n : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-A p.1 : ℝ) : ℂ)) * Complex.exp (Complex.I *
        ((∑ n ∈ range (N + 1), v n * N2_2Mix.zfield (Qinf P X) p n : ℝ) : ℂ)) := fun p => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e1]
  rw [hmix]
  -- the covariance and the integral
  have hQ : ∀ ω, ∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1), v m * v n * Qinf P X ω m n =
      vcov P X topT ψ ψ ω := by
    intro ω
    rw [hψ, vcov_sum_sum hC]
    have e2 : ∀ m, ∑ n ∈ range (N + 1), v m * v n * Qinf P X ω m n =
        v m * ∑ j ∈ S, a j * Qinf P X ω m (pairN j) := by
      intro m
      rw [← sum_reindex S a (fun n => Qinf P X ω m n), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hv]
      ring
    simp_rw [e2]
    rw [sum_reindex S a (fun m => ∑ j ∈ S, a j * Qinf P X ω m (pairN j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Qinf, vcovKer, gen_pairN, hg]
    ring
  have hAI : A =ᵐ[P] Iinf hC ψ := by
    have h1 := ilimF_sum hC isStoppingTime_top S a g
    have h2 : ∀ᵐ ω ∂P, ∀ j ∈ S, ilimF hC isStoppingTime_top (g j) ω = Iinf hC (g j) ω :=
      (Filter.eventually_all_finset S).2 fun j _ => Iinf_ae_eq hC (g j)
    filter_upwards [h1, h2, Iinf_ae_eq hC ψ] with ω h1 h2 h3
    rw [← h3, hψ, h1, hA]
    exact Finset.sum_congr rfl fun j hj => by rw [h2 j hj]
  have hk : ∀ᵐ ω ∂P, Complex.exp (Complex.I * ((-A ω : ℝ) : ℂ)) *
      Complex.exp (-((∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1), v m * v n * Qinf P X ω m n : ℝ) :
        ℂ) / 2) = kexp P X 0 topT (Iinf hC ψ) ψ ω := by
    filter_upwards [hAI] with ω hω
    rw [hQ, kexp, charGaussian, ← Complex.exp_add, hω]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae hk]
  exact integral_kexp_eq hC isStoppingTime_top ψ (tendsto_Iinf hC ψ) 0

/-- The coordinates of the centred coupled field. -/
def hcoord (w : Word) (q : ℝ) (h : Ω → HField) (ω : Ω) : LQGMetric.CoordJ → ℝ :=
  LQGMetric.pairJ hWin (h ω - meanD w q)

theorem measurable_hcoord (hC : SignedCoupling q w P F X B h) : Measurable (hcoord w q h) :=
  (LQGMetric.measurable_pairJ hWin).comp
    ((Coupling.measurable_sub_distOnConst _).comp hC.2.1.2.1)

theorem integral_cexp_hcoord (hC : SignedCoupling q w P F X B h) (J : Finset LQGMetric.CoordJ)
    (u : LQGMetric.CoordJ → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ c ∈ J, u c * hcoord w q h ω c : ℝ) : ℂ)) ∂P =
      charGaussian 0 (greenCov (points hWin) (psiJ J u) (psiJ J u)) := by
  rw [← integral_cexp_field hC]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [hcoord, LQGMetric.pairJ, psiJ]
  congr 3
  rw [← ContinuousLinearMap.sub_apply, map_sum]
  simp only [map_smul, smul_eq_mul]

end IGBlueprint.Lib.N2_2Integrand
