import IGBlueprint.Lib.N2_2Ref

/-!
# Node 2.2, item 6: the reference field and its kernel on generated tests

The reference coordinates have the coordinate law of the centred GFF (`map_ycoord_eq`), so almost
surely they are the coordinates of a distribution (`ae_ycoord_mem_range`). The reference field is
`href p = m + pairJ⁻¹(ycoord p)` (`href`); almost surely its value on a real combination
`ψ = Σ a_j g_j` of generating tests is `m(ψ) + Σ a_j Y_j` (`ae_href_gen`). On events `A₀ × ℝ^ℕ`,
`A₀` known at a stopping time `τ`, the integral of `e^{i href(ψ)}` is that of the Gaussian kernel
with mean `m(ψ) − I_τ(ψ)` and variance `G_τ(ψ, ψ)` (`setIntegral_href_gen`).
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

theorem map_ycoord_eq (hC : SignedCoupling q w P F X B h) :
    (P.prod N2_2Noise.gam).map (ycoord hC) = P.map (hcoord w q h) := by
  have : IsProbabilityMeasure P := hC.1
  exact N2_2Law.map_eq_of_cf (measurable_ycoord hC) (measurable_hcoord hC) fun J u => by
    rw [integral_cexp_ycoord hC, integral_cexp_hcoord hC]

theorem ae_ycoord_mem_range (hC : SignedCoupling q w P F X B h) :
    ∀ᵐ p ∂(P.prod N2_2Noise.gam), ycoord hC p ∈ range (LQGMetric.pairJ hWin) := by
  have hm := LQGMetric.measurableSet_range_pairJ hWin
  have h1 : ∀ᵐ x ∂(P.map (hcoord w q h)), x ∈ range (LQGMetric.pairJ hWin) :=
    (ae_map_iff (measurable_hcoord hC).aemeasurable hm).2
      (Eventually.of_forall fun ω => ⟨_, rfl⟩)
  rw [← map_ycoord_eq hC] at h1
  exact (ae_map_iff (measurable_ycoord hC).aemeasurable hm).1 h1

/-- **The reference field.** -/
def href (hC : SignedCoupling q w P F X B h) (p : Ω × (ℕ → ℝ)) : HField :=
  LQGMetric.pairJInv hWin (ycoord hC p) + meanD w q

theorem measurable_href (hC : SignedCoupling q w P F X B h) : Measurable (href hC) :=
  (Coupling.measurable_add_distOnConst _).comp
    ((LQGMetric.measurable_pairJInv hWin).comp (measurable_ycoord hC))

theorem ycoord_single (hC : SignedCoupling q w P F X B h) (p : Ω × (ℕ → ℝ)) (j : ℕ × ℕ) :
    ycoord hC p (Finsupp.single j 1) = yval hC p j := by
  simp [ycoord, Finsupp.sum_single_index]

/-- **Values on real combinations of generating tests.** -/
theorem ae_href_gen (hC : SignedCoupling q w P F X B h) :
    ∀ᵐ p ∂(P.prod N2_2Noise.gam), ∀ (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ),
      href hC p (∑ j ∈ S, a j • LQGMetric.distGen hWin j) =
        meanD w q (∑ j ∈ S, a j • LQGMetric.distGen hWin j) + ∑ j ∈ S, a j * yval hC p j := by
  filter_upwards [ae_ycoord_mem_range hC] with p hp S a
  obtain ⟨T, hT⟩ := hp
  have hinv : LQGMetric.pairJInv hWin (ycoord hC p) = T := by
    rw [← hT]; exact LQGMetric.pairJInv_pairJ hWin T
  have hj : ∀ j, LQGMetric.pairJInv hWin (ycoord hC p) (LQGMetric.distGen hWin j) = yval hC p j := by
    intro j
    rw [hinv, ← LQGMetric.comb_single, ← ycoord_single hC p j, ← hT]
    rfl
  simp only [href, ContinuousLinearMap.add_apply, map_sum, map_smul, smul_eq_mul, hj]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [add_comm]

/-- The real combination of generating tests. -/
def genT (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) : HTest := ∑ j ∈ S, a j • LQGMetric.distGen hWin j

/-- **The noise integrated over events of the sample.** -/
theorem setIntegral_cexp_yval (hC : SignedCoupling q w P F X B h) (S : Finset (ℕ × ℕ))
    (a : ℕ × ℕ → ℝ) {A₀ : Set Ω} (hA₀ : MeasurableSet A₀) :
    ∫ p in A₀ ×ˢ univ, Complex.exp (Complex.I * ((∑ j ∈ S, a j * yval hC p j : ℝ) : ℂ))
        ∂(P.prod N2_2Noise.gam) =
      ∫ ω in A₀, kexp P X 0 topT (Iinf hC (genT S a)) (genT S a) ω ∂P := by
  classical
  have : IsProbabilityMeasure P := hC.1
  set g : ℕ × ℕ → HTest := fun j => LQGMetric.distGen hWin j with hg
  set ψ : HTest := genT S a with hψ
  set N : ℕ := S.sup pairN with hN
  set v : ℕ → ℝ := fun n => if Nat.unpair n ∈ S then a (Nat.unpair n) else 0 with hv
  set A : Ω → ℝ := fun ω => ∑ j ∈ S, a j * Iinf hC (g j) ω with hA
  have hlin : ∀ p : Ω × (ℕ → ℝ), ∑ j ∈ S, a j * yval hC p j =
      -A p.1 + ∑ n ∈ range (N + 1), v n * N2_2Mix.zfield (Qinf P X) p n := by
    intro p
    rw [hv, hN, sum_reindex S a]
    simp only [yval, hA, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, hg]
  simp_rw [hlin]
  have hF : Integrable (fun ω => Complex.exp (Complex.I * ((-A ω : ℝ) : ℂ))) P := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · have hAm : Measurable A := Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (measurable_Iinf hC _)
      exact (Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp hAm.neg))).aestronglyMeasurable
    · rw [N2_2Mix.norm_cexp_I_mul]
  have hmix := N2_2Mix.setIntegral_mix (measurable_Qinf hC) (psd_Qinf hC) hA₀ hF v N
  have e1 : ∀ p : Ω × (ℕ → ℝ), Complex.exp (Complex.I *
      ((-A p.1 + ∑ n ∈ range (N + 1), v n * N2_2Mix.zfield (Qinf P X) p n : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-A p.1 : ℝ) : ℂ)) * Complex.exp (Complex.I *
        ((∑ n ∈ range (N + 1), v n * N2_2Mix.zfield (Qinf P X) p n : ℝ) : ℂ)) := fun p => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e1]
  rw [hmix]
  have hQ : ∀ ω, ∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1), v m * v n * Qinf P X ω m n =
      vcov P X topT ψ ψ ω := by
    intro ω
    rw [hψ, genT, vcov_sum_sum hC]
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
    simp only [Qinf, vcovKer, gen_pairN]
    ring
  have hAI : A =ᵐ[P] Iinf hC ψ := by
    have h1 := ilimF_sum hC isStoppingTime_top S a g
    have h2 : ∀ᵐ ω ∂P, ∀ j ∈ S, ilimF hC isStoppingTime_top (g j) ω = Iinf hC (g j) ω :=
      (Filter.eventually_all_finset S).2 fun j _ => Iinf_ae_eq hC (g j)
    filter_upwards [h1, h2, Iinf_ae_eq hC ψ] with ω h1 h2 h3
    rw [← h3, hψ, genT, h1, hA]
    exact Finset.sum_congr rfl fun j hj => by rw [h2 j hj]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hAI] with ω hω
  rw [hQ, kexp, charGaussian, ← Complex.exp_add, hω]
  congr 1
  push_cast
  ring

theorem kexp_add_mean (a : ℝ) (τ : Ω → ℝ≥0∞) (I : Ω → ℝ) (φ : HTest) (ω : Ω) :
    kexp P X a τ I φ ω = Complex.exp (Complex.I * (a : ℂ)) * kexp P X 0 τ I φ ω := by
  rw [kexp, kexp, charGaussian, charGaussian, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The reference kernel on generated tests.** -/
theorem setIntegral_href_gen (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) {A₀ : Set Ω} (hA₀ : MeasurableSet[hτ.measurableSpace] A₀)
    (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) :
    ∫ p in A₀ ×ˢ univ, Complex.exp (Complex.I * (href hC p (genT S a) : ℂ)) ∂(P.prod N2_2Noise.gam) =
      ∫ ω in A₀, kexp P X (meanD w q (genT S a)) τ (ilimF hC hτ (genT S a)) (genT S a) ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  have hA₀m : MeasurableSet A₀ := hτ.measurableSpace_le _ hA₀
  have hae : ∀ᵐ p ∂(P.prod N2_2Noise.gam).restrict (A₀ ×ˢ univ),
      Complex.exp (Complex.I * (href hC p (genT S a) : ℂ)) =
        Complex.exp (Complex.I * (meanD w q (genT S a) : ℂ)) *
          Complex.exp (Complex.I * ((∑ j ∈ S, a j * yval hC p j : ℝ) : ℂ)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_href_gen hC] with p hp
    rw [genT, hp S a, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae hae, integral_const_mul, setIntegral_cexp_yval hC S a hA₀m,
    ← integral_const_mul]
  simp_rw [← kexp_add_mean]
  exact setIntegral_kexp_eq hC hτ isStoppingTime_top (fun _ => le_top) _
    (ilimF_spec hC hτ _).2.2 (tendsto_Iinf hC _) hA₀ _

end IGBlueprint.Lib.N2_2Integrand
