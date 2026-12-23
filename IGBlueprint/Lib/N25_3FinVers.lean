import IGBlueprint.Lib.N25_3FinCore
import IGBlueprint.Lib.N25_1FinProper
import IGBlueprint.Lib.N22_1FinCGB
import IGBlueprint.Lib.N21_2Unique
import SupercriticalConformalCovariance.Markov.GeneralFub
import SupercriticalConformalCovariance.Markov.GeneralExtLaw
import LQGMetric.Field.ExistGFF
import LQGMetric.Field.StandardBorelRange

/-!
# Node 25.3: a distribution-valued version of the field of the window

Real variables `D φ` that are linear in `φ`, and conditionally centred Gaussian given the random
window `A` with the Green variances of `A`, are the pairings of one random distribution
(`exists_fld`): the conditional law of countably many of them is that of the zero-boundary field of
the window, extended by zero, and that field is distribution valued.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  N25_1Fin N22_1Fin

/-- The zero-boundary field of an admissible window, extended by zero, on `U`. -/
theorem exists_zero_field {V : Window} (hV : ZBAdmissible V) (U : Window) :
    ∃ ν : Measure (Fld U), IsProbabilityMeasure ν ∧
      ∀ φ : Test U, ∫ g, cis (g φ) ∂ν = egau (greenCov (points V) φ φ) := by
  obtain ⟨Ω₀, _, P₀, w, hP₀, hw⟩ := GFFExist.exists_wholePlaneGFF
  obtain ⟨hz, hzm, hzae, -⟩ :=
    SupercriticalConformalCovariance.Markov.exists_dist_version_zbExt_general hw hV
  have hr : Measurable fun x => restrictTo U (hz x) := (measurable_restrictTo U).comp hzm
  refine ⟨P₀.map fun x => restrictTo U (hz x), inferInstance, fun φ => ?_⟩
  rw [integral_map hr.aemeasurable (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable]
  have hG : HasGaussianLaw (zbExt hw V (extC U φ)) P₀ :=
    (isGaussianProcess_zbExt_sumElim hw V).hasGaussianLaw_eval (Sum.inl (extC U φ))
  have h1 : ∫ x, cis (restrictTo U (hz x) φ) ∂P₀ = ∫ x, cis (zbExt hw V (extC U φ) x) ∂P₀ :=
    integral_congr_ae ((hzae (extC U φ)).mono fun x hx => congrArg cis hx)
  rw [h1, integral_cis_gauss hG (integral_zbExt hw V _), ← covariance_self hG.aemeasurable,
    SupercriticalConformalCovariance.Markov.covariance_zbExt_general hw hV]
  have e : ((extC U φ : TestC) : ℂ → ℝ) = φ := coe_extC φ
  rw [e]
  congr 1
  have h2 := InteractingSLE.GFF.zeroGFFTestCov_indicator V (extC U φ).continuous
    (extC U φ).hasCompactSupport (extC U φ).continuous (extC U φ).hasCompactSupport
  rw [e] at h2
  exact h2

/-- Characters of finitely many coordinates. -/
theorem continuous_char {I : Type} (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] (J : Finset I) :
    Continuous fun u : J → ℝ => ∫ y, cis (∑ j, u j * y j) ∂μ := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun u => ?_) (fun u => ae_of_all _ fun y =>
    (norm_cis1 _).le) (integrable_const _) (ae_of_all _ fun y => ?_)
  · exact (N25_1Fin.measurable_cis.comp (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_pi_apply _))).aestronglyMeasurable
  · exact N25_1Fin.continuous_cis.comp (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul continuous_const)

/-- Rational characters determine a law of a family. -/
theorem pi_ext {I : Type} {μ ν : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ (J : Finset I) (q : J → ℚ),
      ∫ y, cis (∑ j, (q j : ℝ) * y j) ∂μ = ∫ y, cis (∑ j, (q j : ℝ) * y j) ∂ν) : μ = ν := by
  have h' : ∀ (J : Finset I) (u : J → ℝ),
      ∫ y, cis (∑ j, u j * y j) ∂μ = ∫ y, cis (∑ j, u j * y j) ∂ν := fun J u => by
    have hd : DenseRange fun (q : J → ℚ) (j : J) => ((q j : ℚ) : ℝ) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    exact congrFun (Continuous.ext_on hd (continuous_char μ J) (continuous_char ν J)
      (by rintro _ ⟨q, rfl⟩; exact h J q)) u
  let c : (I → ℝ) → (I → ℝ) × AddCircle (1 : ℝ) := fun y => (y, 0)
  have hc : Measurable c := measurable_id.prodMk measurable_const
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have he : μ.map c = ν.map c := by
    refine N21_2.ext_of_restrict fun J => ?_
    apply N21_2.ext_of_chi
    intro u n
    have hj := N21_2.measurable_proj (T := (1 : ℝ)) J
    rw [Measure.map_map hj hc, Measure.map_map hj hc,
      integral_map (hj.comp hc).aemeasurable (N21_2.continuous_chiFun u n).aestronglyMeasurable,
      integral_map (hj.comp hc).aemeasurable (N21_2.continuous_chiFun u n).aestronglyMeasurable]
    have hk : ∀ y : I → ℝ, N21_2.chiFun u n ((N21_2.proj J ∘ c) y) = cis (∑ j, u j * y j) := by
      intro y
      simp only [N21_2.chiFun, N21_2.proj, c, Function.comp_apply]
      rw [show fourier n (0 : AddCircle (1 : ℝ)) = 1 by simp, mul_one]
      unfold cis
      rw [mul_comm]
    simp only [hk]
    exact h' J u
  ext S hS
  have := congrArg (fun m : Measure ((I → ℝ) × AddCircle (1 : ℝ)) => m (Prod.fst ⁻¹' S)) he
  simp only [Measure.map_apply hc (measurable_fst hS)] at this
  exact this

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Ω → Window}

omit [IsProbabilityMeasure P] in
theorem lin_sum {D : TestC → Ω → ℝ}
    (hlin : ∀ (c : ℝ) (φ ψ : TestC), ∀ᵐ x ∂P, D (c • φ + ψ) x = c * D φ x + D ψ x)
    {J : Type} (s : Finset J) (u : J → ℝ) (Φ : J → TestC) :
    ∀ᵐ x ∂P, D (∑ j ∈ s, u j • Φ j) x = ∑ j ∈ s, u j * D (Φ j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := hlin 1 0 0
    filter_upwards [h1] with x hx
    rw [Finset.sum_empty, Finset.sum_empty]
    simp only [smul_zero, add_zero, one_mul] at hx
    linarith
  | insert a s ha ih =>
    filter_upwards [ih, hlin (u a) (Φ a) (∑ j ∈ s, u j • Φ j)] with x h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h2, h1]

theorem measurable_char {I : Type} (J : Finset I) (u : J → ℝ) :
    Measurable fun y : I → ℝ => cis (∑ j : J, u j * y j) :=
  N25_1Fin.measurable_cis.comp (Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_pi_apply _))

/-- Characters of the conditional law of countably many variables. -/
theorem cond_char (hA : Measurable A) {D : TestC → Ω → ℝ} (hDm : ∀ φ, Measurable (D φ))
    (hCG : ∀ φ, CG P (observed A) (D φ) fun x => greenCov (points (A x)) φ φ)
    (hlin : ∀ (c : ℝ) (φ ψ : TestC), ∀ᵐ x ∂P, D (c • φ + ψ) x = c * D φ x + D ψ x)
    {I : Type} [Countable I] (Φ : I → TestC) {Y : Ω → I → ℝ} (hYD : ∀ x i, Y x i = D (Φ i) x) :
    ∀ᵐ x ∂P, ∀ (J : Finset I) (q : J → ℚ),
      ∫ y, cis (∑ j, (q j : ℝ) * y j) ∂condDistrib Y A P (A x) =
        egau (greenCov (points (A x)) (∑ j, (q j : ℝ) • Φ j : TestC)
          (∑ j, (q j : ℝ) • Φ j : TestC)) := by
  have hY : Measurable Y := measurable_pi_iff.2 fun i => by
    have : (fun x => Y x i) = D (Φ i) := funext fun x => hYD x i
    rw [this]; exact hDm _
  refine ae_all_iff.2 fun J => ae_all_iff.2 fun q => ?_
  have hm := measurable_char J fun j => (q j : ℝ)
  have hi : Integrable (fun x => cis (∑ j : J, (q j : ℝ) * Y x j)) P :=
    Integrable.of_bound (hm.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_cis1 _).le)
  have h2 := condExp_ae_eq_integral_condDistrib hA hY.aemeasurable hm.stronglyMeasurable hi
  have h3 := (hCG (∑ j : J, (q j : ℝ) • Φ j)).condExp hA.comap_le 1
  have h4 : ∀ᵐ x ∂P, D (∑ j : J, (q j : ℝ) • Φ j) x = ∑ j : J, (q j : ℝ) * Y x j := by
    filter_upwards [lin_sum hlin Finset.univ (fun j : J => (q j : ℝ)) fun i : J => Φ i.1] with x hx
    rw [hx]
    exact Finset.sum_congr rfl fun i _ => by rw [hYD]
  have h6 : P[fun x => cis (1 * D (∑ j : J, (q j : ℝ) • Φ j) x) | observed A] =ᵐ[P]
      P[fun x => cis (∑ j : J, (q j : ℝ) * Y x j) | observed A] :=
    condExp_congr_ae (h4.mono fun x hx => by
      show cis _ = cis _
      rw [one_mul, hx])
  filter_upwards [h2, h3, h6] with x a1 a2 a3
  refine a1.symm.trans (a3.symm.trans (a2.trans ?_))
  rw [one_pow, one_mul]; rfl

/-- **A distribution-valued version.** -/
theorem exists_fld (hA : Measurable A) (hadm : ∀ x, ZBAdmissible (A x)) {D : TestC → Ω → ℝ}
    (hDm : ∀ φ, Measurable (D φ))
    (hCG : ∀ φ, CG P (observed A) (D φ) fun x => greenCov (points (A x)) φ φ)
    (hlin : ∀ (c : ℝ) (φ ψ : TestC), ∀ᵐ x ∂P, D (c • φ + ψ) x = c * D φ x + D ψ x)
    (U : Window) :
    ∃ N : Ω → Fld U, Measurable N ∧ ∀ φ : Test U, ∀ᵐ x ∂P, N x φ = D (extC U φ) x := by
  obtain ⟨dec, hdec, hde⟩ :=
    (measurableEmbedding_pairJ U).exists_measurable_extend measurable_id fun _ => inferInstance
  refine ⟨fun x => dec fun c => D (extC U (comb U c)) x,
    hdec.comp (measurable_pi_iff.2 fun c => hDm _), fun φ => ?_⟩
  let Φ : Option CoordJ → Test U := fun i => i.elim φ fun c => comb U c
  let Y : Ω → Option CoordJ → ℝ := fun x i => D (extC U (Φ i)) x
  have hY : Measurable Y := measurable_pi_iff.2 fun i => hDm _
  let R : Set (Option CoordJ → ℝ) := {y | dec (fun c => y (some c)) φ = y none}
  have hR : MeasurableSet R := by
    refine measurableSet_eq_fun ?_ (measurable_pi_apply _)
    exact (measurable_distOn_apply φ).comp
      (hdec.comp (measurable_pi_iff.2 fun c => measurable_pi_apply _))
  -- the conditional law
  have h1 := cond_char hA hDm hCG hlin (fun i => extC U (Φ i)) (Y := Y) fun _ _ => rfl
  have h7 : ∀ᵐ x ∂P, condDistrib Y A P (A x) R = 1 := by
    filter_upwards [h1] with x hx
    obtain ⟨ν, hν, hνc⟩ := exists_zero_field (hadm x) U
    have hco : Measurable fun g : Fld U => fun i => g (Φ i) :=
      measurable_pi_iff.2 fun i => measurable_distOn_apply _
    have e : condDistrib Y A P (A x) = ν.map fun g i => g (Φ i) := by
      refine pi_ext fun J q => ?_
      have e1 : ((∑ j : J, (q j : ℝ) • extC U (Φ j) : TestC) : ℂ → ℝ) =
          (∑ j : J, (q j : ℝ) • Φ j : Test U) := by
        refine Eq.trans ?_ (coe_extC (∑ j : J, (q j : ℝ) • Φ j : Test U))
        rw [map_sum]
        refine congrArg (fun t : TestC => (t : ℂ → ℝ)) (Finset.sum_congr rfl fun j _ => ?_)
        exact (map_smul (extC U) (q j : ℝ) (Φ j)).symm
      rw [hx J q, integral_map hco.aemeasurable (measurable_char J _).aestronglyMeasurable, e1,
        ← hνc]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      show cis (g _) = cis _
      rw [map_sum]
      exact congrArg cis (Finset.sum_congr rfl fun j _ => map_smul g _ _)
    rw [e, Measure.map_apply hco hR]
    have : (fun (g : Fld U) i => g (Φ i)) ⁻¹' R = univ := eq_univ_of_forall fun g => by
      show dec (pairJ U g) φ = g φ
      rw [show dec (pairJ U g) = g from congrFun hde g]
    rw [this, measure_univ]
  have h8 : P (Y ⁻¹' R) = 1 := by
    have h9 := setLIntegral_preimage_condDistrib (μ := P) hA hY.aemeasurable hR MeasurableSet.univ
    rw [preimage_univ, setLIntegral_univ, univ_inter, lintegral_congr_ae h7, lintegral_one,
      measure_univ] at h9
    exact h9.symm
  have h10 : ∀ᵐ x ∂P, Y x ∈ R := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (hY hR)).2 h8
  exact h10

end IGBlueprint.Lib.N25_3Fin
