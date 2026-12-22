import IGBlueprint.ContourCells
import IGBlueprint.Lib.N25_2FieldBasics
import LQGMetric.Field.StandardBorelDist

/-! Node 34.4, `bandNoise`, the probability steps of `disk_gauss`: a law on the fields of
the half plane is determined by its characteristic function on the tests; a conditional
law which is a fixed law shifted by a function of the condition follows from the
identity of the characteristic functions, one test at a time; and an identity known for
each test of a countable family holds for a test chosen by the condition. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

theorem measurable_cis_field (φ : HTest) : Measurable fun g : HField => cis (g φ) := by
  unfold cis
  exact Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul_const _)

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

/-- A finite measure on the fields is determined by its characteristic function. -/
theorem field_measure_ext (μ ν : Measure HField) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : HTest, ∫ g, cis (g φ) ∂μ = ∫ g, cis (g φ) ∂ν) : μ = ν := by
  set e : HField → (ℕ × ℕ → ℝ) := fun g j => g (LQGMetric.distGen hWin j) with he
  have hem : Measurable e :=
    measurable_pi_iff.2 fun j => LQGMetric.measurable_distOn_apply _
  have key : μ.map e = ν.map e := by
    set Q : ∀ I : Finset (ℕ × ℕ), Measure (I → ℝ) := fun I => (μ.map e).map I.restrict
      with hQ
    have h1 : IsProjectiveLimit (μ.map e) Q := fun I => rfl
    have h2 : IsProjectiveLimit (ν.map e) Q := by
      intro I
      have hr : Measurable (I.restrict : (ℕ × ℕ → ℝ) → I → ℝ) :=
        Finset.measurable_restrict I
      show (ν.map e).map I.restrict = (μ.map e).map I.restrict
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      rw [charFunDual_apply, charFunDual_apply]
      have hL : Measurable fun v : I → ℝ => Complex.exp ((L v : ℂ) * Complex.I) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).measurable
      set φ : HTest := ∑ i : I, L (Pi.single i 1) • LQGMetric.distGen hWin (i : ℕ × ℕ)
        with hφ
      have hsum : ∀ g : HField, L (I.restrict (e g)) = g φ := by
        intro g
        have hv : ∀ v : I → ℝ, L v = ∑ i : I, v i * L (Pi.single i 1) := by
          intro v
          conv_lhs => rw [← Finset.univ_sum_single v]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : (Pi.single i (v i) : I → ℝ) = v i • Pi.single i (1:ℝ) := by
            rw [← Pi.single_smul', smul_eq_mul, mul_one]
          rw [this, map_smul, smul_eq_mul]
        rw [hv, hφ, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      have hint : ∀ ρ : Measure HField,
          ∫ v, Complex.exp ((L v : ℂ) * Complex.I) ∂((ρ.map e).map I.restrict)
            = ∫ g, cis (g φ) ∂ρ := by
        intro ρ
        rw [Measure.map_map hr hem,
          integral_map (hr.comp hem).aemeasurable hL.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        show Complex.exp ((L (I.restrict (e g)) : ℂ) * Complex.I) = cis (g φ)
        rw [hsum]
        rfl
      rw [hint, hint, h φ]
    exact h1.unique h2
  refine Measure.ext fun B hB => ?_
  rw [LQGMetric.distOn_measurableSpace_eq_comap] at hB
  obtain ⟨S, hS, rfl⟩ := hB
  change μ (e ⁻¹' S) = ν (e ⁻¹' S)
  rw [← Measure.map_apply hem hS, ← Measure.map_apply hem hS, key]

/-- The conditional law of a field is a fixed law shifted by a function of the condition
as soon as the characteristic functions agree on every event of the condition, one test
at a time. -/
theorem given_of_char {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {J : Measure Ω}
    [IsFiniteMeasure J] {G : Ω → X} {F : Ω → HField} {μ : Measure HField}
    [IsProbabilityMeasure μ] {M : X → HField} (hM : Measurable M)
    (hG : AEMeasurable G J) (hF : AEMeasurable F J)
    (h : ∀ (φ : HTest) (A : Set X), MeasurableSet A →
      ∫ ω in G ⁻¹' A, cis (F ω φ) ∂J
        = (∫ g, cis (g φ) ∂μ) * ∫ ω in G ⁻¹' A, cis (M (G ω) φ) ∂J) :
    Given J G F (fun q => μ.map (fun g => g + M q)) := by
  set G' := hG.mk G with hG'
  have hG'm : Measurable G' := hG.measurable_mk
  have hGG : G =ᵐ[J] G' := hG.ae_eq_mk
  have hMG : Measurable fun p : Ω × HField => p.2 + M (G' p.1) := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    change Measurable fun p : Ω × HField => p.2 φ + M (G' p.1) φ
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add
      ((LQGMetric.measurable_distOn_apply φ).comp (hM.comp (hG'm.comp measurable_fst)))
  have hKm : Measurable fun q : X => μ.map (fun g => g + M q) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hT : Measurable fun p : X × HField => p.2 + M p.1 := by
      refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
      change Measurable fun p : X × HField => p.2 φ + M p.1 φ
      exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add
        ((LQGMetric.measurable_distOn_apply φ).comp (hM.comp measurable_fst))
    have e : (fun q : X => μ.map (fun g => g + M q) B)
        = fun q => μ (Prod.mk q ⁻¹' ((fun p : X × HField => p.2 + M p.1) ⁻¹' B)) := by
      funext q
      rw [Measure.map_apply (N25_2.measurable_add_fld _) hB]
      rfl
    rw [e]
    exact measurable_measure_prodMk_left (hT hB)
  have hKp : ∀ q : X, IsProbabilityMeasure (μ.map (fun g => g + M q)) := fun q =>
    ⟨by rw [Measure.map_apply (N25_2.measurable_add_fld _) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  refine ⟨hG, hF, hKm.aemeasurable, ae_of_all _ hKp, fun A B hA hB => ?_⟩
  have hset : G ⁻¹' A =ᵐ[J] G' ⁻¹' A := by
    filter_upwards [hGG] with ω e
    show (G ω ∈ A) = (G' ω ∈ A)
    rw [e]
  set J' := J.restrict (G' ⁻¹' A) with hJ'
  have hF' : AEMeasurable F J' := hF.restrict
  set ν2 : Measure HField := (J'.prod μ).map (fun p => p.2 + M (G' p.1)) with hν2
  have hν : J'.map F = ν2 := by
    refine field_measure_ext _ _ fun φ => ?_
    have hc := measurable_cis_field φ
    have hMc : Measurable fun ω => cis (M (G' ω) φ) := hc.comp (hM.comp hG'm)
    have lhs : ∫ g, cis (g φ) ∂(J'.map F) = ∫ ω in G ⁻¹' A, cis (F ω φ) ∂J := by
      rw [integral_map (f := fun g : HField => cis (g φ)) hF' hc.aestronglyMeasurable,
        hJ', Measure.restrict_congr_set hset]
    have rhs : ∫ g, cis (g φ) ∂ν2
        = (∫ g, cis (g φ) ∂μ) * ∫ ω in G ⁻¹' A, cis (M (G ω) φ) ∂J := by
      have e1 : ∫ g, cis (g φ) ∂ν2
          = ∫ p, cis (M (G' p.1) φ) * cis (p.2 φ) ∂(J'.prod μ) := by
        rw [hν2, integral_map hMG.aemeasurable hc.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        show cis ((p.2 + M (G' p.1)) φ) = cis (M (G' p.1) φ) * cis (p.2 φ)
        rw [ContinuousLinearMap.add_apply, add_comm]
        unfold cis
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      have e2 : ∫ ω in G ⁻¹' A, cis (M (G ω) φ) ∂J = ∫ ω, cis (M (G' ω) φ) ∂J' := by
        rw [hJ', Measure.restrict_congr_set hset]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hGG] with ω e
        rw [e]
      rw [e1, e2, integral_prod_mul (fun ω => cis (M (G' ω) φ)) (fun g : HField => cis (g φ)),
        mul_comm]
    rw [lhs, rhs, h φ A hA]
  have hL : J {ω | G ω ∈ A ∧ F ω ∈ B} = (J'.map F) B := by
    rw [Measure.map_apply_of_aemeasurable hF' hB, hJ',
      Measure.restrict_apply₀ (by rw [← hJ']; exact hF'.nullMeasurableSet_preimage hB)]
    refine measure_congr ?_
    filter_upwards [hGG] with ω e
    show (G ω ∈ A ∧ F ω ∈ B) = (ω ∈ F ⁻¹' B ∩ G' ⁻¹' A)
    rw [e]
    exact propext and_comm
  have hR : ν2 B = ∫⁻ ω in G ⁻¹' A, μ.map (fun g => g + M (G ω)) B ∂J := by
    rw [hν2, Measure.map_apply hMG hB, Measure.prod_apply (hMG hB), hJ',
      Measure.restrict_congr_set hset]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hGG] with ω e
    rw [Measure.map_apply (N25_2.measurable_add_fld _) hB, e]
    rfl
  rw [hL, hν, hR]

/-- An identity which holds on every event of the condition for each index of a countable
family holds for an index chosen by the condition. -/
theorem setIntegral_select {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {J : Measure Ω} {G : Ω → X} (hG : Measurable G) {N : X → ℕ} (hN : Measurable N)
    {f g : ℕ → Ω → ℂ}
    (hf : Integrable (fun ω => f (N (G ω)) ω) J)
    (hg : Integrable (fun ω => g (N (G ω)) ω) J)
    (h : ∀ (n : ℕ) (A : Set X), MeasurableSet A →
      ∫ ω in G ⁻¹' A, f n ω ∂J = ∫ ω in G ⁻¹' A, g n ω ∂J)
    (A : Set X) (hA : MeasurableSet A) :
    ∫ ω in G ⁻¹' A, f (N (G ω)) ω ∂J = ∫ ω in G ⁻¹' A, g (N (G ω)) ω ∂J := by
  set S : ℕ → Set Ω := fun n => G ⁻¹' (A ∩ N ⁻¹' {n}) with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    hG (hA.inter (hN (measurableSet_singleton n)))
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun ω hm hn => hmn ?_
    have e1 : N (G ω) = m := hm.2
    have e2 : N (G ω) = n := hn.2
    rw [← e1, e2]
  have hU : G ⁻¹' A = ⋃ n, S n := by
    ext ω
    simp [hS]
  have split : ∀ u : ℕ → Ω → ℂ, Integrable (fun ω => u (N (G ω)) ω) J →
      ∫ ω in G ⁻¹' A, u (N (G ω)) ω ∂J = ∑' n, ∫ ω in S n, u n ω ∂J := by
    intro u hu
    rw [hU, integral_iUnion hSm hdisj hu.integrableOn]
    refine tsum_congr fun n => setIntegral_congr_fun (hSm n) fun ω hω => ?_
    have e : N (G ω) = n := hω.2
    simp only [e]
  rw [split f hf, split g hg]
  exact tsum_congr fun n => h n _ (hA.inter (hN (measurableSet_singleton n)))

end IGBlueprint.Lib.N34_4

end
