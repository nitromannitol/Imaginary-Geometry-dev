import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_1Gauss
import IGBlueprint.Lib.N25_2CM
import IGBlueprint.Lib.N25_2Markov

/-! # Node 4.1, L3 (iii) for finite lists: projection coefficients are independent

IG.tex 1490-1492. Take a finite Dirichlet-orthonormal list `v` of tests whose supports avoid the
surviving set's complement almost surely. Node 2.2's `ProjectionTest` then says the coefficient
vector of the field is independent of `G ⊔ σ(remainder)` (`indep_coefficients`).

The remainder agrees with the field on tests whose support misses the supports of the list
(`remainder_apply_of_disjoint`). So the middle field of a launch is a function of the remainder
when the list lives off the image of the middle cap (`localField_remainder`). Then the
coefficients are independent of (any `G`-measurable record, middle field)
(`indepFun_coefficients`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

variable {U : Window}

/-- The remainder after a finite projection, tested off the supports of the list. -/
theorem remainder_apply_of_disjoint {n : ℕ} (v : Fin n → Test U) (m : ℂ → ℝ) (h : Fld U)
    (φ : Test U) (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) (tsupport (φ : ℂ → ℝ))) :
    remainder v m h φ = h φ := by
  have hz : ∀ i, regular U (v i) φ = 0 := by
    intro i
    have hloc : LocallyIntegrableOn (v i : ℂ → ℝ) (points U) :=
      (v i).continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
    rw [N25_2.regular_apply hloc]
    have h0 : (fun z => (v i : ℂ → ℝ) z * φ z) = fun _ => 0 := by
      funext z
      by_cases hz : (v i : ℂ → ℝ) z = 0
      · rw [hz, zero_mul]
      · have hzs : z ∈ tsupport (v i : ℂ → ℝ) := subset_tsupport _ hz
        have hφ : φ z = 0 := by
          by_contra hne
          exact Set.disjoint_left.1 (hd i) hzs (subset_tsupport _ hne)
        rw [hφ, mul_zero]
    rw [h0, integral_zero]
  simp only [remainder]
  rw [sub_apply, sum_apply]
  simp only [ContinuousLinearMap.smul_apply, hz, smul_zero, Finset.sum_const_zero, sub_zero]

theorem measurable_coefficients {n : ℕ} (v : Fin n → Test U) (m : ℂ → ℝ) :
    Measurable fun h : Fld U => coefficients v m h := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [coefficients]
  exact (N25_2.measurable_eval _).comp (N25_2.measurable_sub_fld _)

theorem measurable_remainder {n : ℕ} (v : Fin n → Test U) (m : ℂ → ℝ) :
    Measurable (remainder v m) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : (fun h : Fld U => remainder v m h φ) =
      fun h => h φ - ∑ i, coefficients v m h i * regular U (v i) φ := by
    funext h
    simp only [remainder]
    rw [sub_apply, sum_apply]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [e]
  refine (N25_2.measurable_eval φ).sub (Finset.measurable_sum _ fun i _ => ?_)
  exact ((measurable_pi_apply i).comp (measurable_coefficients v m)).mul_const _

/-- **The coefficients of a finite projection are independent of the record and remainder.** -/
theorem indep_coefficients {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {h : Ω → Fld U}
    (hh : Measurable h) {m : ℂ → ℝ} {A : Ω → Set ℂ} (hPT : ProjectionTest P G h m A)
    {n : ℕ} {v : Fin n → Test U} (hv : OrthonormalTests v)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A ω) :
    Indep (MeasurableSpace.comap (fun ω => coefficients v m (h ω)) inferInstance)
      (G ⊔ observed (remainder v m ∘ h)) P := by
  have hJ : G ⊔ observed (remainder v m ∘ h) ≤ mΩ :=
    sup_le hG ((measurable_remainder v m).comp hh).comap_le
  set e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := (MeasurableEquiv.toLp 2 (Fin n → ℝ))
    with he
  set Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω => e (coefficients v m (h ω)) with hY
  have hYm : @Measurable Ω _ mΩ _ Y := e.measurable.comp ((measurable_coefficients v m).comp hh)
  have hinner : ∀ ω (t : EuclideanSpace ℝ (Fin n)),
      ⟪Y ω, t⟫ = ∑ i, t i * coefficients v m (h ω) i := by
    intro ω t
    simp only [hY, he, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have hc : ∀ t : EuclideanSpace ℝ (Fin n),
      P[fun ω => cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I) | G ⊔ observed (remainder v m ∘ h)] =ᵐ[P]
        fun _ => charGaussian 0 (∑ i, (t i) ^ 2) := by
    intro t
    have hpt := hPT n v hv (fun i => t i)
    have hf : (fun ω => cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I)) =
        fun ω => IGBlueprint.cis (∑ i, t i * coefficients v m (h ω) i) := by
      funext ω
      rw [hinner]
      rfl
    rw [hf]
    filter_upwards [hpt, hsupp] with ω h1 h2
    exact h1 h2
  have hind := indep_of_condExp_char (P := P) hJ hYm hc
  have hcm : MeasurableSpace.comap (fun ω => coefficients v m (h ω)) inferInstance =
      MeasurableSpace.comap Y inferInstance := by
    have e1 : Y = e ∘ fun ω => coefficients v m (h ω) := rfl
    rw [e1, ← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
  rw [hcm]
  exact hind

/-! ### The middle field of a launch through the remainder -/

section Launch

variable {N : Nest} {A : Launch}

/-- The middle field reads the field only on the image of the middle cap. -/
theorem localField_eq_of_agree (hN : N.valid) (hA : A.valid N) (q : ℝ) {h k : HField}
    (hhk : ∀ φ : HTest,
      tsupport (φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside → h φ = k φ) :
    A.localField N q h = A.localField N q k := by
  have hsub := middle_subset_outer hN
  obtain ⟨-, -, -, -, -, -, hd, ⟨hac, harg⟩, -⟩ := id hA
  obtain ⟨P, hPs, hP, -⟩ := pullAdd_eq (V := N.middle.inside) (g := fun z => -chi q * A.arg z)
    (hd.mono hsub)
    ((injOn_localCoord hA).mono hsub) (fun z hz => (embed_pt hA (hsub hz)).2)
    (fun z hz => (harg z (hsub hz)).1) (continuousOn_const.mul (hac.mono hsub))
  refine DFunLike.ext _ _ fun φ => ?_
  show pullAdd _ _ _ h φ = pullAdd _ _ _ k φ
  rw [hP, hP, hhk _ (hPs φ)]

/-- **The middle field is a function of the remainder**, for a list living off the image of the
middle cap. -/
theorem localField_remainder (hN : N.valid) (hA : A.valid N) (q : ℝ) {n : ℕ}
    (v : Fin n → HTest) (m : ℂ → ℝ)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) (localCoord A.embed '' points N.middle.inside))
    (h : HField) : A.localField N q (remainder v m h) = A.localField N q h :=
  localField_eq_of_agree hN hA q fun φ hφ =>
    remainder_apply_of_disjoint v m h φ fun i => (hd i).mono_right hφ

/-- **L3 (iii), finite lists, for a record local to `K`**: the coefficients of a finite projection
off `K` are independent of any `G`-measurable record together with a field record `L` that reads
the field only on `K`. -/
theorem indepFun_coefficients_local {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {h : Ω → HField}
    (hh : Measurable h) {m : ℂ → ℝ} {S : Ω → Set ℂ} (hPT : ProjectionTest P G h m S)
    {Y : Type} [MeasurableSpace Y] {L : HField → Y} (hL : Measurable L) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) → L h = L k)
    {n : ℕ} {v : Fin n → HTest} (hv : OrthonormalTests v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ S ω)
    {Z : Type} [MeasurableSpace Z] {X : Ω → Z} (hX : Measurable[G] X) :
    IndepFun (fun ω => (X ω, L (h ω))) (fun ω => coefficients v m (h ω)) P := by
  have hind := indep_coefficients hG hh hPT hv hsupp
  rw [IndepFun_iff_Indep]
  refine (indep_of_indep_of_le_left hind.symm ?_)
  have hL' : Measurable[observed (remainder v m ∘ h)] fun ω => L (h ω) := by
    have e : (fun ω => L (h ω)) = L ∘ (remainder v m ∘ h) := by
      funext ω
      exact (hloc _ _ fun φ hφ =>
        remainder_apply_of_disjoint v m (h ω) φ fun i => (hd i).mono_right hφ).symm
    rw [e]
    exact hL.comp (comap_measurable _)
  have hpair : Measurable[G ⊔ observed (remainder v m ∘ h)] fun ω => (X ω, L (h ω)) :=
    (hX.mono le_sup_left le_rfl).prodMk (hL'.mono le_sup_right le_rfl)
  exact hpair.comap_le

theorem localField_local (hN : N.valid) (hA : A.valid N) (q : ℝ) :
    ∀ h k : HField, (∀ φ : HTest,
      tsupport (φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside → h φ = k φ) →
      A.localField N q h = A.localField N q k :=
  fun _ _ hhk => localField_eq_of_agree hN hA q hhk

end Launch

end IGBlueprint.Lib.N4_1
