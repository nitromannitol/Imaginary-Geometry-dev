import IGBlueprint.Lib.N25_1FinCond

/-!
# Node 30.3: conditionally independent variables under a change of measure

`multi`: let `Φ l` be independent given `h`. If for every `l` the pair `(h, Φ l)` has, under the
density `L h`, the law of `(T h, τ l (N h) (Φ l))`, and `T` can be undone, then the same holds for
the whole family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N25_1Fin

variable {Ω Y E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Y}

/-- Conditional probability of an event, integrated against a function of the conditioning. -/
theorem star (hh : Measurable h) {D : Set Ω} (hD : MeasurableSet D) {G : Y → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in D, G (h x) ∂P = ∫⁻ x, ENNReal.ofReal (cp (observed h) P D x) * G (h x) ∂P := by
  have hc0 : 0 ≤ᵐ[P] cp (observed h) P D := condExp_nonneg (ae_of_all _ fun x => by
    by_cases hx : x ∈ D <;> simp [hx])
  have hci : Integrable (cp (observed h) P D) P := cp_int D
  have hcm : AEMeasurable (fun x => ENNReal.ofReal (cp (observed h) P D x)) P :=
    hci.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have e : (P.restrict D).map h =
      (P.withDensity fun x => ENNReal.ofReal (cp (observed h) P D x)).map h := by
    ext A hA
    rw [Measure.map_apply hh hA, Measure.map_apply hh hA, Measure.restrict_apply (hh hA),
      withDensity_apply _ (hh hA), ← ofReal_integral_eq_lintegral_ofReal hci.integrableOn
        (ae_restrict_of_ae hc0)]
    have h1 : ∫ x in h ⁻¹' A, cp (observed h) P D x ∂P = P.real (h ⁻¹' A ∩ D) := by
      have h0 : ∫ x in h ⁻¹' A, cp (observed h) P D x ∂P =
          ∫ x in h ⁻¹' A, D.indicator (fun _ => (1 : ℝ)) x ∂P :=
        setIntegral_condExp (m := observed h) hh.comap_le (ind_int hD) ⟨A, hA, rfl⟩
      rw [h0, integral_indicator hD, setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply hD,
        inter_comm]
    rw [h1, ofReal_measureReal]
  rw [← lintegral_map hG hh, e, lintegral_map hG hh]
  exact lintegral_withDensity_eq_lintegral_mul₀ hcm (hG.comp hh).aemeasurable

/-- The conditional probability as a function of the conditioning. -/
theorem exists_cp (D : Set Ω) (P : Measure Ω) (h : Ω → Y) : ∃ q : Y → ℝ≥0∞, Measurable q ∧
    ∀ x, q (h x) = ENNReal.ofReal (cp (observed h) P D x) := by
  obtain ⟨q, hq, e⟩ := (stronglyMeasurable_condExp (m := observed h) (μ := P)
    (f := D.indicator fun _ => (1 : ℝ))).measurable.exists_eq_measurable_comp
  exact ⟨fun y => ENNReal.ofReal (q y), hq.ennreal_ofReal, fun x => by
    show ENNReal.ofReal (q (h x)) = _
    rw [cp, e]; rfl⟩

variable {T T' : Y → Y} {L : Y → ℝ≥0∞} {N : Y → ℤ}

omit [IsProbabilityMeasure P] in
/-- Splitting along the values of an integer. -/
theorem lintegral_split {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {k : Ω → ℤ} (hk : Measurable k) :
    ∫⁻ x, f x ∂P = ∑' j : ℤ, ∫⁻ x, (if k x = j then f x else 0) ∂P := by
  rw [← lintegral_tsum fun j => ?_]
  · refine lintegral_congr fun x => ?_
    rw [tsum_eq_single (k x) fun j hj => ite_eq_right (Ne.symm hj), ite_eq_left rfl]
  · have : (fun x => if k x = j then f x else 0) = (k ⁻¹' {j}).indicator f := by
      funext x; by_cases hx : k x = j <;> simp [hx, Set.indicator]
    rw [this]
    exact hf.indicator (hk (measurableSet_singleton j))

/-- **One variable: the conditional probabilities are carried by the change of variables.** -/
theorem one_equiv (hh : Measurable h) (hT : Measurable T) (hT' : Measurable T')
    (hTT : ∀ᵐ x ∂P, T' (T (h x)) = h x) (hL : Measurable L) (hL0 : ∀ y, L y ≠ 0) (hLt : ∀ y, L y ≠ ⊤)
    (hN : Measurable N) (hcm : ∀ G : Y → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (h x) ∂P = ∫⁻ x, L (h x) * G (T (h x)) ∂P)
    {Φ : Ω → E} (hΦ : Measurable Φ) {τ : ℤ → E → E} (hτ : ∀ j, Measurable (τ j))
    (h1 : ∀ F : Y × E → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (h x, Φ x) ∂P = ∫⁻ x, L (h x) * F (T (h x), τ (N (h x)) (Φ x)) ∂P)
    {C : Set E} (hC : MeasurableSet C) {q : Y → ℝ≥0∞} (hq : Measurable q)
    (hqe : ∀ x, q (h x) = ENNReal.ofReal (cp (observed h) P (Φ ⁻¹' C) x)) {Q : ℤ → Y → ℝ≥0∞}
    (hQ : ∀ j, Measurable (Q j))
    (hQe : ∀ j x, Q j (h x) = ENNReal.ofReal (cp (observed h) P (Φ ⁻¹' (τ j ⁻¹' C)) x)) :
    ∀ᵐ x ∂P, q (T (h x)) = Q (N (h x)) (h x) := by
  have hQm : Measurable fun y => Q (N y) y :=
    (measurable_from_prod_countable_right hQ : Measurable fun a : ℤ × Y => Q a.1 a.2).comp
      (hN.prodMk measurable_id)
  have key : ∀ A : Set Y, MeasurableSet A →
      ∫⁻ x, L (h x) * (A.indicator 1 (T (h x)) * q (T (h x))) ∂P =
        ∫⁻ x, L (h x) * (A.indicator 1 (T (h x)) * Q (N (h x)) (h x)) ∂P := by
    intro A hA
    have hA1 : Measurable (A.indicator (1 : Y → ℝ≥0∞)) := measurable_one.indicator hA
    have e1 := hcm (fun y => A.indicator 1 y * q y) (hA1.mul hq)
    rw [← e1]
    have hF : Measurable fun a : Y × E => A.indicator (1 : Y → ℝ≥0∞) a.1 * C.indicator 1 a.2 :=
      (hA1.comp measurable_fst).mul ((measurable_one.indicator hC).comp measurable_snd)
    have e2 := h1 _ hF
    have e3 : ∫⁻ x, A.indicator (1 : Y → ℝ≥0∞) (h x) * q (h x) ∂P =
        ∫⁻ x, A.indicator (1 : Y → ℝ≥0∞) (h x) * C.indicator 1 (Φ x) ∂P := by
      have := star (P := P) hh (hΦ hC) hA1
      rw [← lintegral_indicator (hΦ hC)] at this
      refine Eq.trans (lintegral_congr fun x => ?_) (this.symm.trans (lintegral_congr fun x => ?_))
      · rw [hqe, mul_comm]
      · by_cases hx : Φ x ∈ C
        · rw [indicator_of_mem (show x ∈ Φ ⁻¹' C from hx), indicator_of_mem hx]; simp
        · rw [indicator_of_notMem (show x ∉ Φ ⁻¹' C from hx), indicator_of_notMem hx]; simp
    rw [e3, e2]
    have hNh : Measurable fun x => N (h x) := hN.comp hh
    have hτ' : Measurable fun x => τ (N (h x)) (Φ x) :=
      (measurable_from_prod_countable_right hτ : Measurable fun a : ℤ × E => τ a.1 a.2).comp
        (hNh.prodMk hΦ)
    have hB : Measurable fun y => L y * A.indicator (1 : Y → ℝ≥0∞) (T y) := hL.mul (hA1.comp hT)
    rw [lintegral_split (P := P) (k := fun x => N (h x)) ?_ hNh,
      lintegral_split (P := P) (k := fun x => N (h x)) ?_ hNh]
    · refine tsum_congr fun j => ?_
      have hBj : Measurable fun y => if N y = j then L y * A.indicator (1 : Y → ℝ≥0∞) (T y) else 0 :=
        Measurable.ite (hN (measurableSet_singleton j)) hB measurable_const
      have := star (P := P) hh (hΦ (hτ j hC)) hBj
      rw [← lintegral_indicator (hΦ (hτ j hC))] at this
      refine Eq.trans (lintegral_congr fun x => ?_) (this.trans (lintegral_congr fun x => ?_))
      · by_cases hj : N (h x) = j
        · by_cases hx : τ j (Φ x) ∈ C
          · rw [indicator_of_mem (show x ∈ Φ ⁻¹' (τ j ⁻¹' C) from hx), ite_eq_left hj, ite_eq_left hj, hj,
              indicator_of_mem hx]
            simp
          · rw [indicator_of_notMem (show x ∉ Φ ⁻¹' (τ j ⁻¹' C) from hx), ite_eq_left hj, hj,
              indicator_of_notMem hx]
            simp
        · simp [hj, Set.indicator]
      · by_cases hj : N (h x) = j
        · rw [ite_eq_left hj, ite_eq_left hj, hj, ← hQe]; ring
        · simp [hj]
    · exact ((hL.comp hh).mul ((hA1.comp (hT.comp hh)).mul (hQm.comp hh))).aemeasurable
    · exact ((hL.comp hh).mul ((hA1.comp (hT.comp hh)).mul
        ((measurable_one.indicator hC).comp hτ'))).aemeasurable
  -- from the images of `T` to all events of the field
  have hfin : ∫⁻ x, L (h x) * q (T (h x)) ∂P ≠ ⊤ := by
    rw [← hcm q hq]
    refine ne_of_lt (lt_of_le_of_lt (b := ∫⁻ _, 1 ∂P) (lintegral_mono_ae ?_) (by simp))
    filter_upwards [cp_bd (m := observed h) (P := P) (Φ ⁻¹' C)] with x hx
    rw [hqe]
    exact ENNReal.ofReal_le_one.2 ((le_abs_self _).trans hx)
  have hu1 : Measurable fun y => L y * q (T y) := hL.mul (hq.comp hT)
  have hu2 : Measurable fun y => L y * Q (N y) y := hL.mul hQm
  have h3 : ∀ B : Set Y, MeasurableSet B →
      ∫⁻ y in B, L y * q (T y) ∂P.map h = ∫⁻ y in B, L y * Q (N y) y ∂P.map h := by
    intro B hB
    rw [← lintegral_indicator hB, ← lintegral_indicator hB, lintegral_map (hu1.indicator hB) hh,
      lintegral_map (hu2.indicator hB) hh]
    have h4 := key (T' ⁻¹' B) (hT' hB)
    refine Eq.trans (lintegral_congr_ae ?_) (h4.trans (lintegral_congr_ae ?_))
    · filter_upwards [hTT] with x hx
      by_cases hxB : h x ∈ B
      · rw [indicator_of_mem hxB, indicator_of_mem (show T (h x) ∈ T' ⁻¹' B by
          show T' (T (h x)) ∈ B; rwa [hx])]; simp
      · rw [indicator_of_notMem hxB, indicator_of_notMem (show T (h x) ∉ T' ⁻¹' B by
          show T' (T (h x)) ∉ B; rwa [hx])]; simp
    · filter_upwards [hTT] with x hx
      by_cases hxB : h x ∈ B
      · rw [indicator_of_mem hxB, indicator_of_mem (show T (h x) ∈ T' ⁻¹' B by
          show T' (T (h x)) ∈ B; rwa [hx])]; simp
      · rw [indicator_of_notMem hxB, indicator_of_notMem (show T (h x) ∉ T' ⁻¹' B by
          show T' (T (h x)) ∉ B; rwa [hx])]; simp
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  have h5 := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := P.map h) hu1 hu2
    fun B hB _ => h3 B hB
  filter_upwards [ae_of_ae_map hh.aemeasurable h5] with x hx
  exact (ENNReal.mul_right_inj (hL0 _) (hLt _)).1 hx

/-- **A family which is independent given `h`.** -/
theorem multi {n : ℕ} (hh : Measurable h) (hT : Measurable T) (hT' : Measurable T')
    (hTT : ∀ᵐ x ∂P, T' (T (h x)) = h x) (hL : Measurable L) (hL0 : ∀ y, L y ≠ 0) (hLt : ∀ y, L y ≠ ⊤)
    (hN : Measurable N) (hcm : ∀ G : Y → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (h x) ∂P = ∫⁻ x, L (h x) * G (T (h x)) ∂P)
    {Φ : Fin n → Ω → E} (hΦ : ∀ l, Measurable (Φ l)) {τ : Fin n → ℤ → E → E}
    (hτ : ∀ l j, Measurable (τ l j))
    (hprod : ∀ C : Fin n → Set E, (∀ l, MeasurableSet (C l)) →
      cp (observed h) P (⋂ l, Φ l ⁻¹' C l) =ᵐ[P] fun x => ∏ l, cp (observed h) P (Φ l ⁻¹' C l) x)
    (h1 : ∀ l, ∀ F : Y × E → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (h x, Φ l x) ∂P = ∫⁻ x, L (h x) * F (T (h x), τ l (N (h x)) (Φ l x)) ∂P)
    {F : Y × (Fin n → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (h x, fun l => Φ l x) ∂P =
      ∫⁻ x, L (h x) * F (T (h x), fun l => τ l (N (h x)) (Φ l x)) ∂P := by
  have hNh : Measurable fun x => N (h x) := hN.comp hh
  have hτ' : ∀ l, Measurable fun x => τ l (N (h x)) (Φ l x) := fun l =>
    (measurable_from_prod_countable_right (hτ l) : Measurable fun a : ℤ × E => τ l a.1 a.2).comp
      (hNh.prodMk (hΦ l))
  have hX : Measurable fun x => (h x, fun l => Φ l x) := hh.prodMk (measurable_pi_iff.2 hΦ)
  have hX' : Measurable fun x => (T (h x), fun l => τ l (N (h x)) (Φ l x)) :=
    (hT.comp hh).prodMk (measurable_pi_iff.2 hτ')
  have hLh : Measurable fun x => L (h x) := hL.comp hh
  have hnn : ∀ D : Set Ω, 0 ≤ᵐ[P] cp (observed h) P D := fun D => condExp_nonneg (ae_of_all _ fun x => by
    by_cases hx : x ∈ D <;> simp [hx])
  have hmeas : P.map (fun x => (h x, fun l => Φ l x)) =
      (P.withDensity fun x => L (h x)).map (fun x => (T (h x), fun l => τ l (N (h x)) (Φ l x))) := by
    have : IsProbabilityMeasure (P.map fun x => (h x, fun l => Φ l x)) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
    have hCpi : MeasurableSpace.generateFrom (pi univ '' pi univ fun _ : Fin n => {s : Set E | MeasurableSet s}) =
        MeasurableSpace.pi := generateFrom_pi
    refine ext_of_generate_finite
      (image2 (· ×ˢ ·) {A : Set Y | MeasurableSet A}
        (pi univ '' pi univ fun _ : Fin n => {s : Set E | MeasurableSet s})) ?_ ?_ ?_ ?_
    · exact (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet hCpi
        isCountablySpanning_measurableSet
        ⟨fun _ => univ, fun _ => ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, pi_univ _⟩,
          iUnion_const _⟩).symm
    · exact MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi
    · rintro _ ⟨A, hA, _, ⟨C, hC, rfl⟩, rfl⟩
      have hC' : ∀ l, MeasurableSet (C l) := fun l => hC l (mem_univ l)
      have hS : MeasurableSet (A ×ˢ pi univ C) :=
        MeasurableSet.prod hA (MeasurableSet.univ_pi hC')
      choose q hq hqe using fun l => exists_cp (Φ l ⁻¹' C l) P h
      choose Q hQ hQe using fun l j => exists_cp (Φ l ⁻¹' (τ l j ⁻¹' C l)) P h
      have hone : ∀ᵐ x ∂P, ∀ l, q l (T (h x)) = Q l (N (h x)) (h x) := ae_all_iff.2 fun l =>
        one_equiv hh hT hT' hTT hL hL0 hLt hN hcm (hΦ l) (hτ l) (h1 l) (hC' l) (hq l) (hqe l)
          (hQ l) (hQe l)
      have hA1 : Measurable (A.indicator (1 : Y → ℝ≥0∞)) := measurable_one.indicator hA
      have hD : ∀ C : Fin n → Set E, (∀ l, MeasurableSet (C l)) →
          MeasurableSet (⋂ l, Φ l ⁻¹' C l) := fun C hC => MeasurableSet.iInter fun l => hΦ l (hC l)
      have hpr : ∀ C : Fin n → Set E, (∀ l, MeasurableSet (C l)) → ∀ᵐ x ∂P,
          ENNReal.ofReal (cp (observed h) P (⋂ l, Φ l ⁻¹' C l) x) =
            ∏ l, ENNReal.ofReal (cp (observed h) P (Φ l ⁻¹' C l) x) := fun C hC => by
        filter_upwards [hprod C hC, ae_all_iff.2 fun l => hnn (Φ l ⁻¹' C l)] with x hx h0
        rw [hx, ENNReal.ofReal_prod_of_nonneg fun l _ => h0 l]
      -- the left side
      have eL : P.map (fun x => (h x, fun l => Φ l x)) (A ×ˢ pi univ C) =
          ∫⁻ x, A.indicator 1 (h x) * ∏ l, q l (h x) ∂P := by
        rw [Measure.map_apply hX hS]
        have h2 := star (P := P) hh (hD C hC') hA1
        have h3 : ∫⁻ x in ⋂ l, Φ l ⁻¹' C l, A.indicator (1 : Y → ℝ≥0∞) (h x) ∂P =
            P ((fun x => (h x, fun l => Φ l x)) ⁻¹' (A ×ˢ pi univ C)) := by
          have : (fun x => A.indicator (1 : Y → ℝ≥0∞) (h x)) = (h ⁻¹' A).indicator 1 := rfl
          rw [this, lintegral_indicator_one (hh hA), Measure.restrict_apply (hh hA)]
          congr 1; ext x; simp
        rw [← h3, h2]
        refine lintegral_congr_ae ?_
        filter_upwards [hpr C hC'] with x hx
        rw [hx, mul_comm]
        exact congrArg _ (Finset.prod_congr rfl fun l _ => (hqe l x).symm)
      have hqm : Measurable fun y => A.indicator (1 : Y → ℝ≥0∞) y * ∏ l, q l y :=
        hA1.mul (Finset.measurable_prod _ fun l _ => hq l)
      rw [eL, hcm _ hqm, Measure.map_apply hX' hS, withDensity_apply _ (hX' hS),
        ← lintegral_indicator (hX' hS)]
      have hg : Measurable fun x => ((fun x => (T (h x), fun l => τ l (N (h x)) (Φ l x))) ⁻¹'
          (A ×ˢ pi univ C)).indicator (fun x => L (h x)) x := hLh.indicator (hX' hS)
      have hQm : ∀ l, Measurable fun y => Q l (N y) y := fun l =>
        (measurable_from_prod_countable_right (hQ l) : Measurable fun a : ℤ × Y => Q l a.1 a.2).comp
          (hN.prodMk measurable_id)
      rw [lintegral_split (P := P) (k := fun x => N (h x)) hg.aemeasurable hNh]
      have e4 : ∫⁻ x, L (h x) * (A.indicator 1 (T (h x)) * ∏ l, q l (T (h x))) ∂P =
          ∫⁻ x, L (h x) * (A.indicator 1 (T (h x)) * ∏ l, Q l (N (h x)) (h x)) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hone] with x hx
        simp only [hx]
      rw [e4, lintegral_split (P := P) (k := fun x => N (h x)) ?_ hNh]
      · refine tsum_congr fun j => ?_
        have hBj : Measurable fun y =>
            if N y = j then L y * A.indicator (1 : Y → ℝ≥0∞) (T y) else 0 :=
          Measurable.ite (hN (measurableSet_singleton j)) (hL.mul (hA1.comp hT)) measurable_const
        have h2 := star (P := P) hh (hD _ fun l => hτ l j (hC' l)) hBj
        rw [← lintegral_indicator (hD _ fun l => hτ l j (hC' l))] at h2
        refine Eq.trans (lintegral_congr_ae ?_) (h2.symm.trans (lintegral_congr fun x => ?_))
        · filter_upwards [hpr _ fun l => hτ l j (hC' l)] with x hx
          rw [hx]
          by_cases hj : N (h x) = j
          · rw [ite_eq_left hj, ite_eq_left hj, hj, ← mul_assoc, mul_comm]
            exact congrArg (· * _) (Finset.prod_congr rfl fun l _ => hQe l j x)
          · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
        · by_cases hj : N (h x) = j
          · rw [ite_eq_left hj]
            by_cases hx : x ∈ ⋂ l, Φ l ⁻¹' (τ l j ⁻¹' C l)
            · rw [indicator_of_mem hx, ite_eq_left hj]
              have h5 : ∀ l, τ l (N (h x)) (Φ l x) ∈ C l := fun l => by
                rw [hj]; exact mem_iInter.1 hx l
              by_cases hAx : T (h x) ∈ A
              · rw [indicator_of_mem hAx, indicator_of_mem]
                · simp
                · exact ⟨hAx, fun l _ => h5 l⟩
              · rw [indicator_of_notMem hAx, indicator_of_notMem]
                · simp
                · exact fun h6 => hAx h6.1
            · rw [indicator_of_notMem hx, indicator_of_notMem]
              intro h6
              exact hx (mem_iInter.2 fun l => by
                have := h6.2 l (mem_univ l)
                rw [← hj]; exact this)
          · simp [hj, Set.indicator]
      · exact (hLh.mul ((hA1.comp (hT.comp hh)).mul (Finset.measurable_prod _ fun l _ =>
          (hQm l).comp hh))).aemeasurable
    · have h2 := hcm (fun _ => 1) measurable_const
      rw [Measure.map_apply hX MeasurableSet.univ, Measure.map_apply hX' MeasurableSet.univ,
        preimage_univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      simpa using h2
  rw [← lintegral_map hF hX, hmeas, lintegral_map hF hX']
  exact lintegral_withDensity_eq_lintegral_mul _ hLh (hF.comp hX')

end IGBlueprint.Lib.N30_3Fin
