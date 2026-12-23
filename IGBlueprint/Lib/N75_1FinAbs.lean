import IGBlueprint.Lib.N73_1FinMix

/-!
# Node 75.1: a symmetric law with a density in `L²`

`l2_dom`: a measure below the image of a weighted law has a density in `L²` for the image law. `sym_dom`: from a law whose image is kept by an
involution, and a weight which is almost kept on an event, a symmetric law with such a density.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N73_1Fin

variable {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C]

theorem young (a b : ℝ≥0∞) : a*b ≤ a^2/2 + 2*b^2 := by
  rcases le_total b (a/2) with h | h
  · refine le_trans ?_ le_self_add
    calc a*b ≤ a*(a/2) := by gcongr
      _ = a^2/2 := by rw [sq, mul_div_assoc]
  · refine le_trans ?_ le_add_self
    have h2 : a ≤ 2*b := by
      have := (ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).1 h
      rwa [mul_comm] at this
    calc a*b ≤ 2*b*b := by gcongr
      _ = 2*b^2 := by ring

theorem absorb {x y : ℝ≥0∞} (hx : x ≠ ⊤) (h : x ≤ x/2 + 2*y) : x ≤ 4*y := by
  have h1 : x/2 + x/2 ≤ x/2 + 2*y := by rwa [ENNReal.add_halves]
  have h2 := (ENNReal.add_le_add_iff_left (ENNReal.div_ne_top hx two_ne_zero)).1 h1
  have h3 := (ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).1 h2
  calc x ≤ 2*y*2 := h3
    _ = 4*y := by ring

/-- **The density in `L²`.** -/
theorem l2_dom {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → C} (hφ : Measurable φ) {g : Ω → ℝ≥0∞} (hg : Measurable g)
    {V : Measure C} [IsFiniteMeasure V] {c M : ℝ≥0∞} (hV : V ≤ c • (P.withDensity g).map φ) (hM : ∫⁻ x, g x^2 ∂P ≤ M) :
    ∃ f : C → ℝ≥0∞, Measurable f ∧ V = (P.map φ).withDensity f ∧ ∫⁻ x, f x^2 ∂P.map φ ≤ 4*(c^2*M) := by
  haveI : IsProbabilityMeasure (P.map φ) := prob_map hφ.aemeasurable
  have hac : V ≪ P.map φ :=
    (Measure.absolutelyContinuous_of_le hV).trans ((Measure.smul_absolutelyContinuous).trans ((withDensity_absolutelyContinuous _ _).map hφ))
  set f := V.rnDeriv (P.map φ)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have he : (P.map φ).withDensity f = V := Measure.withDensity_rnDeriv_eq _ _ hac
  refine ⟨f, hf, he.symm, ?_⟩
  have hfk (k : ℕ) : Measurable fun x => min (f x) (k : ℝ≥0∞) := hf.min measurable_const
  have key (k : ℕ) : ∫⁻ x, (min (f x) k)^2 ∂P.map φ ≤ 4*(c^2*M) := by
    refine absorb (ne_top_of_le_ne_top (b := (k : ℝ≥0∞)^2) (by finiteness) ?_) ?_
    · refine (lintegral_mono fun x => pow_le_pow_left' (min_le_right _ _) 2).trans ?_
      simp
    · calc ∫⁻ x, (min (f x) k)^2 ∂P.map φ ≤ ∫⁻ x, f x * min (f x) k ∂P.map φ := by
            refine lintegral_mono fun x => ?_
            rw [sq]
            exact mul_le_mul_left (min_le_left _ _) _
        _ = ∫⁻ x, min (f x) k ∂V := by
            conv_rhs => rw [← he]
            rw [lintegral_withDensity_eq_lintegral_mul _ hf (hfk k)]
            rfl
        _ ≤ c * ∫⁻ x, min (f x) k ∂(P.withDensity g).map φ :=
            (lintegral_mono' hV le_rfl).trans_eq (lintegral_smul_measure _ _)
        _ = c * ∫⁻ y, g y * min (f (φ y)) k ∂P := by
            rw [lintegral_map (hfk k) hφ]
            exact congrArg (c * ·) (lintegral_withDensity_eq_lintegral_mul _ hg ((hfk k).comp hφ))
        _ = ∫⁻ y, min (f (φ y)) k * (c * g y) ∂P := by
            refine (lintegral_const_mul _ (hg.mul ((hfk k).comp hφ))).symm.trans (lintegral_congr fun y => ?_)
            show c * (g y * min (f (φ y)) k) = _
            ring
        _ ≤ ∫⁻ y, ((min (f (φ y)) k)^2/2 + 2*(c*g y)^2) ∂P := lintegral_mono fun y => young _ _
        _ = (∫⁻ x, (min (f x) k)^2 ∂P.map φ)/2 + 2*(c^2*∫⁻ y, g y^2 ∂P) := by
            have h1 : Measurable fun y => (min (f (φ y)) (k : ℝ≥0∞))^2 := ((hfk k).comp hφ).pow_const 2
            rw [lintegral_add_left (h1.div_const 2), lintegral_map ((hfk k).pow_const 2) hφ]
            simp only [div_eq_mul_inv]
            rw [lintegral_mul_const _ h1, lintegral_const_mul _ ((hg.const_mul c).pow_const 2)]
            simp only [mul_pow]
            rw [lintegral_const_mul _ (hg.pow_const 2)]
        _ ≤ (∫⁻ x, (min (f x) k)^2 ∂P.map φ)/2 + 2*(c^2*M) := by gcongr
  have hlim (x : C) : f x^2 = ⨆ k : ℕ, (min (f x) k)^2 := by
    refine le_antisymm ?_ (iSup_le fun k => pow_le_pow_left' (min_le_left _ _) 2)
    by_cases hx : f x = ⊤
    · have : (⨆ k : ℕ, (min (f x) (k : ℝ≥0∞))^2) = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
        obtain ⟨k, hk⟩ := exists_nat_ge (max r 1)
        refine le_trans ?_ (le_iSup _ k)
        rw [hx, min_eq_right le_top]
        have h1 : (1 : ℝ≥0) ≤ k := (le_max_right _ _).trans hk
        have h2 : r ≤ (k : ℝ≥0)^2 := ((le_max_left _ _).trans hk).trans (le_self_pow₀ h1 two_ne_zero)
        exact_mod_cast h2
      rw [this]; exact le_top
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hx
      refine le_trans ?_ (le_iSup _ k)
      rw [min_eq_left hk.le]
  simp only [hlim]
  rw [lintegral_iSup (fun k => (hfk k).pow_const 2) fun i j hij x => pow_le_pow_left' (min_le_min le_rfl (Nat.cast_le.2 hij)) 2]
  exact iSup_le key

/-- The coupling of a law with a law whose image is the reflected one. -/
theorem coupling {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → C} (hφ : Measurable φ) {J : C → C} (hJ : Measurable J)
    (hinv : (P.map φ).map J = P.map φ) {K : Kernel C Ω} [IsMarkovKernel K] (hK : Disint P φ K) :
    (mix P K (hJ.comp hφ)).map (fun x => ((J ∘ φ) x.1, x.2)) = P.map fun a => (φ a, a) := by
  rw [mix_map_state, ← Measure.map_map hJ hφ, hinv]
  exact hK

theorem coupling_snd {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → C} (hφ : Measurable φ) {J : C → C} (hJ : Measurable J)
    (hinv : (P.map φ).map J = P.map φ) {K : Kernel C Ω} [IsMarkovKernel K] (hK : Disint P φ K) :
    (mix P K (hJ.comp hφ)).map Prod.snd = P := by
  have h := congrArg (fun M => M.map Prod.snd) (coupling hφ hJ hinv hK)
  rw [Measure.map_map measurable_snd (measurable_pull (hJ.comp hφ)), Measure.map_map measurable_snd (measurable_graph hφ)] at h
  exact h.trans Measure.map_id

theorem coupling_ae [MeasurableEq C] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → C} (hφ : Measurable φ) {J : C → C} (hJ : Measurable J)
    (hinv : (P.map φ).map J = P.map φ) {K : Kernel C Ω} [IsMarkovKernel K] (hK : Disint P φ K) :
    ∀ᵐ x ∂mix P K (hJ.comp hφ), φ x.2 = J (φ x.1) := by
  have hm : MeasurableSet {y : C × Ω | φ y.2 = y.1} := measurableSet_eq_fun (hφ.comp measurable_snd) measurable_fst
  have h : ∀ᵐ y ∂P.map fun a => (φ a, a), φ y.2 = y.1 := (ae_map_iff (measurable_graph hφ).aemeasurable hm).2 (ae_of_all _ fun _ => rfl)
  rw [← coupling hφ hJ hinv hK] at h
  exact (ae_map_iff (measurable_pull (hJ.comp hφ)).aemeasurable hm).1 h

/-- **The symmetric law.** -/
theorem sym_dom [MeasurableEq C] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → C} (hφ : Measurable φ) {J : C → C} (hJ : Measurable J)
    (hJJ : ∀ c, J (J c) = c) (hinv : (P.map φ).map J = P.map φ) {K : Kernel C Ω} [IsMarkovKernel K] (hK : Disint P φ K)
    {z g : Ω → ℝ≥0∞} (hz : Measurable z) (hg : Measurable g) [IsProbabilityMeasure (P.withDensity z)] {M : ℝ≥0∞} (hMt : M ≠ ⊤)
    (hM : ∫⁻ x, g x^2 ∂P.withDensity z ≤ M) {G : Set Ω} (hG : MeasurableSet G) {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂mix P K (hJ.comp hφ), x.1 ∈ G → z x.1*g x.1 ≤ c*(z x.2*g x.2)) {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (hGm : δ ≤ ∫⁻ x in G, g x ∂P.withDensity z) :
    ∃ Q : Measure C, IsProbabilityMeasure Q ∧ Q.map J = Q ∧ ∃ f : C → ℝ≥0∞, Measurable f ∧ Q = ((P.withDensity z).map φ).withDensity f ∧
      ∫⁻ x, f x^2 ∂(P.withDensity z).map φ ≤ (δ⁻¹)^2*(4*((1+c)^2*M)) := by
  set Pz := P.withDensity z
  set W := (Pz.withDensity g).map φ with hW
  have hzg : Pz.withDensity g = P.withDensity fun x => z x*g x := (withDensity_mul _ hz hg).symm
  have hzgm : Measurable fun x => z x*g x := hz.mul hg
  set V := ((Pz.withDensity g).restrict G).map φ with hV
  have hfin : ∫⁻ x, g x ∂Pz ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := 1+M) (by finiteness) ?_
    calc ∫⁻ x, g x ∂Pz ≤ ∫⁻ x, (1+g x^2) ∂Pz := lintegral_mono fun x => by
          rcases le_total (g x) 1 with h | h
          · exact h.trans le_self_add
          · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
      _ = 1 + ∫⁻ x, g x^2 ∂Pz := by rw [lintegral_add_left measurable_const]; simp
      _ ≤ 1+M := by gcongr
  haveI : IsFiniteMeasure (Pz.withDensity g) := isFiniteMeasure_withDensity hfin
  have hV1 : V ≤ W := Measure.map_mono Measure.restrict_le_self hφ
  have hV2 : V ≤ c • W.map J := by
    refine Measure.le_iff.2 fun S hS => ?_
    have m1 : MeasurableSet (φ ⁻¹' S ∩ G) := (hφ hS).inter hG
    have m2 : MeasurableSet (φ ⁻¹' (J ⁻¹' S)) := hφ (hJ hS)
    have i1 : Measurable ((φ ⁻¹' S ∩ G).indicator fun x => z x*g x) := hzgm.indicator m1
    have i2 : Measurable ((φ ⁻¹' (J ⁻¹' S)).indicator fun x => z x*g x) := hzgm.indicator m2
    rw [hV, Measure.map_apply hφ hS, Measure.restrict_apply (hφ hS), Measure.smul_apply, smul_eq_mul, Measure.map_apply hJ hS, hW,
      Measure.map_apply hφ (hJ hS), hzg, withDensity_apply _ m1, withDensity_apply _ m2, ← lintegral_indicator m1, ← lintegral_indicator m2]
    have e1 : ∫⁻ x, (φ ⁻¹' S ∩ G).indicator (fun x => z x*g x) x ∂P =
        ∫⁻ x, (φ ⁻¹' S ∩ G).indicator (fun x => z x*g x) x.1 ∂mix P K (hJ.comp hφ) := by
      conv_lhs => rw [← mix_fst (ν := P) (K := K) (hζ := hJ.comp hφ)]
      exact lintegral_map i1 measurable_fst
    have e2 : ∫⁻ x, (φ ⁻¹' (J ⁻¹' S)).indicator (fun x => z x*g x) x ∂P =
        ∫⁻ x, (φ ⁻¹' (J ⁻¹' S)).indicator (fun x => z x*g x) x.2 ∂mix P K (hJ.comp hφ) := by
      conv_lhs => rw [← coupling_snd hφ hJ hinv hK]
      exact lintegral_map i2 measurable_snd
    rw [e1, e2]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_const_mul c (i2.comp measurable_snd)).le
    filter_upwards [hc, coupling_ae hφ hJ hinv hK] with x h1 h2
    by_cases hx : x.1 ∈ φ ⁻¹' S ∩ G
    · have hx2 : x.2 ∈ φ ⁻¹' (J ⁻¹' S) := by
        show J (φ x.2) ∈ S
        rw [h2, hJJ]; exact hx.1
      have h3 : (φ ⁻¹' (J ⁻¹' S)).indicator (fun x => z x*g x) x.2 = z x.2*g x.2 := indicator_of_mem hx2 _
      simp only [Function.comp_apply]
      rw [indicator_of_mem hx, h3]
      exact h1 hx.2
    · rw [indicator_of_notMem hx]; exact zero_le
  have hJJm (N : Measure C) : (N.map J).map J = N := by
    rw [Measure.map_map hJ hJ, show J ∘ J = id from funext hJJ, Measure.map_id]
  set R := V + V.map J with hR
  have hR1 : R ≤ (1+c) • W := by
    rw [add_smul, one_smul]
    refine add_le_add hV1 ((Measure.map_mono hV2 hJ).trans_eq ?_)
    rw [Measure.map_smul _ hJ.aemeasurable, hJJm]
  have hRJ : R.map J = R := by rw [hR, Measure.map_add _ _ hJ, hJJm, add_comm]
  obtain ⟨f, hf, hfe, hf2⟩ := l2_dom hφ hg hR1 hM
  have hm : δ ≤ R univ := by
    refine hGm.trans (le_trans (le_of_eq ?_) (Measure.le_add_right le_rfl univ))
    rw [hV, Measure.map_apply hφ MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, withDensity_apply _ hG]
  have hm0 : R univ ≠ 0 := fun h => hδ (le_zero_iff.1 (h ▸ hm))
  have hmt : R univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨(R univ)⁻¹ • R, ⟨?_⟩, ?_, fun x => (R univ)⁻¹*f x, hf.const_mul _, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hmt]
  · rw [Measure.map_smul _ hJ.aemeasurable, hRJ]
  · exact (congrArg (fun N => (R univ)⁻¹ • N) hfe).trans (withDensity_smul _ hf).symm
  · simp only [mul_pow]
    rw [lintegral_const_mul _ (hf.pow_const 2)]
    gcongr

end IGBlueprint.Lib.N75_1Fin
