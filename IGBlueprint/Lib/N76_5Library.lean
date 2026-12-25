import IGBlueprint.Lib.N76_5Mark

/-! The Poisson law with a finite intensity `M`: its uniqueness and its Mecke formula.  The law is
`e^{-m} Σ_k (1/k!) M^{⊗k}`, pushed forward to counting measures, `m` being the mass of `M`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Nat Classical

namespace IGBlueprint.N765

variable {X : Type*} [MeasurableSpace X]

/-- The counting measure of the points `y i`. -/
def pointConfig (k : ℕ) (y : Fin k → X) : Measure X := ∑ i, Measure.dirac (y i)

theorem pointConfig_apply (k : ℕ) (y : Fin k → X) {s : Set X} (hs : MeasurableSet s) :
    pointConfig k y s = ∑ i, s.indicator 1 (y i) := by
  rw [pointConfig, Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Measure.dirac_apply' _ hs

theorem measurable_pointConfig (k : ℕ) : Measurable (pointConfig (X := X) k) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [pointConfig_apply k _ hs]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator hs).comp (measurable_pi_apply i)

theorem pointConfig_univ_lt_top (k : ℕ) (y : Fin k → X) : pointConfig k y univ < ⊤ := by
  rw [pointConfig_apply k y .univ]
  simp

/-- The weight of the configurations of `k` points. -/
def countWeight (M : Measure X) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(M univ).toReal)) * (k ! : ℝ≥0∞)⁻¹

/-- The law of the Poisson configuration of intensity `M`. -/
def pointLaw (M : Measure X) : Measure (Measure X) :=
  Measure.sum fun k => countWeight M k • (Measure.pi fun _ : Fin k => M).map (pointConfig k)

theorem lintegral_pointLaw (M : Measure X) {G : Measure X → ℝ≥0∞}
    (hG : ∀ k, AEMeasurable G ((Measure.pi fun _ : Fin k => M).map (pointConfig k))) :
    ∫⁻ N, G N ∂pointLaw M =
      ∑' k, countWeight M k * ∫⁻ y, G (pointConfig k y) ∂Measure.pi fun _ : Fin k => M := by
  rw [pointLaw, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_map' (hG k) (measurable_pointConfig k).aemeasurable,
    smul_eq_mul]

theorem ae_finite_pointLaw (M : Measure X) : ∀ᵐ N ∂pointLaw M, N univ < ⊤ := by
  rw [pointLaw, Measure.ae_sum_iff]
  intro k
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (measurable_pointConfig k).aemeasurable
    (measurableSet_lt (Measure.measurable_coe .univ) measurable_const)]
  exact ae_of_all _ fun y => pointConfig_univ_lt_top k y

theorem isProbabilityMeasure_pointLaw (M : Measure X) [IsFiniteMeasure M] :
    IsProbabilityMeasure (pointLaw M) := by
  constructor
  set m : ℝ := (M univ).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hM : M univ = ENNReal.ofReal m := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hterm : ∀ k : ℕ, (countWeight M k •
        (Measure.pi fun _ : Fin k => M).map (pointConfig k)) univ =
      ENNReal.ofReal (Real.exp (-m)) * ENNReal.ofReal (m ^ k / k !) := by
    intro k
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_pointConfig k) .univ,
      preimage_univ, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      countWeight, ← hm, hM, ← ENNReal.ofReal_pow hm0,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast k.factorial_pos), ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_assoc, mul_comm (k ! : ℝ≥0∞)⁻¹]
  have hs : HasSum (fun k : ℕ => m ^ k / k !) (Real.exp m) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp m
  rw [pointLaw, Measure.sum_apply _ .univ, tsum_congr hterm, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

theorem countWeight_succ (M : Measure X) (k : ℕ) :
    countWeight M (k + 1) * ((k : ℝ≥0∞) + 1) = countWeight M k := by
  unfold countWeight
  have h1 : ((k : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ≥0∞) + 1) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k,
    ENNReal.one_ne_top⟩
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
    ENNReal.mul_inv (Or.inl h1) (Or.inl h2), mul_assoc,
    mul_comm (((k : ℝ≥0∞) + 1)⁻¹ * _), ← mul_assoc ((k : ℝ≥0∞) + 1),
    ENNReal.mul_inv_cancel h1 h2, one_mul]

/-- **The Mecke formula** for the Poisson configuration of finite intensity `M`. -/
theorem mecke_pointLaw (M : Measure X) [IsFiniteMeasure M] : MeckeIdentity M (pointLaw M) := by
  intro F hF
  have hF1 : ∀ N : Measure X, Measurable fun x => F x N := fun N =>
    hF.comp (measurable_prodMk_right (y := N))
  have hin : ∀ (k : ℕ) (y : Fin k → X),
      ∫⁻ x, F x (pointConfig k y) ∂pointConfig k y = ∑ i, F (y i) (pointConfig k y) := by
    intro k y
    conv_lhs => arg 1; rw [pointConfig]
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => lintegral_dirac' _ (hF1 _)
  have hadd : Measurable fun p : X × Measure X => p.2 + Measure.dirac p.1 := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.add_apply]
    exact ((Measure.measurable_coe hs).comp measurable_snd).add
      ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp measurable_fst))
  have hH : Measurable fun p : X × Measure X => F p.1 (p.2 + Measure.dirac p.1) :=
    hF.comp (measurable_fst.prodMk hadd)
  have hm : ∀ k : ℕ, Measurable fun p : X × (Fin k → X) =>
      F p.1 (pointConfig k p.2 + Measure.dirac p.1) := fun k =>
    hH.comp (measurable_fst.prodMk ((measurable_pointConfig k).comp measurable_snd))
  set I : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ x, ∫⁻ z, F x (pointConfig k z + Measure.dirac x) ∂(Measure.pi fun _ : Fin k => M) ∂M
    with hI
  have hsplit : ∀ k : ℕ, ∫⁻ y, ∑ i, F (y i) (pointConfig (k + 1) y)
      ∂(Measure.pi fun _ : Fin (k + 1) => M) = ((k : ℝ≥0∞) + 1) * I k := by
    intro k
    have hmy : ∀ i : Fin (k + 1), Measurable fun y : Fin (k + 1) → X =>
        F (y i) (pointConfig (k + 1) y) := fun i =>
      hF.comp ((measurable_pi_apply i).prodMk (measurable_pointConfig _))
    have hone : ∀ i : Fin (k + 1), ∫⁻ y, F (y i) (pointConfig (k + 1) y)
        ∂(Measure.pi fun _ : Fin (k + 1) => M) = I k := by
      intro i
      have e := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => M) i
      have hc : ∀ y : Fin (k + 1) → X, F (y i) (pointConfig (k + 1) y) =
          (fun p : X × (Fin k → X) => F p.1 (pointConfig k p.2 + Measure.dirac p.1))
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) i y) := by
        intro y
        have h : pointConfig (k + 1) y =
            pointConfig k (fun j => y (i.succAbove j)) + Measure.dirac (y i) := by
          rw [pointConfig, pointConfig, Fin.sum_univ_succAbove _ i, add_comm]
        rw [h]
        rfl
      rw [lintegral_congr hc, e.lintegral_comp (hm k), lintegral_prod _ (hm k).aemeasurable]
    rw [lintegral_finsetSum _ fun i _ => hmy i, Finset.sum_congr rfl fun i _ => hone i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
  have hG : ∀ k : ℕ, AEMeasurable (fun N => ∫⁻ x, F x N ∂N)
      ((Measure.pi fun _ : Fin k => M).map (pointConfig k)) := by
    intro k
    have hcut : ∀ n : ℕ, Measurable fun N : Measure X => if N univ ≤ n then N else 0 := fun n =>
      Measurable.ite (measurableSet_le (Measure.measurable_coe .univ) measurable_const)
        measurable_id measurable_const
    let κ : ℕ → Kernel (Measure X) X := fun n => ⟨fun N => if N univ ≤ n then N else 0, hcut n⟩
    have hκ : ∀ n, IsFiniteKernel (κ n) := fun n => by
      refine ⟨⟨n, ENNReal.natCast_lt_top n, fun N => ?_⟩⟩
      change (if N univ ≤ n then N else 0) univ ≤ n
      split_ifs with h
      · exact h
      · simp
    have hG' : Measurable fun N : Measure X => ⨆ n, ∫⁻ x, F x N ∂(κ n N) := by
      refine Measurable.iSup fun n => ?_
      have := hκ n
      exact Measurable.lintegral_kernel_prod_right' (κ := κ n)
        (f := fun p : Measure X × X => F p.2 p.1) (hF.comp measurable_swap)
    refine ⟨_, hG', ?_⟩
    have hfin : ∀ᵐ N ∂(Measure.pi fun _ : Fin k => M).map (pointConfig k), N univ < ⊤ := by
      rw [ae_map_iff (measurable_pointConfig k).aemeasurable
        (measurableSet_lt (Measure.measurable_coe .univ) measurable_const)]
      exact ae_of_all _ fun y => pointConfig_univ_lt_top k y
    filter_upwards [hfin] with N hN
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hN.ne
    refine le_antisymm (le_iSup_of_le n ?_) (iSup_le fun j => ?_)
    · change _ ≤ ∫⁻ x, F x N ∂(if N univ ≤ n then N else 0)
      rw [ite_eq_left hn.le]
    · change ∫⁻ x, F x N ∂(if N univ ≤ j then N else 0) ≤ _
      split_ifs
      · exact le_rfl
      · simp
  have hR : ∀ x, ∫⁻ N, F x (N + Measure.dirac x) ∂pointLaw M = ∑' k, countWeight M k *
      ∫⁻ z, F x (pointConfig k z + Measure.dirac x) ∂Measure.pi fun _ : Fin k => M := fun x =>
    lintegral_pointLaw M fun k => (hH.comp (measurable_prodMk_left (x := x))).aemeasurable
  have hmx : ∀ k : ℕ, Measurable fun x =>
      ∫⁻ z, F x (pointConfig k z + Measure.dirac x) ∂Measure.pi fun _ : Fin k => M := fun k =>
    Measurable.lintegral_prod_right' (ν := Measure.pi fun _ : Fin k => M) (hm k)
  rw [lintegral_pointLaw M hG, lintegral_congr hR,
    lintegral_tsum fun k => ((hmx k).const_mul _).aemeasurable,
    tsum_eq_zero_add' ENNReal.summable]
  have h0 : countWeight M 0 * ∫⁻ y, ∫⁻ x, F x (pointConfig 0 y) ∂pointConfig 0 y
      ∂(Measure.pi fun _ : Fin 0 => M) = 0 := by
    have h : ∀ y : Fin 0 → X, ∫⁻ x, F x (pointConfig 0 y) ∂pointConfig 0 y = 0 := fun y => by
      rw [hin]
      simp
    rw [lintegral_congr h]
    simp
  rw [h0, zero_add]
  refine tsum_congr fun k => ?_
  rw [lintegral_congr (hin (k + 1)), hsplit, ← mul_assoc, countWeight_succ,
    lintegral_const_mul _ (hmx k)]

/-- The counts of disjoint sets under `pointLaw M` are independent Poisson variables. -/
theorem pointLaw_counts (M : Measure X) [IsFiniteMeasure M] {n : ℕ} (A : Fin n → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    (pointLaw M).map (fun (N : Measure X) (i : Fin n) => N (A i)) =
      (Measure.pi fun i => poissonMeasure (M (A i)).toNNReal).map
        fun (k : Fin n → ℕ) (i : Fin n) => (k i : ℝ≥0∞) := by
  have := isProbabilityMeasure_pointLaw M
  set T : Measure X → Fin n → ℝ := fun N i => (N (A i)).toReal with hTdef
  set κ : (Fin n → ℕ) → Fin n → ℝ := fun k i => (k i : ℝ) with hκdef
  have hT : Measurable T :=
    measurable_pi_iff.2 fun i => (Measure.measurable_coe (hA i)).ennreal_toReal
  have hκ : Measurable κ := measurable_of_countable _
  have key : (pointLaw M).map T =
      (Measure.pi fun i => poissonMeasure (M (A i)).toNNReal).map κ := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    set t : Fin n → ℝ := fun j => L (fun l => if j = l then 1 else 0) with ht
    have hL : ∀ v : Fin n → ℝ, L v = ∑ j, v j * t j := fun v => by
      have h := LinearMap.pi_apply_eq_sum_univ (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) v
      simpa [smul_eq_mul, ht] using h
    have hcont : Measurable fun v : Fin n → ℝ => Complex.exp (L v * Complex.I) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).measurable
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hT.aemeasurable hcont.aestronglyMeasurable,
      integral_map hκ.aemeasurable hcont.aestronglyMeasurable]
    have hgm : Measurable fun N => Complex.exp (L (T N) * Complex.I) := hcont.comp hT
    have hint : Integrable (fun N => Complex.exp (L (T N) * Complex.I)) (pointLaw M) :=
      Integrable.of_bound hgm.aestronglyMeasurable 1
        (ae_of_all _ fun N => (Complex.norm_exp_ofReal_mul_I _).le)
    set f : X → ℝ := fun x => ∑ j, t j * (A j).indicator (fun _ => (1 : ℝ)) x with hf
    set g : X → ℂ := fun x => Complex.exp (f x * Complex.I) with hg
    have hfm : Measurable f := Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator (hA j)).const_mul _
    have hg1 : Measurable g :=
      ((Complex.measurable_ofReal.comp hfm).mul_const _).cexp
    have hgi : Integrable g M := Integrable.of_bound hg1.aestronglyMeasurable 1
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    have hTy : ∀ (k : ℕ) (y : Fin k → X),
        Complex.exp (L (T (pointConfig k y)) * Complex.I) = ∏ r, g (y r) := by
      intro k y
      have h1 : ∀ j, T (pointConfig k y) j = ∑ r, (A j).indicator (fun _ => (1 : ℝ)) (y r) := by
        intro j
        change (pointConfig k y (A j)).toReal = _
        rw [pointConfig_apply k y (hA j), ENNReal.toReal_sum fun r _ => by
          by_cases h : y r ∈ A j <;> simp [h]]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : y r ∈ A j <;> simp [h]
      have h2 : L (T (pointConfig k y)) = ∑ r, f (y r) := by
        rw [hL]
        simp_rw [h1, Finset.sum_mul, hf]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h2, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hterm : ∀ k : ℕ,
        ∫ N, Complex.exp (L (T N) * Complex.I)
          ∂(countWeight M k • (Measure.pi fun _ : Fin k => M).map (pointConfig k)) =
        (Real.exp (-(M univ).toReal) : ℂ) * ((∫ x, g x ∂M) ^ k / k !) := by
      intro k
      rw [integral_smul_measure,
        integral_map (measurable_pointConfig k).aemeasurable hgm.aestronglyMeasurable,
        integral_congr_ae (ae_of_all _ (hTy k)), integral_fintype_prod_eq_pow g,
        Fintype.card_fin, countWeight, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Complex.real_smul]
      push_cast
      ring
    have hser : HasSum (fun k : ℕ => (∫ x, g x ∂M) ^ k / k !) (Complex.exp (∫ x, g x ∂M)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have hsub : (∫ x, g x ∂M) - ((M univ).toReal : ℂ) =
        ∑ j, ((M (A j)).toReal : ℂ) * (Complex.exp (t j * Complex.I) - 1) := by
      have hpt : ∀ x, g x - 1 =
          ∑ j, (A j).indicator (fun _ => Complex.exp (t j * Complex.I) - 1) x := by
        intro x
        by_cases h : ∃ j, x ∈ A j
        · obtain ⟨j0, hj0⟩ := h
          have hne : ∀ j, j ≠ j0 → x ∉ A j := fun j hj hx =>
            Set.disjoint_left.1 (hd hj) hx hj0
          have hfx : f x = t j0 := by
            change ∑ j, t j * (A j).indicator (fun _ => (1 : ℝ)) x = t j0
            rw [Finset.sum_eq_single j0 (fun j _ hj => by
              rw [indicator_of_notMem (hne j hj), mul_zero]) (by simp),
              indicator_of_mem hj0, mul_one]
          rw [Finset.sum_eq_single j0 (fun j _ hj => indicator_of_notMem (hne j hj) _) (by simp),
            indicator_of_mem hj0]
          simp only [hg, hfx]
        · push Not at h
          have hfx : f x = 0 := by
            change ∑ j, t j * (A j).indicator (fun _ => (1 : ℝ)) x = 0
            exact Finset.sum_eq_zero fun j _ => by rw [indicator_of_notMem (h j), mul_zero]
          rw [Finset.sum_eq_zero fun j _ => indicator_of_notMem (h j) _]
          simp [hg, hfx]
      have h1 : ∫ x, (g x - 1) ∂M = (∫ x, g x ∂M) - ((M univ).toReal : ℂ) := by
        rw [integral_sub hgi (integrable_const _), integral_const, measureReal_def,
          Complex.real_smul, mul_one]
      rw [← h1, integral_congr_ae (ae_of_all _ hpt),
        integral_finsetSum _ fun j _ => (integrable_const _).indicator (hA j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator_const _ (hA j), measureReal_def, Complex.real_smul]
    have hleft : ∫ N, Complex.exp (L (T N) * Complex.I) ∂pointLaw M =
        Complex.exp (∑ j, ((M (A j)).toReal : ℂ) * (Complex.exp (t j * Complex.I) - 1)) := by
      conv_lhs => rw [pointLaw]
      rw [integral_sum_measure (by rw [← pointLaw]; exact hint), tsum_congr hterm, tsum_mul_left,
        hser.tsum_eq, ← hsub, Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf
    have hright : ∀ k : Fin n → ℕ, Complex.exp (L (κ k) * Complex.I) =
        ∏ j, Complex.exp ((t j : ℂ) * ((k j : ℝ) : ℂ) * Complex.I) := by
      intro k
      rw [hL, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      simp only [hκdef]
      push_cast
      ring
    rw [hleft, integral_congr_ae (ae_of_all _ hright),
      integral_fintype_prod_eq_prod
        (f := fun (j : Fin n) (m : ℕ) => Complex.exp ((t j : ℂ) * ((m : ℝ) : ℂ) * Complex.I)),
      Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h := charFun_map_cast_poissonMeasure (M (A j)).toNNReal (t j)
    rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable
      (by fun_prop)] at h
    rw [h]
    rfl
  have hae : (fun (N : Measure X) (i : Fin n) => N (A i)) =ᵐ[pointLaw M]
      (fun (v : Fin n → ℝ) (i : Fin n) => ENNReal.ofReal (v i)) ∘ T := by
    filter_upwards [ae_finite_pointLaw M] with N hN
    funext i
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hN.ne (measure_mono (subset_univ _)))).symm
  have hof : Measurable fun (v : Fin n → ℝ) (i : Fin n) => ENNReal.ofReal (v i) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).ennreal_ofReal
  rw [Measure.map_congr hae, ← Measure.map_map hof hT, key, Measure.map_map hof hκ]
  congr 1
  funext k i
  exact ENNReal.ofReal_natCast _

/-- Two laws of random measures which agree on the joint counts of disjoint sets are equal. -/
theorem ext_of_disjoint_counts {L L' : Measure (Measure X)} [IsProbabilityMeasure L]
    [IsProbabilityMeasure L']
    (h : ∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) →
      Pairwise (Function.onFun Disjoint B) →
      L.map (fun (N : Measure X) (i : Fin m) => N (B i)) =
        L'.map (fun (N : Measure X) (i : Fin m) => N (B i))) : L = L' := by
  have hcm : ∀ {ι : Type} (s : ι → Set X), (∀ i, MeasurableSet (s i)) →
      Measurable fun (N : Measure X) (i : ι) => N (s i) := fun s hs =>
    measurable_pi_iff.2 fun i => Measure.measurable_coe (hs i)
  have hfam : ∀ (n : ℕ) (s : Fin n → Set X), (∀ i, MeasurableSet (s i)) →
      L.map (fun (N : Measure X) (i : Fin n) => N (s i)) =
        L'.map (fun (N : Measure X) (i : Fin n) => N (s i)) := by
    intro n s hs
    set B : (Fin n → Bool) → Set X := fun σ => {x | ∀ i, (x ∈ s i ↔ σ i = true)} with hB
    have hBm : ∀ σ, MeasurableSet (B σ) := fun σ => by
      have : B σ = ⋂ i, if σ i = true then s i else (s i)ᶜ := by
        ext x
        simp only [hB, mem_ofPred_eq, mem_iInter]
        refine forall_congr' fun i => ?_
        cases σ i <;> simp
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      split_ifs
      · exact hs i
      · exact (hs i).compl
    have hBd : Pairwise (Function.onFun Disjoint B) := fun σ τ hne =>
      Set.disjoint_left.2 fun x hσ hτ => hne <| funext fun i =>
        Bool.eq_iff_iff.2 ((hσ i).symm.trans (hτ i))
    have hU : ∀ i, s i = ⋃ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => σ i = true), B σ := by
      intro i
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
      constructor
      · intro hx
        exact ⟨fun j => decide (x ∈ s j), by simpa using hx, fun j => by simp⟩
      · rintro ⟨σ, hσ, hx⟩
        exact (hx i).2 hσ
    set e : Fin (Fintype.card (Fin n → Bool)) ≃ (Fin n → Bool) := (Fintype.equivFin _).symm with he
    set S : (Fin (Fintype.card (Fin n → Bool)) → ℝ≥0∞) → Fin n → ℝ≥0∞ := fun v i =>
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => σ i = true), v (e.symm σ) with hS
    have hSm : Measurable S :=
      measurable_pi_iff.2 fun i => Finset.measurable_sum _ fun σ _ => measurable_pi_apply _
    have hcomp : (fun (N : Measure X) (i : Fin n) => N (s i)) =
        S ∘ fun N j => N (B (e j)) := by
      funext N i
      simp only [hS, Function.comp_apply, Equiv.apply_symm_apply]
      conv_lhs => rw [hU i]
      exact measure_biUnion_finset (fun σ _ τ _ hne => hBd hne) fun σ _ => hBm σ
    have hbm := hcm (fun j => B (e j)) fun j => hBm _
    rw [hcomp, ← Measure.map_map hSm hbm, ← Measure.map_map hSm hbm,
      h _ (fun j => B (e j)) (fun j => hBm _) fun j k hjk => hBd fun c => hjk (e.injective c)]
  set Φ : Measure X → ({s : Set X // MeasurableSet s} → ℝ≥0∞) := fun N s => N s.1 with hΦdef
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun s => Measure.measurable_coe s.2
  have hfin : ∀ J : Finset {s : Set X // MeasurableSet s},
      (L.map Φ).map J.restrict = (L'.map Φ).map J.restrict := by
    intro J
    set e : Fin J.card ≃ J := J.equivFin.symm with he
    set R : (Fin J.card → ℝ≥0∞) → J → ℝ≥0∞ := fun v j => v (e.symm j) with hR
    have hRm : Measurable R := measurable_pi_iff.2 fun j => measurable_pi_apply _
    have hcomp : J.restrict ∘ Φ = R ∘ fun N i => N (e i).1.1 := by
      funext N j
      simp only [hR, Function.comp_apply, Equiv.apply_symm_apply]
      rfl
    have hsm := hcm (fun i => (e i).1.1) fun i => (e i).1.2
    have hres : Measurable (J.restrict (π := fun _ : {s : Set X // MeasurableSet s} => ℝ≥0∞)) :=
      Finset.measurable_restrict J
    rw [Measure.map_map hres hΦ, Measure.map_map hres hΦ, hcomp, ← Measure.map_map hRm hsm,
      ← Measure.map_map hRm hsm, hfam _ _ fun i => (e i).1.2]
  have hmap : L.map Φ = L'.map Φ :=
    IsProjectiveLimit.unique (P := fun J => (L'.map Φ).map J.restrict) hfin fun _ => rfl
  have hcomap : (Measure.instMeasurableSpace : MeasurableSpace (Measure X)) ≤
      MeasurableSpace.comap Φ MeasurableSpace.pi := by
    refine iSup₂_le fun s hs => ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(fun v => v ⟨s, hs⟩) ⁻¹' u, measurable_pi_apply (⟨s, hs⟩ : {s : Set X // MeasurableSet s})
      hu, rfl⟩
  refine Measure.ext fun S hS => ?_
  obtain ⟨U, hU, rfl⟩ := hcomap S hS
  rw [← Measure.map_apply hΦ hU, ← Measure.map_apply hΦ hU, hmap]

/-- **Uniqueness** of the Poisson configuration of finite intensity `M`. -/
theorem poissonUnique_pointLaw (M : Measure X) [IsFiniteMeasure M] :
    PoissonUnique M (pointLaw M) := by
  intro L hL hc
  have := isProbabilityMeasure_pointLaw M
  refine ext_of_disjoint_counts fun n A hA hd => ?_
  rw [hc n A hA hd fun i => measure_ne_top M _, pointLaw_counts M A hA hd]

/-- Uniqueness of the Poisson law and the Mecke formula, for finite intensities. -/
theorem library_poisson : LibraryPoisson := fun M _hM =>
  ⟨pointLaw M, poissonUnique_pointLaw M, mecke_pointLaw M⟩

end IGBlueprint.N765
