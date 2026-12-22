import IGBlueprint.Lib.N22_1FinMeas

/-! # Node 24.3: conditional characters and a change of measure

`orth`: if the squared conditional expectations of a bounded variable at a decreasing sequence of
σ-algebras converge to that at `𝒢₀`, then its conditional expectations given `𝒢₀` and events of the
intersection agree. `tilt`: a conditional expectation is not changed by the density
`1 + (1_A - P(A | 𝒢₀))/2`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N24_3Fin

variable {Ω : Type} {𝒢 𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J]

theorem bdd_int {W : Ω → ℂ} {c : ℝ} (hW : AEStronglyMeasurable W J) (hb : ∀ᵐ x ∂J, ‖W x‖ ≤ c) : Integrable W J :=
  Integrable.of_bound hW c hb

/-- Taking out what is known, in integrated form. -/
theorem pull (hm : 𝒢 ≤ mΩ) {W Y : Ω → ℂ} {c d : ℝ} (hW : StronglyMeasurable[𝒢] W)
    (hWb : ∀ᵐ x ∂J, ‖W x‖ ≤ c) (hY : AEStronglyMeasurable[mΩ] Y J) (hYb : ∀ᵐ x ∂J, ‖Y x‖ ≤ d) :
    ∫ x, W x*Y x ∂J = ∫ x, W x*(J[Y|𝒢]) x ∂J := by
  have hWm := (hW.mono hm).aestronglyMeasurable (μ := J)
  have hi : Integrable (fun x => W x*Y x) J := (bdd_int hY hYb).bdd_mul hWm hWb
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := J) (.mul ℝ ℂ) hW hi (bdd_int hY hYb)
  rw [← integral_condExp hm]
  exact integral_congr_ae h1

theorem norm_le_sq (x : ℂ) {ε : ℝ} (hε : 0 < ε) : ‖x‖ ≤ ε/2 + ‖x‖^2/(2*ε) := by
  have : ε/2 + ‖x‖^2/(2*ε) - ‖x‖ = (‖x‖-ε)^2/(2*ε) := by field_simp; ring
  have h2 : 0 ≤ (‖x‖-ε)^2/(2*ε) := by positivity
  linarith

theorem orth {𝒢 : ℕ → MeasurableSpace Ω} (h₀ : 𝒢₀ ≤ mΩ) (h : ∀ n, 𝒢 n ≤ mΩ) (h0n : ∀ n, 𝒢₀ ≤ 𝒢 n)
    {Y : Ω → ℂ} (hY : AEStronglyMeasurable[mΩ] Y J) (hYb : ∀ᵐ x ∂J, ‖Y x‖ ≤ 1) (hZ : ∀ᵐ x ∂J, ‖(J[Y|𝒢₀]) x‖ ≤ 1)
    (hZn : ∀ n, ∀ᵐ x ∂J, ‖(J[Y|𝒢 n]) x‖ ≤ 1)
    (hL : Tendsto (fun n => ∫ x, ‖(J[Y|𝒢 n]) x‖^2 ∂J) atTop (𝓝 (∫ x, ‖(J[Y|𝒢₀]) x‖^2 ∂J))) {A S : Set Ω}
    (hA : ∀ n, MeasurableSet[𝒢 n] A) (hS : MeasurableSet[𝒢₀] S) :
    ∫ x in S ∩ A, Y x ∂J = ∫ x in S ∩ A, (J[Y|𝒢₀]) x ∂J := by
  set Z := J[Y|𝒢₀]
  have hZm : StronglyMeasurable[𝒢₀] Z := stronglyMeasurable_condExp
  have hZa := (hZm.mono h₀).aestronglyMeasurable (μ := J)
  have hYi := bdd_int hY hYb
  have hcm : StronglyMeasurable[𝒢₀] (fun x => (starRingEnd ℂ) (Z x)) := Complex.continuous_conj.comp_stronglyMeasurable hZm
  have hcb : ∀ᵐ x ∂J, ‖(starRingEnd ℂ) (Z x)‖ ≤ 1 := by filter_upwards [hZ] with x hx; rwa [RCLike.norm_conj]
  -- the squared distance
  have hD : ∀ n, ∫ x, ‖(J[Y|𝒢 n]) x - Z x‖^2 ∂J = (∫ x, ‖(J[Y|𝒢 n]) x‖^2 ∂J) - ∫ x, ‖Z x‖^2 ∂J := fun n => by
    set W := J[Y|𝒢 n] with hW
    have hWa : AEStronglyMeasurable W J := (stronglyMeasurable_condExp.mono (h n)).aestronglyMeasurable
    have e1 : ∫ x, (starRingEnd ℂ) (Z x)*W x ∂J = ∫ x, (starRingEnd ℂ) (Z x)*Z x ∂J := by
      rw [pull h₀ hcm hcb hWa (hZn n)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_condExp_of_le (μ := J) (f := Y) (h0n n) (h n)] with x hx
      rw [hW,hx]
    have i1 : Integrable (fun x => (starRingEnd ℂ) (Z x)*W x) J := (bdd_int hWa (hZn n)).bdd_mul (hcm.mono h₀).aestronglyMeasurable hcb
    have i2 : Integrable (fun x => (starRingEnd ℂ) (Z x)*Z x) J := (bdd_int hZa hZ).bdd_mul (hcm.mono h₀).aestronglyMeasurable hcb
    have e2 : ∫ x, ((starRingEnd ℂ) (Z x)*W x).re ∂J = ∫ x, ‖Z x‖^2 ∂J := by
      have := congrArg Complex.re e1
      rw [show (∫ x, (starRingEnd ℂ) (Z x)*W x ∂J).re = _ from (integral_re i1).symm,
        show (∫ x, (starRingEnd ℂ) (Z x)*Z x ∂J).re = _ from (integral_re i2).symm] at this
      refine Eq.trans this (integral_congr_ae (Eventually.of_forall fun x => ?_))
      show ((starRingEnd ℂ) (Z x)*Z x).re = _
      rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    have j1 : Integrable (fun x => ‖W x‖^2) J := Integrable.of_bound (hWa.norm.pow 2) 1 (by
      filter_upwards [hZn n] with x hx
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (norm_nonneg _) hx)
    have j2 : Integrable (fun x => ‖Z x‖^2) J := Integrable.of_bound (hZa.norm.pow 2) 1 (by
      filter_upwards [hZ] with x hx
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (norm_nonneg _) hx)
    have e3 : ∀ x, ‖W x - Z x‖^2 = ‖W x‖^2 + ‖Z x‖^2 - 2*((starRingEnd ℂ) (Z x)*W x).re := fun x => by
      rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
      congr 2; rw [mul_comm]
    have j3 : Integrable (fun x => 2*((starRingEnd ℂ) (Z x)*W x).re) J := i1.re.const_mul 2
    have j4 : Integrable (fun x => ‖W x‖^2 + ‖Z x‖^2) J := j1.add j2
    simp only [e3]
    rw [integral_sub j4 j3,integral_add j1 j2,integral_const_mul,e2]
    ring
  have hSA : MeasurableSet (S ∩ A) := (h₀ _ hS).inter (h 0 _ (hA 0))
  have hZi := bdd_int hZa hZ
  rw [← sub_eq_zero,← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have hb : ∀ n, ‖(∫ x in S ∩ A, Y x ∂J) - ∫ x in S ∩ A, Z x ∂J‖ ≤
      ε/2 + ((∫ x, ‖(J[Y|𝒢 n]) x‖^2 ∂J) - ∫ x, ‖Z x‖^2 ∂J)/(2*ε) := fun n => by
    have hWa : AEStronglyMeasurable (J[Y|𝒢 n]) J := (stronglyMeasurable_condExp.mono (h n)).aestronglyMeasurable
    have hWi := bdd_int hWa (hZn n)
    have hbd : ∀ᵐ x ∂J, ‖(J[Y|𝒢 n]) x - Z x‖ ≤ 2 := by
      filter_upwards [hZ,hZn n] with x h1 h2
      exact (norm_sub_le _ _).trans (by linarith)
    have hsq : Integrable (fun x => ‖(J[Y|𝒢 n]) x - Z x‖^2) J := Integrable.of_bound ((hWa.sub hZa).norm.pow 2) (2^2) (by
      filter_upwards [hbd] with x hx
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    rw [← setIntegral_condExp (h n) hYi ((h0n n _ hS).inter (hA n)),← integral_sub hWi.integrableOn hZi.integrableOn,← hD n]
    calc _ ≤ ∫ x in S ∩ A, ‖(J[Y|𝒢 n]) x - Z x‖ ∂J := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖(J[Y|𝒢 n]) x - Z x‖ ∂J := setIntegral_le_integral (hWi.sub hZi).norm (Eventually.of_forall fun x => norm_nonneg _)
      _ ≤ ∫ x, (ε/2 + ‖(J[Y|𝒢 n]) x - Z x‖^2/(2*ε)) ∂J :=
          integral_mono (hWi.sub hZi).norm ((integrable_const _).add (hsq.div_const _)) fun x => norm_le_sq _ hε
      _ = _ := by
          rw [integral_add (integrable_const _) (hsq.div_const _),integral_const,integral_div]
          simp
  have hlim : Tendsto (fun n => ε/2 + ((∫ x, ‖(J[Y|𝒢 n]) x‖^2 ∂J) - ∫ x, ‖Z x‖^2 ∂J)/(2*ε)) atTop (𝓝 (ε/2 + 0/(2*ε))) := by
    refine tendsto_const_nhds.add (Tendsto.div_const ?_ _)
    rw [← sub_self (∫ x, ‖Z x‖^2 ∂J)]
    exact hL.sub_const _
  have := ge_of_tendsto' hlim hb
  rw [zero_div,add_zero] at this
  linarith

omit mΩ in
theorem indicator_meas {β : Type} [MeasurableSpace β] [Zero β] {E : Set Ω} (hE : MeasurableSet[𝒢₀] E)
    (h1 : ∀ S, MeasurableSet[𝒢] S → MeasurableSet[𝒢₀] (S ∩ E)) {W : Ω → β} (hW : Measurable[𝒢] W) :
    Measurable[𝒢₀] (E.indicator W) := by
  intro B hB
  rw [indicator_preimage]
  refine MeasurableSet.union (h1 _ (hW hB)) (MeasurableSet.diff ?_ hE)
  exact (@measurable_const β Ω _ 𝒢₀ 0) hB

/-- Pulling out against a real factor. -/
theorem pullR (hm : 𝒢 ≤ mΩ) {W : Ω → ℂ} {c : ℝ} (hW : StronglyMeasurable[𝒢] W) (hWb : ∀ᵐ x ∂J, ‖W x‖ ≤ c)
    {q : Ω → ℝ} (hq : Integrable q J) (hqb : ∀ᵐ x ∂J, ‖q x‖ ≤ 1) : ∫ x, q x • W x ∂J = ∫ x, (J[q|𝒢]) x • W x ∂J := by
  have hWm := (hW.mono hm).aestronglyMeasurable (μ := J)
  have hi : Integrable (fun x => q x • W x) J := (bdd_int hWm hWb).bdd_smul 1 hq.aestronglyMeasurable hqb
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := J) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip hW hi hq
  rw [← integral_condExp hm]
  exact integral_congr_ae h1

variable (𝒢₀) in
/-- The clipped conditional probability. -/
def cp (Q : Measure Ω) (A : Set Ω) (x : Ω) : ℝ := max 0 (min 1 ((Q[A.indicator (fun _ => (1:ℝ))|𝒢₀]) x))

variable (𝒢₀) in
/-- The density. -/
def dn (Q : Measure Ω) (A : Set Ω) (x : Ω) : ℝ := 1 + (A.indicator (fun _ => (1:ℝ)) x - cp 𝒢₀ Q A x)/2

variable (𝒢₀) in
/-- The changed law. -/
def chg (Q : Measure Ω) (A : Set Ω) : Measure Ω := Q.withDensity fun x => ENNReal.ofReal (dn 𝒢₀ Q A x)

omit [IsProbabilityMeasure J] in
theorem cp_mem (A : Set Ω) (x : Ω) : cp 𝒢₀ J A x ∈ Icc 0 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_meas {Ω' : Type} [MeasurableSpace Ω'] {q : Ω' → ℝ} (hq : StronglyMeasurable q) :
    StronglyMeasurable fun x => max 0 (min 1 (q x)) :=
  (measurable_const.max (measurable_const.min hq.measurable)).stronglyMeasurable

omit [IsProbabilityMeasure J] in
theorem cp_meas (A : Set Ω) : StronglyMeasurable[𝒢₀] (cp 𝒢₀ J A) :=
  @clip_meas Ω 𝒢₀ _ stronglyMeasurable_condExp

theorem ind_int {A : Set Ω} (hA : MeasurableSet A) : Integrable (A.indicator fun _ => (1:ℝ)) J := (integrable_const _).indicator hA

omit mΩ in
theorem ind_mem (A : Set Ω) (x : Ω) : A.indicator (fun _ => (1:ℝ)) x ∈ Icc 0 1 := by
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]; exact ⟨zero_le_one,le_rfl⟩
  · rw [indicator_of_notMem h]; exact ⟨le_rfl,zero_le_one⟩

theorem cp_ae {A : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) :
    J[A.indicator (fun _ => (1:ℝ))|𝒢₀] =ᵐ[J] cp 𝒢₀ J A := by
  have h1 := condExp_mono (μ := J) (m := 𝒢₀) (integrable_zero Ω ℝ J) (ind_int hA) (Eventually.of_forall fun x => (ind_mem A x).1)
  have h2 := condExp_mono (μ := J) (m := 𝒢₀) (ind_int hA) (integrable_const (1:ℝ)) (Eventually.of_forall fun x => (ind_mem A x).2)
  rw [condExp_const hm] at h2
  filter_upwards [h1,h2] with x h1 h2
  rw [condExp_zero] at h1
  replace h1 : (0:ℝ) ≤ (J[A.indicator (fun _ => (1:ℝ))|𝒢₀]) x := h1
  unfold cp
  rw [min_eq_right h2,max_eq_right h1]

omit [IsProbabilityMeasure J] in
theorem dn_mem (A : Set Ω) (x : Ω) : dn 𝒢₀ J A x ∈ Icc (1/2) (3/2) := by
  have h1 := cp_mem (J := J) (𝒢₀ := 𝒢₀) A x
  have h2 := ind_mem A x
  unfold dn
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

omit [IsProbabilityMeasure J] in
theorem dn_meas {A : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) : StronglyMeasurable (dn 𝒢₀ J A) := by
  have h1 : Measurable (cp 𝒢₀ J A) := ((cp_meas A).mono hm).measurable
  have h2 : Measurable (A.indicator fun _ : Ω => (1:ℝ)) := measurable_const.indicator hA
  exact (measurable_const.add ((h2.sub h1).div_const 2)).stronglyMeasurable

omit [IsProbabilityMeasure J] in
/-- Integrals against the changed law. -/
theorem chg_integral {A : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) (f : Ω → ℂ) :
    ∫ x, f x ∂chg 𝒢₀ J A = ∫ x, dn 𝒢₀ J A x • f x ∂J := by
  unfold chg
  rw [integral_withDensity_eq_integral_toReal_smul (dn_meas hm hA).measurable.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (ENNReal.ofReal _).toReal • f x = _
  rw [ENNReal.toReal_ofReal ((by norm_num : (0:ℝ) ≤ 1/2).trans (dn_mem A x).1)]

omit [IsProbabilityMeasure J] in
theorem chg_ac (A : Set Ω) : chg 𝒢₀ J A ≪ J := withDensity_absolutelyContinuous _ _

omit [IsProbabilityMeasure J] in
theorem ac_chg {A : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) : J ≪ chg 𝒢₀ J A :=
  withDensity_absolutelyContinuous' (dn_meas hm hA).measurable.ennreal_ofReal.aemeasurable (Eventually.of_forall fun x => by
    have h1 := (dn_mem (J := J) (𝒢₀ := 𝒢₀) A x).1
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne')

/-- The weight is orthogonal to bounded known variables. -/
theorem wt_known {A : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) {W : Ω → ℂ} {c : ℝ} (hW : StronglyMeasurable[𝒢₀] W)
    (hWb : ∀ᵐ x ∂J, ‖W x‖ ≤ c) : ∫ x, A.indicator (fun _ => (1:ℝ)) x • W x ∂J = ∫ x, cp 𝒢₀ J A x • W x ∂J := by
  rw [pullR hm hW hWb (ind_int hA) (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (ind_mem A x).1]; exact (ind_mem A x).2)]
  refine integral_congr_ae ?_
  filter_upwards [cp_ae hm hA] with x hx
  rw [hx]

theorem real_smul_int {q : Ω → ℝ} {W : Ω → ℂ} {c d : ℝ} (hq : Measurable q) (hqb : ∀ x, ‖q x‖ ≤ d)
    (hW : AEStronglyMeasurable W J) (hWb : ∀ᵐ x ∂J, ‖W x‖ ≤ c) : Integrable (fun x => q x • W x) J :=
  (bdd_int hW hWb).bdd_smul d hq.aestronglyMeasurable (Eventually.of_forall hqb)

/-- Integrals against the changed law when the weight is orthogonal. -/
theorem chg_same {A : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) {W : Ω → ℂ} {c : ℝ} (hW : AEStronglyMeasurable W J)
    (hWb : ∀ᵐ x ∂J, ‖W x‖ ≤ c) (h : ∫ x, A.indicator (fun _ => (1:ℝ)) x • W x ∂J = ∫ x, cp 𝒢₀ J A x • W x ∂J) :
    ∫ x, W x ∂chg 𝒢₀ J A = ∫ x, W x ∂J := by
  rw [chg_integral hm hA]
  have i1 := real_smul_int (d := 1) (measurable_const.indicator hA) (fun x => by
    rw [Real.norm_of_nonneg (ind_mem A x).1]; exact (ind_mem A x).2) hW hWb
  have i2 := real_smul_int (d := 1) ((cp_meas (J := J) A).mono hm).measurable (fun x => by
    rw [Real.norm_of_nonneg (cp_mem A x).1]; exact (cp_mem A x).2) hW hWb
  have e : ∀ x, dn 𝒢₀ J A x • W x = W x + (1/2:ℝ) • (A.indicator (fun _ => (1:ℝ)) x • W x - cp 𝒢₀ J A x • W x) := fun x => by
    unfold dn
    simp only [Complex.real_smul]
    push_cast; ring
  simp only [e]
  have i3 : Integrable (fun x => (1/2:ℝ) • (A.indicator (fun _ => (1:ℝ)) x • W x - cp 𝒢₀ J A x • W x)) J := by
    have i0 : Integrable (fun x => A.indicator (fun _ => (1:ℝ)) x • W x - cp 𝒢₀ J A x • W x) J := i1.sub i2
    exact i0.smul (1/2:ℝ)
  rw [integral_add (bdd_int hW hWb) i3,integral_smul,integral_sub i1 i2,h,sub_self,smul_zero,add_zero]

theorem chg_prob {A : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) : IsProbabilityMeasure (chg 𝒢₀ J A) := by
  have h1 : IsFiniteMeasure (chg 𝒢₀ J A) := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    refine (Integrable.of_bound (dn_meas hm hA).aestronglyMeasurable (3/2) (Eventually.of_forall fun x => ?_)).2
    rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans (dn_mem A x).1)]
    exact (dn_mem A x).2
  have h2 := chg_same (J := J) (𝒢₀ := 𝒢₀) hm hA (W := fun _ => (1:ℂ)) (c := 1) aestronglyMeasurable_const (by simp)
    (wt_known hm hA stronglyMeasurable_const (c := 1) (by simp))
  rw [integral_const,integral_const] at h2
  simp only [Complex.real_smul,mul_one,probReal_univ] at h2
  refine ⟨?_⟩
  have h3 : (chg 𝒢₀ J A).real univ = 1 := by exact_mod_cast h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  show ENNReal.ofReal ((chg 𝒢₀ J A).real univ) = 1
  rw [h3,ENNReal.ofReal_one]

/-- If the law does not change, the event is known. -/
theorem known_of_chg {A : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) (h : chg 𝒢₀ J A = J) :
    ∃ D, MeasurableSet[𝒢₀] D ∧ ∀ᵐ x ∂J, x ∈ A ↔ x ∈ D := by
  have h1 : J.withDensity (fun x => ENNReal.ofReal (dn 𝒢₀ J A x)) = J.withDensity 1 := by rw [withDensity_one]; exact h
  have h2 := (withDensity_eq_iff_of_sigmaFinite (dn_meas hm hA).measurable.ennreal_ofReal.aemeasurable aemeasurable_const).1 h1
  refine ⟨cp 𝒢₀ J A ⁻¹' {1},(cp_meas (J := J) A).measurable (measurableSet_singleton _),?_⟩
  filter_upwards [h2] with x hx
  have h3 : dn 𝒢₀ J A x = 1 := by
    have := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_ofReal ((by norm_num : (0:ℝ) ≤ 1/2).trans (dn_mem A x).1)] at this
  have h4 : A.indicator (fun _ => (1:ℝ)) x = cp 𝒢₀ J A x := by unfold dn at h3; linarith
  rw [mem_preimage,mem_singleton_iff,← h4]
  by_cases hxA : x ∈ A <;> simp [hxA]

/-- The weight is orthogonal to `Y` on known events. -/
theorem wt_orth {A D : Set Ω} (hm : 𝒢₀ ≤ mΩ) (hA : MeasurableSet A) {Y : Ω → ℂ} (hY : StronglyMeasurable[mΩ] Y)
    (hYb : ∀ x, ‖Y x‖ ≤ 1) (hZ₀ : ∀ᵐ x ∂J, ‖(J[Y|𝒢₀]) x‖ ≤ 1)
    (ho : ∀ S, MeasurableSet[𝒢₀] S → ∫ x in S ∩ A, Y x ∂J = ∫ x in S ∩ A, (J[Y|𝒢₀]) x ∂J) (hD : MeasurableSet[𝒢₀] D) :
    ∫ x, A.indicator (fun _ => (1:ℝ)) x • D.indicator Y x ∂J = ∫ x, cp 𝒢₀ J A x • D.indicator Y x ∂J := by
  have hDm := hm _ hD
  have e : ∀ W : Ω → ℂ, ∫ x, A.indicator (fun _ => (1:ℝ)) x • D.indicator W x ∂J = ∫ x in D ∩ A, W x ∂J := fun W => by
    rw [← integral_indicator (hDm.inter hA)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ D <;> simp [h1,h2]
  have hZm : StronglyMeasurable[𝒢₀] (J[Y|𝒢₀]) := stronglyMeasurable_condExp
  have h1 := wt_known (J := J) hm hA (hZm.indicator hD) (c := 1) (by
    filter_upwards [hZ₀] with x hx using (norm_indicator_le_norm_self _ _).trans hx)
  rw [e,ho D hD,← e,h1]
  have hcp := cp_meas (J := J) (𝒢₀ := 𝒢₀) A
  have hq : StronglyMeasurable[𝒢₀] (D.indicator fun x => (cp 𝒢₀ J A x : ℂ)) :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable hcp).indicator hD
  have h2 := pull (J := J) hm hq (c := 1) (Eventually.of_forall fun x => (norm_indicator_le_norm_self _ _).trans (by
    rw [Complex.norm_real,Real.norm_of_nonneg (cp_mem A x).1]; exact (cp_mem A x).2)) hY.aestronglyMeasurable (Eventually.of_forall hYb)
  refine Eq.trans ?_ (h2.symm.trans ?_)
  all_goals
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h2 : x ∈ D <;> simp [h2]

/-- Known factors see only the conditional expectation. -/
theorem known_pair {q : Ω → ℝ} {B : Set Ω} (hm : 𝒢 ≤ mΩ) (hq : StronglyMeasurable[𝒢] (B.indicator q)) (hqb : ∀ x, ‖q x‖ ≤ 1)
    {Y : Ω → ℂ} (hY : StronglyMeasurable[mΩ] Y) (hYb : ∀ x, ‖Y x‖ ≤ 1) :
    ∫ x, q x • B.indicator Y x ∂J = ∫ x, q x • B.indicator (J[Y|𝒢]) x ∂J := by
  have h2 := pull (J := J) hm (Complex.continuous_ofReal.comp_stronglyMeasurable hq) (c := 1) (Eventually.of_forall fun x => by
    show ‖((B.indicator q x : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real]; exact (norm_indicator_le_norm_self _ _).trans (hqb x)) hY.aestronglyMeasurable (Eventually.of_forall hYb)
  refine Eq.trans ?_ (h2.trans ?_)
  all_goals
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h2 : x ∈ B <;> simp [h2]

/-- **A conditional expectation is not changed by the density.** `E` is the event that the
observation `𝒢` stops before `𝒢₀`. -/
theorem tilt {A E : Set Ω} (hm₀ : 𝒢₀ ≤ mΩ) (hm : 𝒢 ≤ mΩ) (hA : MeasurableSet A) (hE₀ : MeasurableSet[𝒢₀] E) (hE : MeasurableSet[𝒢] E)
    (h1 : ∀ S, MeasurableSet[𝒢] S → MeasurableSet[𝒢₀] (S ∩ E)) (h2 : ∀ S, MeasurableSet[𝒢₀] S → MeasurableSet[𝒢] (S ∩ Eᶜ))
    (h3 : MeasurableSet[𝒢] (A ∩ Eᶜ)) {Y : Ω → ℂ} (hY : StronglyMeasurable[mΩ] Y) (hYb : ∀ x, ‖Y x‖ ≤ 1)
    (hZ : ∀ᵐ x ∂J, ‖(J[Y|𝒢]) x‖ ≤ 1)
    (ho : ∀ S, MeasurableSet[𝒢₀] S → ∫ x in S ∩ A, Y x ∂J = ∫ x in S ∩ A, (J[Y|𝒢₀]) x ∂J) (hZ₀ : ∀ᵐ x ∂J, ‖(J[Y|𝒢₀]) x‖ ≤ 1) :
    (chg 𝒢₀ J A)[Y|𝒢] =ᵐ[chg 𝒢₀ J A] J[Y|𝒢] := by
  have := chg_prob (J := J) hm₀ hA
  have hYi : Integrable Y (chg 𝒢₀ J A) := bdd_int hY.aestronglyMeasurable (Eventually.of_forall hYb)
  have hZm : StronglyMeasurable[𝒢] (J[Y|𝒢]) := stronglyMeasurable_condExp
  have hZa := (hZm.mono hm).aestronglyMeasurable (μ := J)
  have hZi : Integrable (J[Y|𝒢]) (chg 𝒢₀ J A) := bdd_int (hZm.mono hm).aestronglyMeasurable ((chg_ac A).ae_le hZ)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hYi (fun S _ _ => hZi.integrableOn) (fun S hS _ => ?_) hZm.aestronglyMeasurable).symm
  have hSm := hm _ hS
  -- the weighted integrals agree
  set W : Ω → ℂ := S.indicator fun x => (J[Y|𝒢]) x - Y x with hW
  have hWa : AEStronglyMeasurable W J := (hZa.sub hY.aestronglyMeasurable).indicator hSm
  have hWb : ∀ᵐ x ∂J, ‖W x‖ ≤ 2 := by
    filter_upwards [hZ] with x hx
    refine (norm_indicator_le_norm_self _ _).trans ((norm_sub_le _ _).trans ?_)
    linarith [hYb x]
  have q1 : ∀ x, ‖A.indicator (fun _ => (1:ℝ)) x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (ind_mem A x).1]; exact (ind_mem A x).2
  have q2 : ∀ x, ‖cp 𝒢₀ J A x‖ ≤ 1 := fun x => by rw [Real.norm_of_nonneg (cp_mem A x).1]; exact (cp_mem A x).2
  have m1 : Measurable (A.indicator fun _ : Ω => (1:ℝ)) := measurable_const.indicator hA
  have m2 : Measurable (cp 𝒢₀ J A) := ((cp_meas (J := J) A).mono hm₀).measurable
  have hEm := hm _ hE
  have hint : ∀ {q : Ω → ℝ}, Measurable q → (∀ x, ‖q x‖ ≤ 1) → ∀ {B : Set Ω}, MeasurableSet B →
      Integrable (fun x => q x • B.indicator Y x) J ∧ Integrable (fun x => q x • B.indicator (J[Y|𝒢]) x) J := fun hq hqb B hB =>
    ⟨real_smul_int hq hqb (hY.aestronglyMeasurable.indicator hB) (c := 1) (Eventually.of_forall fun x => (norm_indicator_le_norm_self _ _).trans (hYb x)),
      real_smul_int hq hqb (hZa.indicator hB) (c := 1) (hZ.mono fun x hx => (norm_indicator_le_norm_self _ _).trans hx)⟩
  -- the part before the stop
  have hB1 : MeasurableSet[𝒢₀] (S ∩ E) := h1 S hS
  have p1 : ∫ x, A.indicator (fun _ => (1:ℝ)) x • (S ∩ E).indicator Y x ∂J = ∫ x, cp 𝒢₀ J A x • (S ∩ E).indicator Y x ∂J :=
    wt_orth hm₀ hA hY hYb hZ₀ ho hB1
  have p2 : ∫ x, A.indicator (fun _ => (1:ℝ)) x • (S ∩ E).indicator (J[Y|𝒢]) x ∂J =
      ∫ x, cp 𝒢₀ J A x • (S ∩ E).indicator (J[Y|𝒢]) x ∂J := by
    refine wt_known hm₀ hA (c := 1) ?_ (hZ.mono fun x hx => (norm_indicator_le_norm_self _ _).trans hx)
    have h4 := indicator_meas hE₀ h1 ((hZm.indicator hS).measurable)
    rw [indicator_indicator,inter_comm] at h4
    exact h4.stronglyMeasurable
  -- the part after the stop
  have r1 : ∫ x, A.indicator (fun _ => (1:ℝ)) x • (S ∩ Eᶜ).indicator Y x ∂J =
      ∫ x, A.indicator (fun _ => (1:ℝ)) x • (S ∩ Eᶜ).indicator (J[Y|𝒢]) x ∂J := by
    refine known_pair hm ?_ q1 hY hYb
    rw [indicator_indicator]
    have e : S ∩ Eᶜ ∩ A = S ∩ (A ∩ Eᶜ) := by rw [inter_assoc,inter_comm Eᶜ]
    rw [e]
    exact stronglyMeasurable_const.indicator (hS.inter h3)
  have r2 : ∫ x, cp 𝒢₀ J A x • (S ∩ Eᶜ).indicator Y x ∂J = ∫ x, cp 𝒢₀ J A x • (S ∩ Eᶜ).indicator (J[Y|𝒢]) x ∂J := by
    refine known_pair hm ?_ q2 hY hYb
    rw [← indicator_indicator]
    exact ((indicator_meas (𝒢 := 𝒢₀) (𝒢₀ := 𝒢) hE.compl h2 (cp_meas (J := J) A).measurable).stronglyMeasurable).indicator hS
  have hs1 : MeasurableSet (S ∩ E) := hSm.inter hEm
  have hs2 : MeasurableSet (S ∩ Eᶜ) := hSm.inter hEm.compl
  have key : ∀ {q : Ω → ℝ}, Measurable q → (∀ x, ‖q x‖ ≤ 1) → ∫ x, q x • W x ∂J =
      (∫ x, q x • (S ∩ E).indicator (J[Y|𝒢]) x ∂J) - (∫ x, q x • (S ∩ E).indicator Y x ∂J) +
      ((∫ x, q x • (S ∩ Eᶜ).indicator (J[Y|𝒢]) x ∂J) - ∫ x, q x • (S ∩ Eᶜ).indicator Y x ∂J) := fun {q} hq hqb => by
    have a1 := hint hq hqb hs1
    have a2 := hint hq hqb hs2
    have b1 : Integrable (fun x => q x • (S ∩ E).indicator (J[Y|𝒢]) x - q x • (S ∩ E).indicator Y x) J := a1.2.sub a1.1
    have b2 : Integrable (fun x => q x • (S ∩ Eᶜ).indicator (J[Y|𝒢]) x - q x • (S ∩ Eᶜ).indicator Y x) J := a2.2.sub a2.1
    rw [← integral_sub a1.2 a1.1,← integral_sub a2.2 a2.1,← integral_add b1 b2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [hW]
    by_cases h5 : x ∈ S <;> by_cases h6 : x ∈ E <;> simp [h5,h6,mul_sub]
  have hfin := chg_same (J := J) (𝒢₀ := 𝒢₀) hm₀ hA hWa hWb (by rw [key m1 q1,key m2 q2,p1,p2,r1,r2]; ring)
  have hz : ∫ x, W x ∂J = 0 := by
    rw [hW,integral_indicator hSm,integral_sub integrable_condExp.integrableOn (bdd_int hY.aestronglyMeasurable (Eventually.of_forall hYb)).integrableOn,
      setIntegral_condExp hm (bdd_int hY.aestronglyMeasurable (Eventually.of_forall hYb)) hS,sub_self]
  rw [hz,hW,integral_indicator hSm,integral_sub hZi.integrableOn hYi.integrableOn] at hfin
  exact sub_eq_zero.1 hfin

end IGBlueprint.Lib.N24_3Fin
