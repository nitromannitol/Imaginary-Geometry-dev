import IGBlueprint.Lib.PrintedP1Integer

/-! An integer read from a field which is a Gaussian mixture.

Given a sigma algebra, the field is Gaussian with mean `M n` with conditional
probability `w n`. Suppose that along tests of small variance the means differ
by the multiple `n - n₀` of a positive number. Then the integer is a function of
the field and of the sigma algebra, and the field is Gaussian with mean `M n` on
the event that the integer is `n`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric QuantumZipper

variable {U : Window} {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {J : Measure Ω} [IsProbabilityMeasure J]

/-- A field which, given `G`, is a countable mixture of Gaussian fields. -/
structure Mixed (J : Measure Ω) (G : MeasurableSpace Ω) (h : Ω → Fld U)
    (M : ℤ → Ω → Fld U) (w : ℤ → Ω → ℝ) (A : Ω → Set ℂ) : Prop where
  le : G ≤ mΩ
  meas : ∀ φ : Test U, AEMeasurable (fun x => h x φ) J
  mean : ∀ n (φ : Test U), AEStronglyMeasurable[G] (fun x => M n x φ) J
  weight : ∀ n, Measurable[G] (w n)
  sum : ∀ᵐ x ∂J, (∀ n, 0 ≤ w n x) ∧ HasSum (fun n => w n x) 1
  anch : ∀ᵐ x ∂J, AnchAt (A x)
  law : ∀ φ : Test U, condExp G J (fun x => cis (h x φ)) =ᵐ[J]
    fun x => ∑' n, (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ)

variable {h : Ω → Fld U} {M : ℤ → Ω → Fld U} {w : ℤ → Ω → ℝ} {A : Ω → Set ℂ}

theorem norm_cis_one (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

theorem cis_add' (u v : ℝ) : cis (u + v) = cis u * cis v := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem continuous_cis' : Continuous cis := by
  unfold cis
  fun_prop

theorem charGaussian_eq (m v : ℝ) : charGaussian m v = cis m * (Real.exp (-v / 2) : ℂ) := by
  unfold charGaussian cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem AnchAt.smul {A : Set ℂ} (hA : AnchAt A) (t : ℝ) (φ : Test U) :
    greenCov A (DFunLike.coe (F := Test U) (t • φ)) (DFunLike.coe (F := Test U) (t • φ))
      = t ^ 2 * greenCov A φ φ := by
  obtain ⟨B, rfl, hB, hne⟩ := hA
  have h1 := gc_self (A := B) hB
  have e : planeT (t • φ) = t • planeT φ := rfl
  change greenCov (B : Set ℂ) (planeT (t • φ)) (planeT (t • φ))
    = t ^ 2 * greenCov (B : Set ℂ) (planeT φ) (planeT φ)
  rw [e, h1, h1, rz_smul hB hne, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- A limit of functions which are `G` measurable up to null sets. -/
theorem aesm_limit (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ k, AEStronglyMeasurable[G] (f k) J)
    (hl : ∀ᵐ x ∂J, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    AEStronglyMeasurable[G] g J := by
  let e : ℕ → Ω → ℝ := fun k => (hf k).mk (f k)
  have he : ∀ᵐ x ∂J, ∀ k, f k x = e k x := ae_all_iff.2 fun k => (hf k).ae_eq_mk
  refine ⟨fun x => limUnder atTop (fun k => e k x), ?_, ?_⟩
  · letI := G
    exact StronglyMeasurable.limUnder fun k => (hf k).stronglyMeasurable_mk
  · filter_upwards [he, hl] with x hx hx'
    exact (((hx'.congr fun k => hx k).limUnder_eq)).symm

/-- The series of a mixture, term by term. -/
theorem summable_mix {a : ℤ → ℝ} {f : ℤ → ℂ} (ha : (∀ n, 0 ≤ a n) ∧ HasSum a 1)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    (∀ n, ‖(a n : ℂ) * f n‖ ≤ a n) ∧ Summable (fun n => (a n : ℂ) * f n) ∧
      ‖∑' n, (a n : ℂ) * f n‖ ≤ 1 := by
  have h1 : ∀ n, ‖(a n : ℂ) * f n‖ ≤ a n := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.1 n)]
    exact mul_le_of_le_one_right (ha.1 n) (hf n)
  exact ⟨h1, Summable.of_norm_bounded ha.2.summable h1,
    tsum_of_norm_bounded ha.2 h1⟩

/-- A series of functions which are `G` measurable up to null sets. -/
theorem aesm_tsum (f : ℤ → Ω → ℂ) (hf : ∀ n, AEStronglyMeasurable[G] (f n) J)
    (hs : ∀ᵐ x ∂J, Summable fun n => f n x) :
    AEStronglyMeasurable[G] (fun x => ∑' n, f n x) J := by
  let g : ℤ → Ω → ℂ := fun n => (hf n).mk (f n)
  have hg : ∀ n, StronglyMeasurable[G] (g n) := fun n => (hf n).stronglyMeasurable_mk
  have he : ∀ᵐ x ∂J, ∀ n, f n x = g n x := ae_all_iff.2 fun n => (hf n).ae_eq_mk
  classical
  let S : Finset ℤ → Ω → ℂ := fun s x => ∑ n ∈ s, g n x
  let I : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) N
  have hI : Tendsto I atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) fun z => ⟨z.natAbs, ?_⟩
    · exact Finset.Icc_subset_Icc (by omega) (by omega)
    · rw [Finset.mem_Icc]; omega
  have hS : ∀ N, StronglyMeasurable[G] (S (I N)) := fun N =>
    Finset.stronglyMeasurable_fun_sum _ fun n _ => hg n
  let T : Ω → ℂ := fun x => limUnder atTop (fun N => S (I N) x)
  have hT : StronglyMeasurable[G] T := by
    letI := G
    exact StronglyMeasurable.limUnder hS
  refine ⟨T, hT, ?_⟩
  filter_upwards [he, hs] with x hx hx'
  have h1 : HasSum (fun n => g n x) (∑' n, f n x) := by
    have := hx'.hasSum
    exact this.congr_fun fun n => (hx n).symm
  exact ((h1.comp hI).limUnder_eq).symm

theorem meas_choose {α : Type} [MeasurableSpace α] {κ : α → ℕ} (hκ : Measurable κ)
    (g : ℕ → α → ℂ) (hg : ∀ j, Measurable (g j)) : Measurable fun x => g (κ x) x := by
  have h2 : Measurable fun q : ℕ × α => g q.1 q.2 := measurable_from_prod_countable_right hg
  exact h2.comp (hκ.prodMk measurable_id)

/-- A function chosen by a `G` measurable index. -/
theorem aesm_choose (hG : G ≤ mΩ) {κ : Ω → ℕ} (hκ : Measurable[G] κ) (f : ℕ → Ω → ℂ)
    (hf : ∀ j, AEStronglyMeasurable[G] (f j) J) :
    AEStronglyMeasurable[G] (fun x => f (κ x) x) J := by
  let g : ℕ → Ω → ℂ := fun j => (hf j).mk (f j)
  have he : ∀ᵐ x ∂J, ∀ j, f j x = g j x := ae_all_iff.2 fun j => (hf j).ae_eq_mk
  exact ⟨fun x => g (κ x) x,
    (@meas_choose Ω G κ hκ g fun j => (hf j).stronglyMeasurable_mk.measurable).stronglyMeasurable,
    he.mono fun x hx => hx (κ x)⟩

theorem Mixed.term_aesm (H : Mixed J G h M w A) (φ : Test U)
    (hV : AEStronglyMeasurable[G] (fun x => greenCov (A x) φ φ) J) (n : ℤ) :
    AEStronglyMeasurable[G]
      (fun x => (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ)) J := by
  have h1 : AEStronglyMeasurable[G] (fun x => (w n x : ℂ)) J :=
    ⟨_, (Complex.measurable_ofReal.comp (H.weight n)).stronglyMeasurable, ae_eq_rfl⟩
  have h2 : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    simp only [charGaussian_eq]
    exact (continuous_cis'.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_snd.neg.div_const 2)))
  exact h1.mul (h2.comp_aestronglyMeasurable₂ (H.mean n φ) hV)

theorem Mixed.bound (H : Mixed J G h M w A) (φ : Test U) :
    ∀ᵐ x ∂J, (∀ n, ‖(w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ)‖ ≤ w n x) ∧
      Summable (fun n => (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ)) ∧
      ‖∑' n, (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ)‖ ≤ 1 := by
  filter_upwards [H.sum, H.anch] with x hx hA
  refine summable_mix hx fun n => ?_
  rw [norm_charGaussian]
  refine Real.exp_le_one_iff.2 ?_
  have := hA.nonneg φ
  linarith

/-- **The variance is read from `G`.** The mixture determines it, since its
characteristic function at a small multiple of the test does not vanish. -/
theorem Mixed.var_aesm (H : Mixed J G h M w A) (φ : Test U) :
    AEStronglyMeasurable[G] (fun x => greenCov (A x) φ φ) J := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 : ∀ k, t k ≠ 0 := fun k => by positivity
  let c : ℕ → Ω → ℂ := fun k => condExp G J (fun x => cis (h x (t k • φ)))
  let S : ℕ → Ω → ℂ := fun k x => ∑' n, (w n x : ℂ) * cis (t k * M n x φ)
  have hS : ∀ k, AEStronglyMeasurable[G] (S k) J := fun k => by
    refine aesm_tsum _ (fun n => ?_) ?_
    · have h1 : AEStronglyMeasurable[G] (fun x => (w n x : ℂ)) J :=
        ⟨_, (Complex.measurable_ofReal.comp (H.weight n)).stronglyMeasurable, ae_eq_rfl⟩
      exact h1.mul ((continuous_cis'.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        (H.mean n φ))
    · exact H.sum.mono fun x hx => (summable_mix hx fun n => (norm_cis_one _).le).2.1
  have hc : ∀ k, AEStronglyMeasurable[G] (c k) J := fun k =>
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hsm : ∀ᵐ x ∂J, ∀ k, greenCov (A x) (DFunLike.coe (F := Test U) (t k • φ))
      (DFunLike.coe (F := Test U) (t k • φ)) = t k ^ 2 * greenCov (A x) φ φ :=
    H.anch.mono fun x hx k => hx.smul (t k) φ
  have hlaw : ∀ᵐ x ∂J, ∀ k, c k x = S k x * (Real.exp (-(t k ^ 2 * greenCov (A x) φ φ) / 2) : ℂ) := by
    filter_upwards [ae_all_iff.2 fun k => H.law (t k • φ), hsm] with x hx hx' k
    change c k x = _
    rw [show c k x = _ from hx k]
    change _ = (∑' n, (w n x : ℂ) * cis (t k * M n x φ)) * _
    rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [hx' k, charGaussian_eq, map_smul, smul_eq_mul, mul_assoc]
  let R : ℕ → Ω → ℝ := fun k x => -2 / t k ^ 2 * Real.log (‖c k x‖ / ‖S k x‖)
  have hR : ∀ k, AEStronglyMeasurable[G] (R k) J := fun k => by
    have h3 : AEStronglyMeasurable[G] (fun x => ‖c k x‖ / ‖S k x‖) J := by
      let c' := (hc k).mk (c k)
      let S' := (hS k).mk (S k)
      have hc' : StronglyMeasurable[G] c' := (hc k).stronglyMeasurable_mk
      have hS' : StronglyMeasurable[G] S' := (hS k).stronglyMeasurable_mk
      refine ⟨fun x => ‖c' x‖ / ‖S' x‖, ?_, ?_⟩
      · exact (hc'.norm.measurable.div hS'.norm.measurable).stronglyMeasurable
      · filter_upwards [(hc k).ae_eq_mk, (hS k).ae_eq_mk] with x hx hx'
        rw [hx, hx']
    refine ⟨fun x => -2 / t k ^ 2 * Real.log (h3.mk _ x), ?_, ?_⟩
    · exact ((Real.measurable_log.comp h3.stronglyMeasurable_mk.measurable).const_mul
        _).stronglyMeasurable
    · filter_upwards [h3.ae_eq_mk] with x hx
      simp only [R, hx]
  refine aesm_limit R (fun x => greenCov (A x) φ φ) hR ?_
  filter_upwards [hlaw, H.sum] with x hx hw
  have h1 : Tendsto (fun k => S k x) atTop (𝓝 1) := by
    have h2 : Tendsto (fun k => ∑' n, (w n x : ℂ) * cis (t k * M n x φ)) atTop
        (𝓝 (∑' n, (w n x : ℂ) * 1)) := by
      refine tendsto_tsum_of_dominated_convergence hw.2.summable (fun n => ?_)
        (Eventually.of_forall fun k n => (summable_mix hw fun m => (norm_cis_one _).le).1 n)
      refine tendsto_const_nhds.mul ?_
      have h3 : Tendsto (fun k => t k * M n x φ) atTop (𝓝 0) := by
        simpa using ht.mul_const (M n x φ)
      have h4 := (continuous_cis'.tendsto 0).comp h3
      have e : cis 0 = 1 := by simp [cis]
      rw [e] at h4
      exact h4
    have h5 : (∑' n, (w n x : ℂ) * 1) = 1 := by
      simp only [mul_one]
      rw [← Complex.ofReal_tsum, hw.2.tsum_eq, Complex.ofReal_one]
    rw [h5] at h2
    exact h2
  refine tendsto_const_nhds.congr' ?_
  have h6 : ∀ᶠ k in atTop, S k x ≠ 0 := h1.eventually_ne one_ne_zero
  filter_upwards [h6] with k hk
  have h7 : ‖S k x‖ ≠ 0 := norm_ne_zero_iff.2 hk
  simp only [R]
  rw [hx k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_div_cancel_left₀ _ h7, Real.log_exp]
  have := ht0 k
  field_simp

/-- The mixture identity on a set of `G`, for a test chosen by a `G` measurable
index. -/
theorem Mixed.set_integral (H : Mixed J G h M w A) (Φ : ℕ → Test U) {κ : Ω → ℕ}
    (hκ : Measurable[G] κ) {B : Set Ω} (hB : MeasurableSet[G] B) :
    ∫ x in B, cis (h x (Φ (κ x))) ∂J =
      ∫ x in B, ∑' n, (w n x : ℂ) * charGaussian (M n x (Φ (κ x)))
        (greenCov (A x) (Φ (κ x)) (Φ (κ x))) ∂J := by
  have hle := H.le
  have hmeas : ∀ j, AEStronglyMeasurable (fun x => cis (h x (Φ j))) J := fun j =>
    continuous_cis'.comp_aestronglyMeasurable (H.meas (Φ j)).aestronglyMeasurable
  have hint : ∀ j, Integrable (fun x => cis (h x (Φ j))) J := fun j =>
    Integrable.of_bound (hmeas j) 1 (Eventually.of_forall fun x => (norm_cis_one _).le)
  let F : ℕ → Ω → ℂ := fun j x => ∑' n, (w n x : ℂ) * charGaussian (M n x (Φ j))
    (greenCov (A x) (Φ j) (Φ j))
  have hF : ∀ j, AEStronglyMeasurable[G] (F j) J := fun j =>
    aesm_tsum _ (fun n => H.term_aesm (Φ j) (H.var_aesm (Φ j)) n)
      ((H.bound (Φ j)).mono fun _ h => h.2.1)
  have hFb : ∀ᵐ x ∂J, ∀ j, ‖F j x‖ ≤ 1 :=
    ae_all_iff.2 fun j => (H.bound (Φ j)).mono fun _ h => h.2.2
  have hsm : AEStronglyMeasurable (fun x => F (κ x) x) J :=
    (aesm_choose hle hκ F hF).mono hle
  have hsm' : AEStronglyMeasurable (fun x => cis (h x (Φ (κ x)))) J := by
    have := aesm_choose (G := mΩ) le_rfl (hκ.mono hle le_rfl)
      (fun j x => cis (h x (Φ j))) hmeas
    exact this
  have hi1 : Integrable (fun x => cis (h x (Φ (κ x)))) J :=
    Integrable.of_bound hsm' 1 (Eventually.of_forall fun x => (norm_cis_one _).le)
  have hi2 : Integrable (fun x => F (κ x) x) J :=
    Integrable.of_bound hsm 1 (hFb.mono fun x hx => hx (κ x))
  let E : ℕ → Set Ω := fun j => B ∩ κ ⁻¹' {j}
  have hEG : ∀ j, MeasurableSet[G] (E j) := fun j =>
    hB.inter (hκ (measurableSet_singleton j))
  have hE : ∀ j, MeasurableSet (E j) := fun j => hle _ (hEG j)
  have hdis : Pairwise (Function.onFun Disjoint E) := fun i j hij => by
    refine Set.disjoint_left.2 fun x hx hx' => hij ?_
    exact hx.2.symm.trans hx'.2
  have hun : ⋃ j, E j = B := by
    ext x
    simp [E]
  change ∫ x in B, cis (h x (Φ (κ x))) ∂J = ∫ x in B, F (κ x) x ∂J
  rw [← hun, integral_iUnion hE hdis hi1.integrableOn, integral_iUnion hE hdis hi2.integrableOn]
  refine tsum_congr fun j => ?_
  have e1 : ∫ x in E j, cis (h x (Φ (κ x))) ∂J = ∫ x in E j, cis (h x (Φ j)) ∂J :=
    setIntegral_congr_fun (hE j) fun x hx => by
      have : κ x = j := hx.2
      simp only [this]
  have e2 : ∫ x in E j, F (κ x) x ∂J = ∫ x in E j, F j x ∂J :=
    setIntegral_congr_fun (hE j) fun x hx => by
      have : κ x = j := hx.2
      simp only [this]
  rw [e1, e2, ← setIntegral_condExp hle (hint j) (hEG j)]
  exact setIntegral_congr_ae (hE j) ((H.law (Φ j)).mono fun x hx _ => hx)

end IGBlueprint.PrintedIV
