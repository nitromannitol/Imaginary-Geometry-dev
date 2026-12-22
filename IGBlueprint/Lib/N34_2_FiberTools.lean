import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N25_5BankDenseMoment
import InteractingSLE.Spec.Sobolev.GFFRegularity
import LQGMetric.Field.ZeroBoundaryAffine

/-! Tools for the fiber form of the projection test: characters of a linearly closed family
determine integrals on the sigma field of the family, the Green energy is continuous under
uniform convergence with supports in a fixed compact set, and a countable family of tests is
dense in this sense. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Distributions ContDiff
open LQGMetric InteractingSLE.Sobolev QuantumZipper

namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib.N25_5BankDenseMoment

theorem cis_neg_eq_conj (x : ℝ) : cis (-x) = (starRingEnd ℂ) (cis x) := by
  unfold cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem measurable_cis_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    Measurable fun x => cis (f x) := by
  unfold cis
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hf).mul_const _)

theorem norm_cis_eq (x : ℝ) : ‖cis x‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I x

/-- A real integrand orthogonal to all characters of a linearly closed family integrates to zero
on every event of the sigma field of the family. -/
theorem setIntegral_real_eq_zero_of_cis {Ω ι : Type*} [mΩ : MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (r : ι → Ω → ℝ) (hr : ∀ i, Measurable (r i))
    (hlin : ∀ (s : Finset ι) (c : ι → ℝ), ∃ j, ∀ x, r j x = ∑ i ∈ s, c i * r i x)
    (f : Ω → ℝ) (hf : Integrable f ν)
    (h : ∀ i, ∫ x, (f x : ℂ) * cis (r i x) ∂ν = 0)
    (B : Set Ω) (hB : MeasurableSet[⨆ i, MeasurableSpace.comap (r i) inferInstance] B) :
    ∫ x in B, f x ∂ν = 0 := by
  have hle : (⨆ i, MeasurableSpace.comap (r i) inferInstance) ≤ mΩ :=
    iSup_le fun i => (hr i).comap_le
  have hf0 : ∫ x, f x ∂ν = 0 := by
    obtain ⟨j, hj⟩ := hlin ∅ 0
    have h1 := h j
    have h2 : ∀ x, cis (r j x) = 1 := fun x => by
      rw [hj x, Finset.sum_empty]
      simp [cis]
    simp only [h2, mul_one] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  have hcyl : ∀ (s : Finset ι) (S : Set (s → ℝ)), MeasurableSet S →
      ∫ x in (fun x (i : s) => r i x) ⁻¹' S, f x ∂ν = 0 := by
    intro s S hS
    let R : Ω → EuclideanSpace ℝ s := fun x => WithLp.toLp 2 fun i : s => r i x
    have hR : Measurable R :=
      (WithLp.measurable_toLp 2 (s → ℝ)).comp (measurable_pi_iff.2 fun i => hr i)
    let fp : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
    let fm : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (-f x)
    haveI : IsFiniteMeasure (ν.withDensity fp) :=
      isFiniteMeasure_withDensity_ofReal hf.2
    haveI : IsFiniteMeasure (ν.withDensity fm) :=
      isFiniteMeasure_withDensity_ofReal hf.neg.2
    have hfp : AEMeasurable fp ν := hf.1.aemeasurable.ennreal_ofReal
    have hfm : AEMeasurable fm ν := hf.1.aemeasurable.neg.ennreal_ofReal
    have hmax : Integrable (fun x => max (f x) 0) ν := hf.pos_part
    have hmin : Integrable (fun x => max (-f x) 0) ν := hf.neg_part
    have htr : ∀ (g : Ω → ℝ) (hg : AEMeasurable g ν) (G : Ω → ℂ),
        ∫ x, G x ∂(ν.withDensity fun x => ENNReal.ofReal (g x)) =
          ∫ x, ((max (g x) 0 : ℝ) : ℂ) * G x ∂ν := by
      intro g hg G
      rw [integral_withDensity_eq_integral_toReal_smul₀ hg.ennreal_ofReal
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (ENNReal.ofReal (g x)).toReal • G x = _
      rw [ENNReal.toReal_ofReal', Complex.real_smul]
    have heq : (ν.withDensity fp).map R = (ν.withDensity fm).map R := by
      refine Measure.ext_of_charFun (funext fun t => ?_)
      have hco : Continuous fun y : EuclideanSpace ℝ s =>
          Complex.exp (((inner ℝ y t : ℝ) : ℂ) * Complex.I) := by fun_prop
      rw [charFun_apply, charFun_apply, integral_map hR.aemeasurable hco.aestronglyMeasurable,
        integral_map hR.aemeasurable hco.aestronglyMeasurable]
      rw [htr f hf.1.aemeasurable, htr (fun x => -f x) hf.1.aemeasurable.neg]
      classical
      obtain ⟨j, hj⟩ := hlin s fun i => if h : i ∈ s then t ⟨i, h⟩ else 0
      have hin : ∀ x, Complex.exp (((inner ℝ (R x) t : ℝ) : ℂ) * Complex.I) = cis (r j x) := by
        intro x
        unfold cis
        congr 3
        rw [hj x, PiLp.inner_apply, ← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dif_pos i.2]
        exact rfl
      simp only [hin]
      have hb : ∀ (g : Ω → ℝ), Integrable g ν → Integrable (fun x => (g x : ℂ) * cis (r j x)) ν :=
        fun g hg => hg.ofReal.mul_bdd (c := 1) (measurable_cis_comp (hr j)).aestronglyMeasurable
          (ae_of_all _ fun x => (norm_cis_eq _).le)
      rw [← sub_eq_zero, ← integral_sub (hb _ hmax) (hb _ hmin), ← h j]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change ((max (f x) 0 : ℝ) : ℂ) * cis (r j x) - ((max (-f x) 0 : ℝ) : ℂ) * cis (r j x) = _
      rw [← sub_mul, ← Complex.ofReal_sub]
      rw [show max (f x) 0 - max (-f x) 0 = f x from by
        rcases le_total 0 (f x) with h0 | h0
        · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h0, max_eq_left (by linarith)]; ring]
    have h3 := congrArg (fun μ : Measure (EuclideanSpace ℝ s) =>
      μ ((WithLp.ofLp : EuclideanSpace ℝ s → (s → ℝ)) ⁻¹' S)) heq
    have hS' : MeasurableSet ((WithLp.ofLp : EuclideanSpace ℝ s → (s → ℝ)) ⁻¹' S) :=
      (WithLp.measurable_ofLp 2 (s → ℝ)) hS
    have hpre : R ⁻¹' ((WithLp.ofLp : EuclideanSpace ℝ s → (s → ℝ)) ⁻¹' S) =
        (fun x (i : s) => r i x) ⁻¹' S := rfl
    simp only [Measure.map_apply hR hS', hpre] at h3
    have hE : MeasurableSet ((fun x (i : s) => r i x) ⁻¹' S) :=
      (measurable_pi_iff.2 fun i : s => hr i) hS
    rw [withDensity_apply _ hE, withDensity_apply _ hE] at h3
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.restrict]
    change (∫⁻ x in _, fp x ∂ν).toReal - (∫⁻ x in _, fm x ∂ν).toReal = 0
    rw [h3, sub_self]
  let C : Set (Set Ω) := {A | ∃ (s : Finset ι) (S : Set (s → ℝ)), MeasurableSet S ∧
    A = (fun x (i : s) => r i x) ⁻¹' S}
  have hgen : (⨆ i, MeasurableSpace.comap (r i) inferInstance) = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro A ⟨T, hT, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨{i}, (fun y => y ⟨i, Finset.mem_singleton_self i⟩) ⁻¹' T, measurable_pi_apply _ hT, rfl⟩
    · rintro A ⟨s, S, hS, rfl⟩
      have hm : Measurable[⨆ i, MeasurableSpace.comap (r i) inferInstance]
          fun x (i : s) => r i x := by
        refine @measurable_pi_iff _ _ _ (⨆ i, MeasurableSpace.comap (r i) inferInstance) _ _ |>.2
          fun i => ?_
        exact Measurable.of_comap_le (le_iSup (fun i => MeasurableSpace.comap (r i) inferInstance)
          i.1)
      exact hm hS
  have hpi : IsPiSystem C := by
    classical
    rintro A ⟨s, S, hS, rfl⟩ A' ⟨s', S', hS', rfl⟩ -
    refine ⟨s ∪ s', (fun y (i : s) => y ⟨i.1, Finset.mem_union_left _ i.2⟩) ⁻¹' S ∩
      (fun y (i : s') => y ⟨i.1, Finset.mem_union_right _ i.2⟩) ⁻¹' S', ?_, rfl⟩
    exact ((measurable_pi_iff.2 fun i => measurable_pi_apply _) hS).inter
      ((measurable_pi_iff.2 fun i => measurable_pi_apply _) hS')
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => rw [Measure.restrict_empty, integral_zero_measure]
  | basic A hA =>
    obtain ⟨s, S, hS, rfl⟩ := hA
    exact hcyl s S hS
  | compl A hA ih =>
    rw [setIntegral_compl (hle _ hA) hf, ih, hf0, sub_zero]
  | iUnion A hd hm ih =>
    rw [integral_iUnion (fun i => hle _ (hm i)) hd hf.integrableOn]
    simp [ih]

/-- The complex form, for a family which is closed under linear combinations. -/
theorem setIntegral_eq_zero_of_cis {Ω ι : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (r : ι → Ω → ℝ) (hr : ∀ i, Measurable (r i))
    (hlin : ∀ (s : Finset ι) (c : ι → ℝ), ∃ j, ∀ x, r j x = ∑ i ∈ s, c i * r i x)
    (g : Ω → ℂ) (hg : Integrable g ν)
    (h : ∀ i, ∫ x, g x * cis (r i x) ∂ν = 0)
    (B : Set Ω) (hB : MeasurableSet[⨆ i, MeasurableSpace.comap (r i) inferInstance] B) :
    ∫ x in B, g x ∂ν = 0 := by
  have hm : ∀ i, AEStronglyMeasurable (fun x => cis (r i x)) ν := fun i =>
    (measurable_cis_comp (hr i)).aestronglyMeasurable
  have hgc : Integrable (fun x => (starRingEnd ℂ) (g x)) ν :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  have hc : ∀ i, ∫ x, (starRingEnd ℂ) (g x) * cis (r i x) ∂ν = 0 := by
    intro i
    obtain ⟨j, hj⟩ := hlin {i} fun _ => -1
    have h1 := congrArg (starRingEnd ℂ) (h j)
    rw [← integral_conj, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h2 : r j x = -r i x := by rw [hj x, Finset.sum_singleton, neg_one_mul]
    simp only [map_mul]
    rw [h2, cis_neg_eq_conj, Complex.conj_conj]
  have hb : ∀ (u : Ω → ℂ), Integrable u ν → ∀ i, Integrable (fun x => u x * cis (r i x)) ν :=
    fun u hu i => hu.mul_bdd (c := 1) (hm i) (ae_of_all _ fun x => (norm_cis_eq _).le)
  have hre : ∫ x in B, (g x).re ∂ν = 0 := by
    refine setIntegral_real_eq_zero_of_cis ν r hr hlin _ hg.re (fun i => ?_) B hB
    have h1 : ∫ x, (g x * cis (r i x) + (starRingEnd ℂ) (g x) * cis (r i x)) / 2 ∂ν = 0 := by
      rw [integral_div, integral_add (hb g hg i) (hb _ hgc i), h i, hc i]
      simp
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ((g x).re : ℂ) * cis (r i x) = _
    rw [Complex.re_eq_add_conj]
    ring
  have him : ∫ x in B, (g x).im ∂ν = 0 := by
    refine setIntegral_real_eq_zero_of_cis ν r hr hlin _ hg.im (fun i => ?_) B hB
    have h1 : ∫ x, (g x * cis (r i x) - (starRingEnd ℂ) (g x) * cis (r i x)) / (2 * Complex.I)
        ∂ν = 0 := by
      rw [integral_div, integral_sub (hb g hg i) (hb _ hgc i), h i, hc i]
      simp
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ((g x).im : ℂ) * cis (r i x) = _
    rw [Complex.im_eq_sub_conj]
    ring
  have h3 := integral_re_add_im (𝕜 := ℂ) (hg.restrict (s := B))
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at h3
  rw [← h3, hre, him]
  simp

/-- The Green energy is continuous under uniform convergence of tests supported in a fixed
compact subset of a bounded open set. -/
theorem tendsto_greenCov_self {D : Opens ℂ} (hD : Bornology.IsBounded (D : Set ℂ)) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ D) (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hg : ContDiff ℝ ∞ g)
    (hfK : ∀ n, tsupport (f n) ⊆ K) (hgK : tsupport g ⊆ K)
    (hlim : TendstoUniformly f g atTop) :
    Tendsto (fun n => greenCov D (f n) (f n)) atTop (𝓝 (greenCov D g g)) := by
  have hadm : ZBAdmissible D := zbAdmissible_of_isBounded hD
  obtain ⟨L, hL, hKL, hLD⟩ := exists_compact_between hK D.isOpen hKD
  obtain ⟨b, hb0, hb1, hb01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (modelWithCornersSelf ℝ ℂ) (n := ⊤) (s := (interior L)ᶜ) (t := K)
    isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKL)
  have hbL : tsupport (b : ℂ → ℝ) ⊆ L := by
    refine closure_minimal (fun x hx => ?_) hL.isClosed
    by_contra hxL
    exact hx (hb0 fun hi => hxL (interior_subset hi))
  let ψ : TestOn D := ⟨b, b.contMDiff.contDiff,
    HasCompactSupport.of_support_subset_isCompact hL ((subset_tsupport _).trans hbL),
    hbL.trans hLD⟩
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => (hb01 x).1
  have hmk : ∀ u : ℂ → ℝ, ContDiff ℝ ∞ u → tsupport u ⊆ K → ∃ U : TestOn D, (U : ℂ → ℝ) = u :=
    fun u hu huK => ⟨⟨u, hu, HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport _).trans huK), huK.trans hKD⟩, rfl⟩
  have hint : ∀ (U : TestOn D) (v : ℂ → ℝ), v ∈ zeroSpace (D : Set ℂ) →
      Integrable fun x => v x * U x := by
    intro U v hv
    exact (hv.1.continuous.mul U.continuous).integrable_of_hasCompactSupport
      U.hasCompactSupport.mul_left
  have hvar : ∀ (U : TestOn D) (v : ℂ → ℝ), v ∈ zeroSpace (D : Set ℂ) → tsupport U ⊆ K →
      |∫ x, v x * U x| ≤ √(zeroGFFTestCov D U U) * √(dirichletEnergyOn D v) := by
    intro U v hv hUK
    have hV := zeroGFFTestCov_self_nonneg hadm U
    have hE : 0 ≤ dirichletEnergyOn D v :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    rcases hE.lt_or_eq with hE0 | hE0
    · have h1 : ENNReal.ofReal ((∫ x, v x * U x) ^ 2 / dirichletEnergyOn D v) ≤
          ENNReal.ofReal (zeroGFFTestCov D U U) := by
        rw [ofReal_zeroGFFTestCov_self hadm U]
        exact le_iSup₂ (f := fun w (_ : w ∈ {w ∈ zeroSpace (D : Set ℂ) |
          0 < dirichletEnergyOn D w}) =>
          ENNReal.ofReal ((∫ x, w x * U x) ^ 2 / dirichletEnergyOn D w)) v ⟨hv, hE0⟩
      have h2 := (ENNReal.ofReal_le_ofReal_iff hV).1 h1
      rw [div_le_iff₀ hE0] at h2
      rw [← Real.sqrt_mul hV]
      exact Real.abs_le_sqrt h2
    · obtain ⟨C, hC⟩ := U.hasCompactSupport.exists_bound_of_continuous U.continuous
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      have hvψ := integral_abs_mul_le hadm ψ hψ0 hv
      rw [← hE0, Real.sqrt_zero, mul_zero] at hvψ
      have hvψi : Integrable fun x => |v x| * ψ x := by
        refine (hint ψ v hv).norm.congr (ae_of_all _ fun x => ?_)
        change ‖v x * ψ x‖ = |v x| * ψ x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 x)]
      have h1 : |∫ x, v x * U x| ≤ C * ∫ x, |v x| * ψ x := by
        rw [← integral_const_mul, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hvψi.const_mul C) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hx : x ∈ K
        · rw [show ψ x = 1 from hb1 hx, mul_one, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hUK h), abs_zero, mul_zero]
          exact mul_nonneg hC0 (mul_nonneg (abs_nonneg _) (hψ0 x))
      have h2 : |∫ x, v x * U x| ≤ 0 := h1.trans (mul_nonpos_of_nonneg_of_nonpos hC0 hvψ)
      exact h2.trans (by positivity)
  have hcmp : ∀ (U1 U2 : TestOn D), tsupport U1 ⊆ K → tsupport U2 ⊆ K → ∀ ε : ℝ, 0 ≤ ε →
      (∀ x, |U1 x - U2 x| ≤ ε) →
      √(zeroGFFTestCov D U1 U1) ≤ √(zeroGFFTestCov D U2 U2) + ε * √(zeroGFFTestCov D ψ ψ) := by
    intro U1 U2 h1 h2 ε hε hd
    set B := √(zeroGFFTestCov D U2 U2) + ε * √(zeroGFFTestCov D ψ ψ) with hB
    have hB0 : 0 ≤ B := by positivity
    refine (Real.sqrt_le_left hB0).2 ?_
    refine zeroGFFTestCov_le_of_forall hadm (sq_nonneg B) fun v hv => ?_
    have hE : 0 ≤ dirichletEnergyOn D v :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    have hvψ := integral_abs_mul_le hadm ψ hψ0 hv
    have hvψi : Integrable fun x => |v x| * ψ x := by
      refine (hint ψ v hv).norm.congr (ae_of_all _ fun x => ?_)
      change ‖v x * ψ x‖ = |v x| * ψ x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 x)]
    have hdiff : |(∫ x, v x * U1 x) - ∫ x, v x * U2 x| ≤ ε * ∫ x, |v x| * ψ x := by
      rw [← integral_sub (hint U1 v hv) (hint U2 v hv), ← integral_const_mul,
        ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hvψi.const_mul ε) (ae_of_all _ fun x => ?_)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ K
      · rw [show ψ x = 1 from hb1 hx, mul_one, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hd x) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (h1 h),
          image_eq_zero_of_notMem_tsupport fun h => hx (h2 h), sub_zero, abs_zero, mul_zero]
        exact mul_nonneg hε (mul_nonneg (abs_nonneg _) (hψ0 x))
    have h3 : |∫ x, v x * U1 x| ≤ B * √(dirichletEnergyOn D v) := by
      have h4 := hvar U2 v hv h2
      have h5 := hdiff.trans (mul_le_mul_of_nonneg_left hvψ hε)
      have h6 := abs_sub_abs_le_abs_sub (∫ x, v x * U1 x) (∫ x, v x * U2 x)
      rw [hB, add_mul, mul_assoc]
      linarith
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hE] at h7
  choose F hF using fun n => hmk (f n) (hf n) (hfK n)
  obtain ⟨G, hG⟩ := hmk g hg hgK
  have hs : Tendsto (fun n => √(zeroGFFTestCov D (F n) (F n))) atTop
      (𝓝 √(zeroGFFTestCov D G G)) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    set M := √(zeroGFFTestCov D ψ ψ) with hM
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have hε : 0 < δ / (M + 1) := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 hlim _ hε] with n hn
    have hd : ∀ x, |F n x - G x| ≤ δ / (M + 1) := fun x => by
      rw [show F n x = f n x from congrFun (hF n) x, show G x = g x from congrFun hG x,
        abs_sub_comm, ← Real.dist_eq]
      exact (hn x).le
    have hFK : tsupport (F n) ⊆ K := by rw [show ((F n : TestOn D) : ℂ → ℝ) = f n from hF n]; exact hfK n
    have hGK : tsupport G ⊆ K := by rw [show ((G : TestOn D) : ℂ → ℝ) = g from hG]; exact hgK
    have h1 := hcmp (F n) G hFK hGK _ hε.le hd
    have h2 := hcmp G (F n) hGK hFK _ hε.le fun x => by rw [abs_sub_comm]; exact hd x
    have h3 : δ / (M + 1) * M < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hsq := hs.pow 2
  simp only [Real.sq_sqrt (zeroGFFTestCov_self_nonneg hadm _)] at hsq
  have e1 : (fun n => greenCov D (f n) (f n)) = fun n => zeroGFFTestCov D (F n) (F n) :=
    funext fun n => by rw [hF n]
  rw [e1, ← hG]
  exact hsq

/-- The countable tests of a support index approximate every test supported in its compact,
uniformly and as arguments of a distribution. -/
theorem exists_supportSeq_tendsto (s : SupportIdx dWin) (φ : DiskTest)
    (hs : tsupport φ ⊆ supportK s) :
    ∃ m : ℕ → ℕ, TendstoUniformly (fun n => (supportTest s (m n) : ℂ → ℝ)) φ atTop ∧
      ∀ h : DiskField, Tendsto (fun n => h (supportTest s (m n))) atTop (𝓝 (h φ)) := by
  let φ' : 𝓓^{⊤}_{supportK s}(ℂ, ℝ) :=
    ContDiffMapSupportedIn.of_support_subset φ.contDiff ((subset_tsupport _).trans hs)
  have hcl : φ' ∈ closure (range (supportSeq s)) := by
    rw [(dense_supportSeq s).closure_range]
    exact mem_univ _
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose m hm using hu
  have hm' : (fun n => supportSeq s (m n)) = u := funext hm
  refine ⟨m, ?_, fun h => ?_⟩
  · have h1 := ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
      (n := ⊤) (K := supportK s) (E := ℂ) (F := ℝ)).continuous.tendsto φ').comp hlim
    have h2 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 h1
    have e : (fun n => (supportTest s (m n) : ℂ → ℝ)) = fun n => (u n : ℂ → ℝ) := by
      funext n
      rw [← hm n]
      rfl
    rw [e]
    exact h2
  · have h1 := ((h.continuous.comp (TestFunction.continuous_ofSupportedIn s.2)).tendsto φ').comp
      hlim
    have e1 : (fun n => h (supportTest s (m n))) =
        fun n => h (TestFunction.ofSupportedIn s.2 (u n)) := by
      funext n
      rw [← hm n]
      rfl
    have e2 : TestFunction.ofSupportedIn s.2 φ' = φ := TestFunction.ext fun _ => rfl
    rw [e1, ← e2]
    exact h1

theorem tsupport_supportTest (s : SupportIdx dWin) (n : ℕ) :
    tsupport (supportTest s n : ℂ → ℝ) ⊆ supportK s :=
  (supportSeq s n).tsupport_subset

end IGBlueprint.Lib.N34_2
