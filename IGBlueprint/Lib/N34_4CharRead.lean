import IGBlueprint.Lib.N34_4CharShift

/-! Node 34.4, `bandNoise`, a probability step of `disk_gauss`: conditioning on a family of
real observations, of any cardinality, follows from the identity of the characteristic
functions of finitely many of them on every event of the other condition. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- The real case of `setIntegral_eq_zero_of_char`. -/
theorem setIntegral_eq_zero_of_char_real {Ω Z ι : Type} [MeasurableSpace Ω]
    [MeasurableSpace Z] {J : Measure Ω} {V : Ω → Z × (ι → ℝ)} (hV : Measurable V)
    {u : Ω → ℝ} (hu : Measurable u) (hui : Integrable u J)
    (h : ∀ (I : Finset ι) (t : ι → ℝ) (A : Set Z), MeasurableSet A →
      ∫ ω in (fun ω => (V ω).1) ⁻¹' A, (u ω : ℂ) * cis (∑ i ∈ I, t i * (V ω).2 i) ∂J = 0)
    (B : Set (Z × (ι → ℝ))) (hB : MeasurableSet B) : ∫ ω in V ⁻¹' B, u ω ∂J = 0 := by
  have hW : Measurable fun ω => (V ω).1 := measurable_fst.comp hV
  have hY : Measurable fun ω => (V ω).2 := measurable_snd.comp hV
  have basic : ∀ (A : Set Z), MeasurableSet A → ∀ (I : Finset ι) (S : Set (I → ℝ)),
      MeasurableSet S → ∫ ω in V ⁻¹' (A ×ˢ cylinder I S), u ω ∂J = 0 := by
    intro A hA I S hS
    set R : Ω → I → ℝ := fun ω => I.restrict (V ω).2 with hR
    have hRm : Measurable R := (Finset.measurable_restrict I).comp hY
    set E : Set Ω := (fun ω => (V ω).1) ⁻¹' A with hE
    set ν : (Ω → ℝ) → Measure (I → ℝ) := fun v =>
      ((J.restrict E).withDensity fun ω => ENNReal.ofReal (v ω)).map R with hν
    have hfin : ∀ v : Ω → ℝ, Integrable v J → IsFiniteMeasure (ν v) := by
      intro v hv
      have : IsFiniteMeasure ((J.restrict E).withDensity fun ω => ENNReal.ofReal (v ω)) :=
        isFiniteMeasure_withDensity (hv.restrict (s := E)).lintegral_lt_top.ne
      exact Measure.isFiniteMeasure_map _ _
    have := hfin u hui
    have := hfin (fun ω => -u ω) hui.neg
    have key : ν u = ν (fun ω => -u ω) := by
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      rw [charFunDual_apply, charFunDual_apply]
      have hL : Measurable fun v : I → ℝ => Complex.exp ((L v : ℂ) * Complex.I) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).measurable
      set t : ι → ℝ := fun i => if hi : i ∈ I then L (Pi.single ⟨i, hi⟩ 1) else 0 with ht
      have hsum : ∀ ω, L (R ω) = ∑ i ∈ I, t i * (V ω).2 i := by
        intro ω
        have hv : ∀ v : I → ℝ, L v = ∑ i : I, v i * L (Pi.single i 1) := by
          intro v
          conv_lhs => rw [← Finset.univ_sum_single v]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : (Pi.single i (v i) : I → ℝ) = v i • Pi.single i (1:ℝ) := by
            rw [← Pi.single_smul', smul_eq_mul, mul_one]
          rw [this, map_smul, smul_eq_mul]
        rw [hv, ← Finset.sum_coe_sort I]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ht, dif_pos i.2]
        rw [mul_comm]
        rfl
      have hcm : Measurable fun ω => cis (L (R ω)) := by
        unfold cis
        exact hL.comp hRm
      have hint : ∀ v : Ω → ℝ, Measurable v →
          ∫ x, Complex.exp ((L x : ℂ) * Complex.I) ∂(ν v)
            = ∫ ω in E, ((v ω).toNNReal : ℝ) • cis (L (R ω)) ∂J := by
        intro v hv
        rw [hν, integral_map hRm.aemeasurable hL.aestronglyMeasurable]
        have e : (fun ω => ENNReal.ofReal (v ω))
            = fun ω => (((v ω).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
        rw [e, integral_withDensity_eq_integral_smul hv.real_toNNReal]
        rfl
      have hi : ∀ v : Ω → ℝ, Measurable v → Integrable v J →
          Integrable (fun ω => ((v ω).toNNReal : ℝ) • cis (L (R ω))) (J.restrict E) := by
        intro v hv hvi
        refine Integrable.mono' (hvi.restrict (s := E)).norm
          ((hv.real_toNNReal.coe_nnreal_real.aestronglyMeasurable).smul
            hcm.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
        rw [norm_smul, norm_cis, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal']
        exact max_le (le_abs_self _) (abs_nonneg _)
      rw [hint u hu, hint (fun ω => -u ω) hu.neg, ← sub_eq_zero]
      refine (integral_sub (hi u hu hui)
        (hi (fun ω => -u ω) hu.neg hui.neg)).symm.trans ?_
      rw [← h I t A hA]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show ((u ω).toNNReal : ℝ) • cis (L (R ω)) - ((-u ω).toNNReal : ℝ) • cis (L (R ω))
        = (u ω : ℂ) * cis (∑ i ∈ I, t i * (V ω).2 i)
      rw [← sub_smul, Real.coe_toNNReal', Real.coe_toNNReal',
        max_zero_sub_max_neg_zero_eq_self, Complex.real_smul, hsum]
    have hval : ∀ v : Ω → ℝ, ν v S = ∫⁻ ω in R ⁻¹' S ∩ E, ENNReal.ofReal (v ω) ∂J := by
      intro v
      rw [hν, Measure.map_apply hRm hS, withDensity_apply _ (hRm hS),
        Measure.restrict_restrict (hRm hS)]
    have hpre : V ⁻¹' (A ×ˢ cylinder I S) = R ⁻¹' S ∩ E := by
      ext ω
      simp only [mem_preimage, mem_prod, mem_cylinder, mem_inter_iff, hE, hR]
      exact and_comm
    rw [hpre, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hui.restrict,
      ← hval u, ← hval (fun ω => -u ω), key, sub_self]
  have total : ∫ ω, u ω ∂J = 0 := by
    have := basic univ MeasurableSet.univ ∅ univ MeasurableSet.univ
    rwa [cylinder_univ, univ_prod_univ, preimage_univ, setIntegral_univ] at this
  have hgen : (inferInstance : MeasurableSpace (Z × (ι → ℝ)))
      = MeasurableSpace.generateFrom (image2 (· ×ˢ ·) {A : Set Z | MeasurableSet A}
          (measurableCylinders fun _ : ι => ℝ)) :=
    (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
      generateFrom_measurableCylinders isCountablySpanning_measurableSet
      ⟨fun _ => univ, fun _ => (mem_measurableCylinders _).2
        ⟨∅, univ, MeasurableSet.univ, (cylinder_univ _).symm⟩, iUnion_const _⟩).symm
  have hpi : IsPiSystem (image2 (· ×ˢ ·) {A : Set Z | MeasurableSet A}
      (measurableCylinders fun _ : ι => ℝ)) :=
    MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_measurableCylinders
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic t ht =>
    obtain ⟨A, hA, C, hC, rfl⟩ := ht
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hC
    exact basic A hA I S hS
  | compl t htm ih =>
    rw [preimage_compl, setIntegral_compl (hV htm) hui, ih, total, sub_zero]
  | iUnion f hdisj hfm ih =>
    rw [preimage_iUnion, integral_iUnion (fun i => hV (hfm i))
      (fun i j hij => (hdisj hij).preimage V) hui.integrableOn]
    simp only [ih, tsum_zero]

/-- A function whose integral against the characteristic functions of finitely many of
the observations vanishes on every event of the other condition has vanishing integral
on every event of the condition and all the observations together. -/
theorem setIntegral_eq_zero_of_char {Ω Z ι : Type} [MeasurableSpace Ω]
    [MeasurableSpace Z] {J : Measure Ω} {V : Ω → Z × (ι → ℝ)} (hV : Measurable V)
    {d : Ω → ℂ} (hd : Integrable d J)
    (h : ∀ (I : Finset ι) (t : ι → ℝ) (A : Set Z), MeasurableSet A →
      ∫ ω in (fun ω => (V ω).1) ⁻¹' A, d ω * cis (∑ i ∈ I, t i * (V ω).2 i) ∂J = 0)
    (B : Set (Z × (ι → ℝ))) (hB : MeasurableSet B) : ∫ ω in V ⁻¹' B, d ω ∂J = 0 := by
  set d' := hd.1.mk d with hd'
  have hd'm : Measurable d' := hd.1.stronglyMeasurable_mk.measurable
  have hdd : d =ᵐ[J] d' := hd.1.ae_eq_mk
  have hd'i : Integrable d' J := hd.congr hdd
  have hY : Measurable fun ω => (V ω).2 := measurable_snd.comp hV
  have h' : ∀ (I : Finset ι) (t : ι → ℝ) (A : Set Z), MeasurableSet A →
      ∫ ω in (fun ω => (V ω).1) ⁻¹' A, d' ω * cis (∑ i ∈ I, t i * (V ω).2 i) ∂J = 0 := by
    intro I t A hA
    rw [← h I t A hA]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hdd] with ω e
    rw [e]
  have hci : ∀ (I : Finset ι) (t : ι → ℝ) (E : Set Ω),
      Integrable (fun ω => d' ω * cis (∑ i ∈ I, t i * (V ω).2 i)) (J.restrict E) := by
    intro I t E
    have hs : Measurable fun ω => ∑ i ∈ I, t i * (V ω).2 i :=
      Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hY).const_mul _
    have hcm : Measurable fun ω => cis (∑ i ∈ I, t i * (V ω).2 i) := by
      unfold cis
      exact Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp hs).mul_const _)
    refine Integrable.mono' (hd'i.restrict (s := E)).norm
      (hd'm.mul hcm).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_cis, mul_one]
  have hconj : ∀ (I : Finset ι) (t : ι → ℝ) (A : Set Z), MeasurableSet A →
      ∫ ω in (fun ω => (V ω).1) ⁻¹' A,
        starRingEnd ℂ (d' ω) * cis (∑ i ∈ I, t i * (V ω).2 i) ∂J = 0 := by
    intro I t A hA
    have := h' I (fun i => -t i) A hA
    have e : (fun ω => starRingEnd ℂ (d' ω) * cis (∑ i ∈ I, t i * (V ω).2 i))
        = fun ω => starRingEnd ℂ (d' ω * cis (∑ i ∈ I, (-t i) * (V ω).2 i)) := by
      funext ω
      rw [map_mul]
      congr 1
      unfold cis
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      simp only [neg_mul, Finset.sum_neg_distrib]
      push_cast
      ring
    rw [e, integral_conj, this, map_zero]
  have hci' : ∀ (I : Finset ι) (t : ι → ℝ) (E : Set Ω),
      Integrable (fun ω => starRingEnd ℂ (d' ω) * cis (∑ i ∈ I, t i * (V ω).2 i))
        (J.restrict E) := by
    intro I t E
    have hs : Measurable fun ω => ∑ i ∈ I, t i * (V ω).2 i :=
      Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hY).const_mul _
    have hcm : Measurable fun ω => cis (∑ i ∈ I, t i * (V ω).2 i) := by
      unfold cis
      exact Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp hs).mul_const _)
    refine Integrable.mono' (hd'i.restrict (s := E)).norm
      ((Complex.continuous_conj.measurable.comp hd'm).mul hcm).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_cis, mul_one, RCLike.norm_conj]
  have hre : ∫ ω in V ⁻¹' B, (d' ω).re ∂J = 0 := by
    refine setIntegral_eq_zero_of_char_real hV (u := fun ω => (d' ω).re)
      (Complex.measurable_re.comp hd'm) hd'i.re (fun I t A hA => ?_) B hB
    show ∫ ω in (fun ω => (V ω).1) ⁻¹' A,
      ((d' ω).re : ℂ) * cis (∑ i ∈ I, t i * (V ω).2 i) ∂J = 0
    have e : (fun ω => ((d' ω).re : ℂ) * cis (∑ i ∈ I, t i * (V ω).2 i))
        = fun ω => (1/2 : ℂ) * (d' ω * cis (∑ i ∈ I, t i * (V ω).2 i)
          + starRingEnd ℂ (d' ω) * cis (∑ i ∈ I, t i * (V ω).2 i)) := by
      funext ω
      rw [Complex.re_eq_add_conj]
      ring
    rw [e, integral_const_mul, integral_add (hci I t _) (hci' I t _), h' I t A hA,
      hconj I t A hA, add_zero, mul_zero]
  have him : ∫ ω in V ⁻¹' B, (d' ω).im ∂J = 0 := by
    refine setIntegral_eq_zero_of_char_real hV (u := fun ω => (d' ω).im)
      (Complex.measurable_im.comp hd'm) hd'i.im (fun I t A hA => ?_) B hB
    show ∫ ω in (fun ω => (V ω).1) ⁻¹' A,
      ((d' ω).im : ℂ) * cis (∑ i ∈ I, t i * (V ω).2 i) ∂J = 0
    have e : (fun ω => ((d' ω).im : ℂ) * cis (∑ i ∈ I, t i * (V ω).2 i))
        = fun ω => (1/(2 * Complex.I)) * (d' ω * cis (∑ i ∈ I, t i * (V ω).2 i)
          - starRingEnd ℂ (d' ω) * cis (∑ i ∈ I, t i * (V ω).2 i)) := by
      funext ω
      rw [Complex.im_eq_sub_conj]
      ring
    rw [e, integral_const_mul, integral_sub (hci I t _) (hci' I t _), h' I t A hA,
      hconj I t A hA, sub_zero, mul_zero]
  have e : ∫ ω in V ⁻¹' B, d ω ∂J = ∫ ω in V ⁻¹' B, d' ω ∂J :=
    integral_congr_ae (ae_restrict_of_ae hdd)
  rw [e]
  refine Complex.ext ?_ ?_
  · have := integral_re (hd'i.restrict (s := V ⁻¹' B))
    rw [Complex.zero_re]
    exact this.symm.trans hre
  · have := integral_im (hd'i.restrict (s := V ⁻¹' B))
    rw [Complex.zero_im]
    exact this.symm.trans him

end IGBlueprint.Lib.N34_4

end
