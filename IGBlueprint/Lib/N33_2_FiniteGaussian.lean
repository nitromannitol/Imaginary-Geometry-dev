import IGBlueprint.Lib.N33_2_Cores
import IGBlueprint.Lib.N33_2_Erase

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 13: the conditional law of the field given the remainder of a recorded
finite projection. -/

namespace IGBlueprint.Lib.N33_2

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem continuous_cis : Continuous cis := by
  unfold cis
  fun_prop

theorem norm_charGaussian_le (a : ℝ) {s : ℝ} (hs : 0 ≤ s) : ‖charGaussian a s‖ ≤ 1 := by
  unfold charGaussian
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp
  linarith

theorem charGaussian_eq_cis_mul (a s : ℝ) : charGaussian a s = cis a * charGaussian 0 s := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem memLp_field {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {m : ℂ → ℝ} {h : Ω → Fld U} (hh : GFF P h m) (ψ : Test U) :
    MemLp (fun x => h x ψ) 2 P := by
  have hX := (hh.2.2.gaussian.hasGaussianLaw_eval ψ).memLp_two
  have e : (fun x => h x ψ) =
      (fun x => h x ψ - ∫ z, m z * ψ z) + fun _ => ∫ z, m z * ψ z := by
    funext x
    simp
  rw [e]
  exact hX.add (memLp_const _)

theorem FiniteGaussian {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U) (G : MeasurableSpace Ω) (W : Ω → Window)
    (hG : G ≤ mΩ) (hw : ∀ᵐ x ∂P, W x ≤ U) (hr : letI := mΩ; Recorded P G W)
    (hu : Greenian U) (hm : Harmonic (points U) m) (hh : letI := mΩ; GFF P h m)
    (ht : letI := mΩ; ProjectionTest P G h m (points ∘ W))
    (d : ℕ → ℕ) (v : ∀ i, Fin (d i) → Test U) (r : ℕ → Ω → ℕ)
    (hc : (∀ i, OrthonormalTests (v i)) ∧ (∀ n, Measurable[G] (r n)) ∧
    (∀ᵐ x ∂P, ∀ n, (∀ i, tsupport (v (r n x) i) ⊆ points (W x)) ∧
      range (v (r n x)) ⊆ range (v (r (n+1) x))) ∧
    ∀ φ : Test U, ∀ᵐ x ∂P,
      Tendsto (fun n => ∑ i, (against (v (r n x) i) φ)^2)
        atTop (𝓝 (greenCov (points (W x)) φ φ))) :
    let R := fun n x => remainder (v (r n x)) m (h x)
    let J := fun n => G ⊔ (letI := mΩ; readSigma P (R n))
    ∀ n (φ : Test U),
      (condExp (J n) P (fun x => h x φ) =ᵐ[P] fun x => R n x φ) ∧
      (condExp (J n) P (fun x => cis (h x φ)) =ᵐ[P] fun x =>
        charGaussian (R n x φ) (∑ i, (against (v (r n x) i) φ)^2)) := by
  letI : MeasurableSpace Ω := mΩ
  intro R J n φ
  obtain ⟨hon, hrm, hnest, -⟩ := hc
  have hhm : Measurable h := hh.2.1
  have hΦ : Measurable fun p : ℕ × Fld U => remainder (v p.1) m p.2 :=
    measurable_from_prod_countable_right fun k => N4_1.measurable_remainder (v k) m
  have hRm : Measurable (R n) := hΦ.comp (((hrm n).mono hG le_rfl).prodMk hhm)
  have hJ : J n ≤ mΩ := sup_le hG (MeasurableSpace.generateFrom_le fun A hA => hA.1)
  have hRJ : Measurable[J n] (R n) := by
    refine measurable_iff_comap_le.2 ?_
    rintro _ ⟨C, hC, rfl⟩
    refine (le_sup_right : readSigma P (R n) ≤ J n) _
      (MeasurableSpace.measurableSet_generateFrom ⟨hRm hC, R n ⁻¹' C, ?_, .of_forall fun _ => Iff.rfl⟩)
    exact ⟨C, hC, rfl⟩
  set C : ℕ → Set Ω := fun j => r n ⁻¹' {j} with hC
  have hCG : ∀ j, MeasurableSet[G] (C j) := fun j => hrm n (measurableSet_singleton j)
  have hCm : ∀ j, MeasurableSet (C j) := fun j => hG _ (hCG j)
  have hCd : Pairwise (Function.onFun Disjoint C) := fun i j hij =>
    Disjoint.preimage _ (disjoint_singleton.2 hij)
  have hCu : ⋃ j, C j = univ := by
    ext x
    simp [hC]
  set K : ℕ → MeasurableSpace Ω := fun j => G ⊔ observed (remainder (v j) m ∘ h) with hK
  have hKle : ∀ j, K j ≤ mΩ := fun j =>
    sup_le hG ((N4_1.measurable_remainder (v j) m).comp hhm).comap_le
  set S : ℕ → Ω → ℝ := fun j x => remainder (v j) m (h x) φ with hS
  have hSK : ∀ j, Measurable[K j] (S j) := fun j =>
    (N25_2.measurable_eval φ).comp
      ((comap_measurable (remainder (v j) m ∘ h)).mono le_sup_right le_rfl)
  set s2 : ℕ → ℝ := fun j => ∑ i, (against (v j i) φ)^2 with hs2
  have hs20 : ∀ j, 0 ≤ s2 j := fun j => Finset.sum_nonneg fun i _ => sq_nonneg _
  set Z : ℕ → Ω → ℝ := fun j x => ∑ i, against (v j i) φ * coefficients (v j) m (h x) i with hZ
  have hSZ : ∀ j x, S j x = h x φ - Z j x := by
    intro j x
    simp only [hS, hZ, remainder]
    rw [sub_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul,
      N25_2.regular_apply ((v j i).continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet),
      mul_comm]
    rfl
  have hhφ : Integrable (fun x => h x φ) P := (memLp_field hh φ).integrable one_le_two
  have hZi : ∀ j, Integrable (Z j) P := by
    intro j
    refine integrable_finset_sum _ fun i _ => Integrable.const_mul ?_ _
    have e : (fun x => coefficients (v j) m (h x) i) =
        fun x => h x (dirTest (v j i)) - regular U m (dirTest (v j i)) := by
      funext x
      simp only [coefficients]
      rw [sub_apply]
    rw [e]
    exact ((memLp_field hh _).integrable one_le_two).sub (integrable_const _)
  have hSi : ∀ j, Integrable (S j) P := by
    intro j
    have e : S j = fun x => h x φ - Z j x := funext (hSZ j)
    rw [e]
    exact hhφ.sub (hZi j)
  have hZm : ∀ j, Measurable (Z j) := by
    intro j
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
    exact (measurable_pi_apply i).comp ((N4_1.measurable_coefficients (v j) m).comp hhm)
  have hcisi : ∀ f : Ω → ℝ, Measurable f → Integrable (fun x => cis (f x)) P := fun f hf =>
    Integrable.of_bound (continuous_cis.measurable.comp hf).aestronglyMeasurable 1
      (.of_forall fun x => (norm_cis _).le)
  -- the projection test on a cell
  have hcell : ∀ j (t : ℝ) (F : Set Ω), MeasurableSet[K j] F → F ⊆ C j →
      ∫ x in F, cis (t * Z j x) ∂P = ∫ x in F, charGaussian 0 (t ^ 2 * s2 j) ∂P := by
    intro j t F hF hFC
    have hpt := ht (d j) (v j) (hon j) (fun i => t * against (v j i) φ)
    have hY : (fun x => cis (∑ i, (t * against (v j i) φ) * coefficients (v j) m (h x) i)) =
        fun x => cis (t * Z j x) := by
      funext x
      congr 1
      rw [hZ]
      simp only [Finset.mul_sum, mul_assoc]
    have hvar : ∑ i, (t * against (v j i) φ) ^ 2 = t ^ 2 * s2 j := by
      rw [hs2]
      simp only [Finset.mul_sum, mul_pow]
    simp only at hpt
    rw [hY, hvar] at hpt
    rw [← setIntegral_condExp (hKle j) (hcisi _ ((hZm j).const_mul t)) hF]
    refine setIntegral_congr_ae (hKle j _ hF) ?_
    filter_upwards [hpt, hnest] with x h1 h2 hxF
    refine h1 fun i => ?_
    have hxj : r n x = j := hFC hxF
    subst hxj
    exact (h2 n).1 i
  have hmean : ∀ j (F : Set Ω), MeasurableSet[K j] F → F ⊆ C j →
      ∫ x in F, h x φ ∂P = ∫ x in F, S j x ∂P := by
    intro j F hF hFC
    have hsym : (P.restrict F).map (Z j) = (P.restrict F).map (fun x => -(Z j x)) := by
      refine Measure.ext_of_charFun (funext fun t => ?_)
      have hform : ∀ (f : Ω → ℝ), Measurable f → ∀ t : ℝ,
          charFun ((P.restrict F).map f) t = ∫ x in F, cis (t * f x) ∂P := by
        intro f hf t
        rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
        simp only [cis, Complex.ofReal_mul]
      rw [hform _ (hZm j), hform (fun x => -(Z j x)) (hZm j).neg]
      have e : (fun x => cis (t * -(Z j x))) = fun x => cis ((-t) * Z j x) := by
        funext x
        congr 1
        ring
      rw [e, hcell j t F hF hFC, hcell j (-t) F hF hFC, neg_sq]
    have h0 : ∫ x in F, Z j x ∂P = 0 := by
      have h1 : ∫ y, y ∂((P.restrict F).map (Z j)) = ∫ x in F, Z j x ∂P :=
        integral_map (hZm j).aemeasurable aestronglyMeasurable_id
      have h2 : ∫ y, y ∂((P.restrict F).map (fun x => -(Z j x))) = ∫ x in F, -(Z j x) ∂P :=
        integral_map (hZm j).neg.aemeasurable aestronglyMeasurable_id
      rw [hsym, h2, integral_neg] at h1
      linarith
    have e : S j = fun x => h x φ - Z j x := funext (hSZ j)
    rw [e, integral_sub hhφ.integrableOn (hZi j).integrableOn, h0, sub_zero]
  have hchar : ∀ j (F : Set Ω), MeasurableSet[K j] F → F ⊆ C j →
      ∫ x in F, cis (h x φ) ∂P = ∫ x in F, charGaussian (S j x) (s2 j) ∂P := by
    intro j F hF hFC
    set g : Ω → ℂ := fun x => cis (S j x) with hg
    set Y : Ω → ℂ := fun x => cis (Z j x) with hY
    have hgY : (fun x => cis (h x φ)) = fun x => g x * Y x := by
      funext x
      simp only [hg, hY, cis]
      rw [← Complex.exp_add, hSZ]
      congr 1
      push_cast
      ring
    have hgK : StronglyMeasurable[K j] g :=
      (continuous_cis.measurable.comp (hSK j)).stronglyMeasurable
    have hYi : Integrable Y P := hcisi _ (hZm j)
    have hgYi : Integrable (fun x => g x * Y x) P := by
      rw [← hgY]
      exact hcisi _ ((N25_2.measurable_eval φ).comp hhm)
    have hpull : P[fun x => g x * Y x | K j] =ᵐ[P] fun x => g x * (P[Y | K j]) x :=
      condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hgK hgYi hYi
    have hYc : ∀ᵐ x ∂P, x ∈ F → (P[Y | K j]) x = charGaussian 0 (s2 j) := by
      have hpt := ht (d j) (v j) (hon j) (fun i => against (v j i) φ)
      simp only at hpt
      filter_upwards [hpt, hnest] with x h1 h2 hxF
      refine h1 fun i => ?_
      have hxj : r n x = j := hFC hxF
      subst hxj
      exact (h2 n).1 i
    rw [hgY, ← setIntegral_condExp (hKle j) hgYi hF]
    refine setIntegral_congr_ae (hKle j _ hF) ?_
    filter_upwards [hpull, hYc] with x h1 h2 hxF
    rw [h1, h2 hxF, charGaussian_eq_cis_mul (S j x)]
  -- on a cell the tail sigma field is the fixed one
  have htrace : ∀ j (E : Set Ω), MeasurableSet[J n] E →
      ∃ F, MeasurableSet[K j] F ∧ (E ∩ C j : Set Ω) =ᵐ[P] (F ∩ C j : Set Ω) := by
    intro j
    let M : MeasurableSpace Ω :=
      { MeasurableSet' := fun E => ∃ F, MeasurableSet[K j] F ∧ (E ∩ C j : Set Ω) =ᵐ[P] (F ∩ C j : Set Ω)
        measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω (K j), ae_eq_refl _⟩
        measurableSet_compl := by
          rintro E ⟨F, hF, he⟩
          refine ⟨Fᶜ, hF.compl, eventuallyEq_set.2 ?_⟩
          filter_upwards [eventuallyEq_set.1 he] with x hx
          simp only [mem_inter_iff, mem_compl_iff] at hx ⊢
          tauto
        measurableSet_iUnion := by
          intro E hE
          choose F hF he using hE
          refine ⟨⋃ i, F i, MeasurableSet.iUnion hF, ?_⟩
          rw [iUnion_inter, iUnion_inter]
          exact EventuallyEq.countable_iUnion he }
    have hle : J n ≤ M := by
      refine sup_le (fun E hE => ?_) (MeasurableSpace.generateFrom_le fun A hA => ?_)
      · exact ⟨E, (le_sup_left : G ≤ K j) _ hE, ae_eq_refl _⟩
      obtain ⟨-, B', hB', hAB⟩ := hA
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB'
      refine ⟨(remainder (v j) m ∘ h) ⁻¹' B,
        (le_sup_right : observed (remainder (v j) m ∘ h) ≤ K j) _ ⟨B, hB, rfl⟩,
        eventuallyEq_set.2 ?_⟩
      filter_upwards [hAB] with x hx
      simp only [mem_inter_iff]
      refine and_congr_left fun hxC => ?_
      have hxj : r n x = j := hxC
      rw [hx]
      simp only [mem_preimage, Function.comp_apply, R]
      subst hxj
      rfl
    exact fun E hE => hle E hE
  -- summing over the cells
  have hsum : ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E']
      (f g : Ω → E') (f' g' : ℕ → Ω → E'), Integrable f P → Integrable g P →
      (∀ j x, x ∈ C j → f x = f' j x) → (∀ j x, x ∈ C j → g x = g' j x) →
      (∀ j (F : Set Ω), MeasurableSet[K j] F → F ⊆ C j → ∫ x in F, f' j x ∂P = ∫ x in F, g' j x ∂P) →
      ∀ E : Set Ω, MeasurableSet[J n] E → ∫ x in E, f x ∂P = ∫ x in E, g x ∂P := by
    intro E' _ _ f g f' g' hf hg hff hgg heq E hE
    have hEm : MeasurableSet E := hJ _ hE
    have hEu : E = ⋃ j, E ∩ C j := by rw [← inter_iUnion, hCu, inter_univ]
    have hd : Pairwise (Function.onFun Disjoint fun j => E ∩ C j) := fun i j hij =>
      (hCd hij).mono inter_subset_right inter_subset_right
    have hcut : ∀ j, ∫ x in E ∩ C j, f x ∂P = ∫ x in E ∩ C j, g x ∂P := by
      intro j
      obtain ⟨F, hF, he⟩ := htrace j E hE
      have hFC : MeasurableSet[K j] (F ∩ C j) := hF.inter ((le_sup_left : G ≤ K j) _ (hCG j))
      rw [setIntegral_congr_set he, setIntegral_congr_set he,
        setIntegral_congr_fun (hKle j _ hFC) fun x hx => hff j x hx.2,
        setIntegral_congr_fun (hKle j _ hFC) fun x hx => hgg j x hx.2]
      exact heq j _ hFC inter_subset_right
    rw [hEu, integral_iUnion (fun j => hEm.inter (hCm j)) hd hf.integrableOn,
      integral_iUnion (fun j => hEm.inter (hCm j)) hd hg.integrableOn]
    exact tsum_congr hcut
  -- integrability of the remainder
  have hbound : ∀ j, ∫ x in C j, ‖S j x‖ ∂P ≤ ∫ x in C j, ‖h x φ‖ ∂P := by
    intro j
    have hCK : MeasurableSet[K j] (C j) := (le_sup_left : G ≤ K j) _ (hCG j)
    have e : (C j).indicator (S j) =ᵐ[P] P[(C j).indicator (fun x => h x φ) | K j] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (hKle j) (hhφ.indicator (hCm j))
        (fun s _ _ => ((hSi j).indicator (hCm j)).integrableOn) (fun s hs _ => ?_)
        ((hSK j).indicator hCK).stronglyMeasurable.aestronglyMeasurable
      rw [setIntegral_indicator (hCm j), setIntegral_indicator (hCm j)]
      exact (hmean j _ (hs.inter hCK) inter_subset_right).symm
    have h1 := integral_abs_condExp_le (μ := P) (m := K j) ((C j).indicator (fun x => h x φ))
    rw [← integral_indicator (hCm j), ← integral_indicator (hCm j)]
    have e1 : (C j).indicator (fun x => ‖S j x‖) =ᵐ[P]
        fun x => |(P[(C j).indicator (fun x => h x φ) | K j]) x| := by
      filter_upwards [e] with x hx
      rw [← hx, ← Real.norm_eq_abs, norm_indicator_eq_indicator_norm]
    have e2 : (C j).indicator (fun x => ‖h x φ‖) =
        fun x => |(C j).indicator (fun x => h x φ) x| := by
      funext x
      rw [← Real.norm_eq_abs, norm_indicator_eq_indicator_norm]
    rw [integral_congr_ae e1, e2]
    exact h1
  have hRS : ∀ j x, x ∈ C j → R n x φ = S j x := by
    intro j x hx
    have hxj : r n x = j := hx
    subst hxj
    rfl
  have hRi : Integrable (fun x => R n x φ) P := by
    have hm' : Measurable fun x => R n x φ := (N25_2.measurable_eval φ).comp hRm
    refine ⟨hm'.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∀ j, ∫⁻ x in C j, ‖R n x φ‖ₑ ∂P ≤ ∫⁻ x in C j, ‖h x φ‖ₑ ∂P := by
      intro j
      rw [setLIntegral_congr_fun (hCm j) (fun x hx => by rw [hRS j x hx]),
        ← ofReal_integral_norm_eq_lintegral_enorm (hSi j).integrableOn,
        ← ofReal_integral_norm_eq_lintegral_enorm hhφ.integrableOn]
      exact ENNReal.ofReal_le_ofReal (hbound j)
    have hsplit : ∀ f : Ω → ℝ≥0∞, ∫⁻ x, f x ∂P = ∑' j, ∫⁻ x in C j, f x ∂P := by
      intro f
      rw [← lintegral_iUnion hCm hCd, hCu, setLIntegral_univ]
    rw [hsplit]
    refine (ENNReal.tsum_le_tsum hle).trans_lt ?_
    rw [← hsplit]
    exact hhφ.hasFiniteIntegral
  have hrj : Measurable[J n] (r n) := (hrm n).mono le_sup_left le_rfl
  refine ⟨?_, ?_⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq hJ hhφ (fun s _ _ => hRi.integrableOn)
      (fun s hs _ => ?_) ((N25_2.measurable_eval φ).comp hRJ).stronglyMeasurable.aestronglyMeasurable).symm
    exact (hsum ℝ (fun x => h x φ) (fun x => R n x φ) (fun _ x => h x φ) S hhφ hRi
      (fun _ _ _ => rfl) hRS hmean s hs).symm
  · set g : Ω → ℂ := fun x => charGaussian (R n x φ) (s2 (r n x)) with hg
    have hgm : Measurable[J n] g := by
      have h1 : Measurable[J n] fun x => R n x φ := (N25_2.measurable_eval φ).comp hRJ
      have h2 : Measurable[J n] fun x => s2 (r n x) := (measurable_of_countable s2).comp hrj
      have h3 : Measurable fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
        unfold charGaussian
        fun_prop
      exact h3.comp (h1.prodMk h2)
    have hgi : Integrable g P :=
      Integrable.of_bound (hgm.mono hJ le_rfl).aestronglyMeasurable 1
        (.of_forall fun x => norm_charGaussian_le _ (hs20 _))
    have hci : Integrable (fun x => cis (h x φ)) P := hcisi _ ((N25_2.measurable_eval φ).comp hhm)
    change P[fun x => cis (h x φ) | J n] =ᵐ[P] g
    refine (ae_eq_condExp_of_forall_setIntegral_eq hJ hci (fun s _ _ => hgi.integrableOn)
      (fun s hs _ => ?_) hgm.stronglyMeasurable.aestronglyMeasurable).symm
    refine (hsum ℂ (fun x => cis (h x φ)) g (fun _ x => cis (h x φ))
      (fun j x => charGaussian (S j x) (s2 j)) hci hgi (fun _ _ _ => rfl) (fun j x hx => ?_)
      hchar s hs).symm
    have hxj : r n x = j := hx
    simp only [hg, hRS j x hx, hxj]

end IGBlueprint.Lib.N33_2
