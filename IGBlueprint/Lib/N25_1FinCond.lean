import IGBlueprint.Lib.N25_1FinKnow
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Gauges

/-!
# Node 25.1: observations that are local given the field

`LocS H O P A`: every event of `A` depends on `H` only through `O`. The property is written as an
identity of finite measures, so that it passes to generated σ-algebras. It passes to completions,
to the join with `O`, to increasing unions, and to families that are independent given the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

variable {Ω : Type} {m A A' H O : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

set_option linter.overlappingInstances false in
/-- The conditional probability of an event. -/
def cp (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : Set Ω) : Ω → ℝ :=
  P[B.indicator fun _ => (1 : ℝ) | m]

set_option linter.overlappingInstances false in
/-- Every event of `A` is local. -/
def LocS (H O A : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  A ≤ mΩ ∧ ∀ B, MeasurableSet[H] B → ∀ D, MeasurableSet[A] D →
    P.real (D ∩ B) = ∫ x in D, cp O P B x ∂P

omit [IsProbabilityMeasure P] in
theorem ind_int [IsFiniteMeasure P] {B : Set Ω} (hB : MeasurableSet B) :
    Integrable (B.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator hB

omit [IsProbabilityMeasure P] in
theorem cp_bd (B : Set Ω) :
    ∀ᵐ x ∂P, |cp m P B x| ≤ 1 := by
  exact ae_bdd_abs_condExp_of_ae_bdd_abs (m := m) (μ := P) (R := (1 : ℝ))
    (f := B.indicator fun _ => (1 : ℝ)) (ae_of_all _ fun x => by
      by_cases hx : x ∈ B <;> simp [hx])

omit [IsProbabilityMeasure P] in
theorem cp_int (B : Set Ω) : Integrable (cp m P B) P := integrable_condExp

/-- Pulling out one conditional probability. -/
theorem int_mul_cp (hm : m ≤ mΩ) {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable[m] f P) (hf1 : ∀ᵐ x ∂P, |f x| ≤ 1) (hg : Integrable g P) :
    ∫ x, f x * (P[g | m]) x ∂P = ∫ x, f x * g x ∂P := by
  have hfg : Integrable (f * g) P := hg.bdd_mul (hf.mono hm) hf1
  have h1 := condExp_mul_of_aestronglyMeasurable_left hf hfg hg
  exact (integral_congr_ae h1).symm.trans (integral_condExp hm)

omit [IsProbabilityMeasure P] in
theorem setInt_ind {D : Set Ω} (hD : MeasurableSet D) (g : Ω → ℝ) :
    ∫ x in D, g x ∂P = ∫ x, D.indicator (fun _ => (1 : ℝ)) x * g x ∂P := by
  rw [← integral_indicator hD]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ D <;> simp [hx]

omit [IsProbabilityMeasure P] in
theorem real_inter {D B : Set Ω} (hD : MeasurableSet D) (hB : MeasurableSet B) :
    P.real (D ∩ B) = ∫ x, D.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) x ∂P := by
  rw [← setInt_ind hD, setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]

omit [IsProbabilityMeasure P] in
theorem ind_bd (B : Set Ω) : ∀ᵐ x ∂P, |B.indicator (fun _ => (1 : ℝ)) x| ≤ 1 :=
  ae_of_all _ fun x => by by_cases hx : x ∈ B <;> simp [hx]

/-- The two integrals in the definition, for one event `D`. -/
theorem loc_iff (hO : O ≤ H) (hH : H ≤ mΩ) {D : Set Ω} (hD : MeasurableSet D) :
    AEStronglyMeasurable[O] (cp H P D) P ↔
      ∀ B, MeasurableSet[H] B → P.real (D ∩ B) = ∫ x in D, cp O P B x ∂P := by
  have hOm := hO.trans hH
  have hBO : ∀ B, MeasurableSet[H] B → ∫ x in D, cp O P B x ∂P = ∫ x, cp O P B x * cp H P D x ∂P :=
    fun B hB => by
      have hg : AEStronglyMeasurable[H] (cp O P B) P :=
        (stronglyMeasurable_condExp.mono hO).aestronglyMeasurable
      rw [setInt_ind hD]
      simp_rw [mul_comm (D.indicator _ _)]
      exact (int_mul_cp hH hg (cp_bd (m := O) B) (ind_int hD)).symm
  have hDB : ∀ B, MeasurableSet[H] B → P.real (D ∩ B) = ∫ x in B, cp H P D x ∂P := fun B hB => by
    rw [inter_comm, real_inter (hH _ hB) hD, ← setInt_ind (hH _ hB)]
    exact (setIntegral_condExp hH (ind_int hD) hB).symm
  constructor
  · intro h B hB
    rw [hBO B hB, hDB B hB, setInt_ind (hH _ hB)]
    simp_rw [mul_comm _ (cp H P D _)]
    exact (int_mul_cp hOm h (cp_bd (m := H) D) (ind_int (hH _ hB))).symm
  · intro h
    have h1 : cp O P D =ᵐ[P] cp H P D := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hH (ind_int hD)
        (fun _ _ _ => (cp_int (m := O) D).integrableOn) (fun B hB _ => ?_)
        (stronglyMeasurable_condExp.mono hO).aestronglyMeasurable
      rw [setInt_ind (hH _ hB), setInt_ind (hH _ hB), ← real_inter (hH _ hB) hD, inter_comm,
        h B hB, setInt_ind hD]
      have e1 := int_mul_cp hOm (stronglyMeasurable_condExp (f := D.indicator fun _ => (1 : ℝ))
        (m := O) (μ := P)).aestronglyMeasurable (cp_bd (m := O) D) (ind_int (P := P) (hH _ hB))
      have e2 := int_mul_cp hOm (stronglyMeasurable_condExp (f := B.indicator fun _ => (1 : ℝ))
        (m := O) (μ := P)).aestronglyMeasurable (cp_bd (m := O) B) (ind_int (P := P) hD)
      calc _ = ∫ x, cp O P D x * B.indicator (fun _ => (1 : ℝ)) x ∂P := by simp_rw [mul_comm]
        _ = ∫ x, cp O P D x * cp O P B x ∂P := e1.symm
        _ = ∫ x, cp O P B x * cp O P D x ∂P := by simp_rw [mul_comm]
        _ = ∫ x, cp O P B x * D.indicator (fun _ => (1 : ℝ)) x ∂P := e2
        _ = _ := by simp_rw [mul_comm]
    exact stronglyMeasurable_condExp.aestronglyMeasurable.congr h1

theorem locS_iff (hO : O ≤ H) (hH : H ≤ mΩ) : LocS H O A P ↔
    A ≤ mΩ ∧ ∀ D, MeasurableSet[A] D → AEStronglyMeasurable[O] (cp H P D) P :=
  and_congr_right fun hA => ⟨fun h D hD => (loc_iff hO hH (hA _ hD)).2 fun B hB => h B hB D hD,
    fun h B hB D hD => (loc_iff hO hH (hA _ hD)).1 (h D hD) B hB⟩

/-- Generation by a π-system. -/
theorem locS_of_pi (hO : O ≤ H) (hH : H ≤ mΩ) {C : Set (Set Ω)} (hC : IsPiSystem C)
    (hCm : ∀ D ∈ C, MeasurableSet D)
    (h : ∀ B, MeasurableSet[H] B → ∀ D ∈ C, P.real (D ∩ B) = ∫ x in D, cp O P B x ∂P) :
    LocS H O (MeasurableSpace.generateFrom C) P := by
  have hle : MeasurableSpace.generateFrom C ≤ mΩ := MeasurableSpace.generateFrom_le hCm
  refine ⟨hle, fun B hB D hD => ?_⟩
  have hgi := cp_int (m := O) (P := P) B
  have huniv : P.real (univ ∩ B) = ∫ x in univ, cp O P B x ∂P := by
    rw [univ_inter, setIntegral_univ, cp, integral_condExp (hO.trans hH),
      integral_indicator (hH _ hB), setIntegral_const, smul_eq_mul, mul_one]
  induction D, hD using MeasurableSpace.induction_on_inter rfl hC with
  | empty => simp
  | basic D hD => exact h B hB D hD
  | compl D hD ih =>
    have hDm := hle _ hD
    have e1 : P.real (Dᶜ ∩ B) = P.real (univ ∩ B) - P.real (D ∩ B) := by
      rw [univ_inter, inter_comm, inter_comm D, ← sdiff_eq, ← measureReal_sdiff_add_inter hDm (s := B)]
      ring
    rw [e1, setIntegral_compl hDm hgi, ih, huniv, setIntegral_univ]
  | iUnion f hdis hf ih =>
    have hfm := fun i => hle _ (hf i)
    rw [integral_iUnion hfm hdis hgi.integrableOn, iUnion_inter, measureReal_def,
      measure_iUnion (fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left)
      (fun i => (hfm i).inter (hH _ hB)), ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
    exact tsum_congr ih

omit [IsProbabilityMeasure P] in
theorem LocS.mono (h : LocS H O A P) (hA : A' ≤ A) : LocS H O A' P :=
  ⟨hA.trans h.1, fun B hB D hD => h.2 B hB D (hA _ hD)⟩

omit [IsProbabilityMeasure P] in
theorem LocS.cmp (h : LocS H O A P) : LocS H O (cmp A P) P := by
  refine ⟨cmp_le, fun B hB D hD => ?_⟩
  obtain ⟨-, C, hC, hDC⟩ := hD
  have e : D =ᵐ[P] C := hDC.mono fun x hx => propext hx
  rw [setIntegral_congr_set e, ← h.2 B hB C hC]
  exact measureReal_congr (e.inter (ae_eq_refl B))

/-- What is read from the field inside may be added. -/
theorem LocS.sup (hO : O ≤ H) (hH : H ≤ mΩ) (h : LocS H O A P) : LocS H O (A ⊔ O) P := by
  let C : Set (Set Ω) := {D | ∃ s t, MeasurableSet[A] s ∧ MeasurableSet[O] t ∧ s ∩ t = D}
  have hC : IsPiSystem C := by
    rintro _ ⟨s, t, hs, ht, rfl⟩ _ ⟨s', t', hs', ht', rfl⟩ -
    exact ⟨s ∩ s', t ∩ t', hs.inter hs', ht.inter ht', inter_inter_inter_comm _ _ _ _⟩
  have hle : A ⊔ O ≤ MeasurableSpace.generateFrom C := by
    refine sup_le (fun s hs => ?_) fun t ht => ?_
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨s, univ, hs, @MeasurableSet.univ _ O, inter_univ _⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, t, @MeasurableSet.univ _ A, ht, univ_inter _⟩
  refine (locS_of_pi hO hH hC ?_ ?_).mono hle
  · rintro _ ⟨s, t, hs, ht, rfl⟩
    exact (h.1 _ hs).inter (hH _ (hO _ ht))
  · rintro B hB _ ⟨s, t, hs, ht, rfl⟩
    have htm := hH _ (hO _ ht)
    have hBm := hH _ hB
    rw [inter_assoc, h.2 _ ((hO _ ht).inter hB) s hs, ← setIntegral_indicator htm]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    have e : ((t ∩ B).indicator fun _ => (1 : ℝ)) = t.indicator (B.indicator fun _ => (1 : ℝ)) := by
      rw [indicator_indicator]
    have h1 := condExp_indicator (μ := P) (m := O) (ind_int (P := P) hBm) ht
    unfold cp
    rw [e]
    exact h1

theorem LocS.iSup_mono (hO : O ≤ H) (hH : H ≤ mΩ) {S : ℕ → MeasurableSpace Ω} (hS : Monotone S)
    (h : ∀ k, LocS H O (S k) P) : LocS H O (⨆ k, S k) P := by
  let C : Set (Set Ω) := ⋃ k, {D | MeasurableSet[S k] D}
  have hC : IsPiSystem C := isPiSystem_iUnion_of_monotone _
    (fun k => (@MeasurableSpace.isPiSystem_measurableSet Ω (S k))) fun i j hij => hS hij
  have hle : (⨆ k, S k) ≤ MeasurableSpace.generateFrom C := iSup_le fun k s hs =>
    MeasurableSpace.measurableSet_generateFrom (mem_iUnion.2 ⟨k, hs⟩)
  refine (locS_of_pi hO hH hC (fun D hD => ?_) fun B hB D hD => ?_).mono hle
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hD
    exact (h k).1 _ hk
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hD
    exact (h k).2 B hB D hk

/-- Families with the product rule for conditional probabilities. -/
theorem locS_family (hO : O ≤ H) (hH : H ≤ mΩ) {ι : Type} [Fintype ι] {S : ι → MeasurableSpace Ω}
    (h : ∀ i, LocS H O (S i) P)
    (hp : ∀ D : ι → Set Ω, (∀ i, MeasurableSet[S i] (D i)) →
      cp H P (⋂ i, D i) =ᵐ[P] fun x => ∏ i, cp H P (D i) x) : LocS H O (⨆ i, S i) P := by
  let C : Set (Set Ω) := {E | ∃ D : ι → Set Ω, (∀ i, MeasurableSet[S i] (D i)) ∧ ⋂ i, D i = E}
  have hC : IsPiSystem C := by
    rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩ -
    exact ⟨fun i => D i ∩ D' i, fun i => (hD i).inter (hD' i), iInter_inter_distrib _ _⟩
  have hle : (⨆ i, S i) ≤ MeasurableSpace.generateFrom C := iSup_le fun i s hs => by
    classical
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨fun j => if j = i then s else univ, fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using hs
      · simp [hj]
    · ext x; simp
  refine (locS_of_pi hO hH hC ?_ ?_).mono hle
  · rintro _ ⟨D, hD, rfl⟩
    exact MeasurableSet.iInter fun i => (h i).1 _ (hD i)
  · rintro B hB _ ⟨D, hD, rfl⟩
    refine (loc_iff hO hH (MeasurableSet.iInter fun i => (h i).1 _ (hD i))).1 ?_ B hB
    have h1 : ∀ i, AEStronglyMeasurable[O] (cp H P (D i)) P := fun i =>
      ((locS_iff hO hH).1 (h i)).2 _ (hD i)
    choose g hg hgD using h1
    refine ⟨fun x => ∏ i, g i x, Finset.stronglyMeasurable_fun_prod _ fun i _ => hg i, ?_⟩
    filter_upwards [hp D hD, ae_all_iff.2 hgD] with x h2 h3
    rw [h2]
    exact Finset.prod_congr rfl fun i _ => h3 i

/-- **Rays that are independent given the field satisfy the product rule.** -/
theorem prod_rule {ι X Y : Type} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X]
    {h : Ω → Y} {γ : Ω → ι → X} (hh : Measurable h) (hγ : ∀ i, Measurable fun x => γ x i)
    (hI : IndependentOver P h γ) (D : ι → Set Ω)
    (hD : ∀ i, MeasurableSet[cmp (observed fun x => (h x, γ x i)) P] (D i)) :
    cp (observed h) P (⋂ i, D i) =ᵐ[P] fun x => ∏ i, cp (observed h) P (D i) x := by
  obtain ⟨K, hG, hK⟩ := hI
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hG
  have hγm : Measurable γ := measurable_pi_iff.2 hγ
  -- conditional probabilities through the kernel
  have key : ∀ (E : Set Ω) (C : Set (Y × (ι → X))), MeasurableSet C →
      (∀ᵐ x ∂P, x ∈ E ↔ (h x, γ x) ∈ C) → MeasurableSet E →
      cp (observed h) P E =ᵐ[P] fun x => (κ (h x)).real (Prod.mk (h x) ⁻¹' C) := by
    intro E C hC hE hEm
    have hf : Measurable fun y => (κ y).real (Prod.mk y ⁻¹' C) :=
      (Kernel.measurable_kernel_prodMk_left hC).ennreal_toReal
    have hfi : Integrable (fun x => (κ (h x)).real (Prod.mk (h x) ⁻¹' C)) P :=
      Integrable.of_bound (hf.comp hh).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hh.comap_le (ind_int hEm)
      (fun _ _ _ => hfi.integrableOn) (fun B hB _ => ?_)
      (hf.comp (comap_measurable h)).stronglyMeasurable.aestronglyMeasurable).symm
    obtain ⟨B', hB', rfl⟩ := hB
    have hBm := hh hB'
    rw [setInt_ind hBm (E.indicator _), ← real_inter hBm hEm]
    have e1 : P.real (h ⁻¹' B' ∩ E) = (P.map fun x => (h x, γ x)).real (Prod.fst ⁻¹' B' ∩ C) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply (hh.prodMk hγm)
        ((measurable_fst hB').inter hC)]
      congr 1
      refine measure_congr (hE.mono fun x hx => propext ?_)
      show h x ∈ B' ∧ x ∈ E ↔ h x ∈ B' ∧ (h x, γ x) ∈ C
      rw [hx]
    rw [e1, hj, measureReal_def, Measure.compProd_apply ((measurable_fst hB').inter hC),
      lintegral_map (Kernel.measurable_kernel_prodMk_left ((measurable_fst hB').inter hC)) hh]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => measureReal_nonneg)
      (hf.comp hh).aestronglyMeasurable, ← lintegral_indicator hBm]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : h x ∈ B'
    · rw [indicator_of_mem (show x ∈ h ⁻¹' B' from hx), ofReal_measureReal]
      congr 1; ext z
      exact (and_iff_right hx).symm
    · rw [indicator_of_notMem (show x ∉ h ⁻¹' B' from hx)]
      have : Prod.mk (h x) ⁻¹' (Prod.fst ⁻¹' B' ∩ C) = ∅ :=
        eq_empty_of_forall_notMem fun z hz => hx hz.1
      rw [this, measure_empty]
  choose hDm C' hC' hDC using hD
  choose C hC hCC using hC'
  have hpm : ∀ i, Measurable fun y : Y × (ι → X) => (y.1, y.2 i) := fun i =>
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hE : ∀ i, ∀ᵐ x ∂P, x ∈ D i ↔ (h x, γ x) ∈ (fun y : Y × (ι → X) => (y.1, y.2 i)) ⁻¹' C i :=
    fun i => (hDC i).mono fun x hx => by rw [hx, ← hCC i]; rfl
  have h1 := key (⋂ i, D i) (⋂ i, (fun y : Y × (ι → X) => (y.1, y.2 i)) ⁻¹' C i)
    (MeasurableSet.iInter fun i => hpm i (hC i)) (by
      filter_upwards [ae_all_iff.2 hE] with x hx
      simp only [mem_iInter, hx]) (MeasurableSet.iInter hDm)
  have h2 := ae_all_iff.2 fun i => key (D i) _ (hpm i (hC i)) (hE i) (hDm i)
  filter_upwards [h1, h2, ae_of_ae_map hh.aemeasurable hκK, ae_of_ae_map hh.aemeasurable hK]
    with x h3 h4 h5 h6
  rw [h3]
  simp_rw [h4]
  rw [h5]
  have h7 := h6.meas_iInter (s := fun i => {z : ι → X | (h x, z i) ∈ C i}) fun i =>
    ⟨{w | (h x, w) ∈ C i}, measurable_prodMk_left (hC i), rfl⟩
  have e : Prod.mk (h x) ⁻¹' (⋂ i, (fun y : Y × (ι → X) => (y.1, y.2 i)) ⁻¹' C i) =
      ⋂ i, {z : ι → X | (h x, z i) ∈ C i} := by ext z; simp
  rw [e, measureReal_def, h7, ENNReal.toReal_prod]
  rfl

end IGBlueprint.Lib.N25_1Fin
