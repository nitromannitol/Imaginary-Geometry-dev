import IGBlueprint.Lib.N24_2_StopCode
import IGBlueprint.Lib.N24_2_StopSupport
import IGBlueprint.Lib.N24_2_TraceAgreement

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

def atRecord (a : CircleWord) (τ : Radial → ℝ≥0) (x : DiskPair) :=
  x.1.record a (τ x.1)

def compareRead (P Q : Measure DiskPair) (a : CircleWord) (τ : Radial → ℝ≥0)
    (A : Set ℂ) (f g : DiskField → ℂ) : Prop :=
  ∃ S : Set RMk.Rec, MeasurableSet S ∧
    (∀ᵐ r ∂P.map Prod.fst, r.record a (τ r) ∈ S ↔ A ⊆ r.dom (τ r)) ∧
    ∀ B : Set RMk.Rec, MeasurableSet B →
      (∫ x in (atRecord a τ) ⁻¹' (B ∩ S), f x.2 ∂P) =
      (∫ x in (atRecord a τ) ⁻¹' (B ∩ S), g x.2 ∂Q)

/-- The integral of a field reading over a history event, read from the conditional field. -/
theorem integral_history (P : Measure Run) [IsProbabilityMeasure P] (t : ℝ≥0)
    {E : Set RadialCode} (hE : MeasurableSet E) {f : DiskField → ℂ} (hf : Measurable f)
    (bf : ∀ h, ‖f h‖ ≤ 1) :
    (∫ x in hist t ⁻¹' E, f x.2 ∂P)
      = ∫ c in E, (∫ h, f h ∂fieldAt P t c) ∂P.map (hist t) := by
  have hhist : Measurable (hist t) := (measurable_stopRadialCode t).comp measurable_fst
  set F : RadialCode × Run → ℂ := fun p => E.indicator (fun _ => f p.2.2) p.1 with hF
  have hFm : Measurable F := by
    have h : F = (Prod.fst ⁻¹' E).indicator (fun p : RadialCode × Run => f p.2.2) := by
      funext p; simp only [hF, Set.indicator_apply, mem_preimage]
    rw [h]
    exact (hf.comp (measurable_snd.comp measurable_snd)).indicator (hE.preimage measurable_fst)
  have hFb : ∀ p, ‖F p‖ ≤ 1 := fun p => by
    refine (norm_indicator_le_norm_self (fun _ => f p.2.2) p.1).trans (bf _)
  have hgm : Measurable (fun x : Run => (hist t x, x)) := hhist.prodMk measurable_id
  have hcp : (P.map (hist t)) ⊗ₘ condDistrib id (hist t) P = P.map (fun x => (hist t x, x)) :=
    compProd_map_condDistrib hhist.aemeasurable measurable_id.aemeasurable
  haveI : IsProbabilityMeasure (P.map (hist t)) :=
    (Measure.isProbabilityMeasure_map_iff hhist.aemeasurable).2 inferInstance
  have hint : Integrable F ((P.map (hist t)) ⊗ₘ condDistrib id (hist t) P) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ hFb)
  have h1 : (∫ p, F p ∂((P.map (hist t)) ⊗ₘ condDistrib id (hist t) P))
      = ∫ x in hist t ⁻¹' E, f x.2 ∂P := by
    rw [hcp, integral_map hgm.aemeasurable hFm.aestronglyMeasurable,
      ← integral_indicator (hE.preimage hhist)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hF, Set.indicator_apply, mem_preimage]
  rw [← h1, Measure.integral_compProd hint, ← integral_indicator hE]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  unfold fieldAt
  by_cases hc : c ∈ E
  · simp only [hF, indicator_of_mem hc]
    rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  · simp only [hF, indicator_of_notMem hc, integral_zero]

theorem until_cut {q μ : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J K : Measure DiskPair} (hj : IsProbabilityMeasure J) (hk : IsProbabilityMeasure K)
    (hl : J.map Prod.fst = radial q μ a) (hl' : K.map Prod.fst = radial q μ a)
    [IsProbabilityMeasure (J.map pack)] [IsProbabilityMeasure (K.map pack)]
    {A : Set ℂ} (hc : IsCompact A) {f g : DiskField → ℂ}
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ h, ‖f h‖ ≤ 1) (bg : ∀ h, ‖g h‖ ≤ 1)
    (he : ∀ u : ℚ, let t := Real.toNNReal u
      ∀ᵐ c ∂(J.map pack).map (hist t), A ⊆ (decodeRadial c).dom t →
        (∫ h, f h ∂fieldAt (J.map pack) t c) = ∫ h, g h ∂fieldAt (K.map pack) t c)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ) :
    compareRead J K a τ A f g := by
  have hτ' : RecordStop (radial q μ a) Radial.past τ := hl ▸ hτ
  obtain ⟨S, hSm, hS⟩ := stop_support hq ha hτ' hc
  refine ⟨S, hSm, hl.symm ▸ hS, fun B hB => ?_⟩
  haveI : IsProbabilityMeasure (radial q μ a) :=
    hl ▸ (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hpack : Measurable pack :=
    (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd
  have hhist : ∀ t, Measurable (hist t) := fun t =>
    (measurable_stopRadialCode t).comp measurable_fst
  set lam : Measure RadialCode := (radial q μ a).map encodeRadial with hlam
  haveI : IsProbabilityMeasure lam :=
    (Measure.isProbabilityMeasure_map_iff measurable_encodeRadial.aemeasurable).2 inferInstance
  have hgood : ∀ᵐ r ∂radial q μ a, r.valid ∧ r.life = ⊤ ∧
      (Continuous r.W ∧ ∀ i, Continuous (r.V i)) := by
    filter_upwards [N24_1.ae_radial_solves_all (μ := μ) hq ha,
      N24_1.ae_life_eq_top_of_legal (μ := μ) hq ha] with r h1 h2
    exact ⟨h1.1, h2, ⟨h1.2.1, h1.2.2.1⟩⟩
  have hmapD : lam.map decodeRadial = radial q μ a := by
    rw [hlam, Measure.map_map measurable_decodeRadial measurable_encodeRadial]
    have h : (decodeRadial ∘ encodeRadial) =ᵐ[radial q μ a] id := by
      filter_upwards [hgood] with r hr
      exact decodeRadial_encode hr.2.2
    rw [Measure.map_congr h, Measure.map_id]
  have hlamgood : ∀ᵐ z ∂lam, (decodeRadial z).valid ∧ (decodeRadial z).life = ⊤ := by
    have h : ∀ᵐ r ∂lam.map decodeRadial, r.valid ∧ r.life = ⊤ := by
      rw [hmapD]
      filter_upwards [hgood] with r hr
      exact ⟨hr.1, hr.2.1⟩
    exact ae_of_ae_map measurable_decodeRadial.aemeasurable h
  have hlaw : ∀ (M : Measure DiskPair), M.map Prod.fst = radial q μ a → ∀ t,
      (M.map pack).map (hist t) = lam.map (stopRadialCode t) := by
    intro M hM t
    rw [hlam, ← hM, Measure.map_map measurable_encodeRadial measurable_fst,
      Measure.map_map (measurable_stopRadialCode t) (measurable_encodeRadial.comp measurable_fst),
      Measure.map_map (hhist t) hpack]
    rfl
  choose Ec R hEcm hRm hER using fun u : ℚ => stop_code hq ha hτ' (Real.toNNReal u)
  choose Es hEsm hEs using fun u : ℚ => survive_code A hc (Real.toNNReal u)
  set E : ℚ → Set RadialCode := fun u => Ec u ∩ R u ⁻¹' B ∩ Es u with hE
  have hEm : ∀ u, MeasurableSet (E u) := fun u =>
    ((hEcm u).inter (hRm u hB)).inter (hEsm u)
  set W : ℚ → Set Run := fun u => hist (Real.toNNReal u) ⁻¹' E u with hW
  set Good : Set Run → Prop := fun Z => ∃ (v : ℚ) (E' : Set RadialCode),
    MeasurableSet E' ∧ E' ⊆ Es v ∧ Z = hist (Real.toNNReal v) ⁻¹' E' with hGood
  set Φ : Set Run → Prop := fun Z =>
    (∫ x in Z, f x.2 ∂J.map pack) = ∫ x in Z, g x.2 ∂K.map pack with hΦ
  have hGm : ∀ Z, Good Z → MeasurableSet Z := by
    rintro Z ⟨v, E', hm, -, rfl⟩
    exact hm.preimage (hhist _)
  have hGW : ∀ u, Good (W u) := fun u =>
    ⟨u, E u, hEm u, inter_subset_right, rfl⟩
  have hGΦ : ∀ Z, Good Z → Φ Z := by
    rintro Z ⟨v, E', hm, hsub, rfl⟩
    set t := Real.toNNReal v with ht
    have hsurv : ∀ᵐ c ∂lam.map (stopRadialCode t), c ∈ Es v → A ⊆ (decodeRadial c).dom t := by
      refine N21_2.ae_map_pred_standard (measurable_stopRadialCode t)
        (p := fun c => c ∈ Es v → A ⊆ (decodeRadial c).dom t) ?_
      filter_upwards [hlamgood] with z hz hmem
      have h := (hEs v (z, Classical.arbitrary DiskField) hz.1 hz.2).1 hmem
      have hdom : (decodeRadial (stopRadialCode t z)).dom t = (decodeRadial z).dom t :=
        N27_1.DiskCongr.radialDomain_congr (hist_W_eqOn t z)
      rw [hdom]
      exact h
    change (∫ x in hist t ⁻¹' E', f x.2 ∂J.map pack)
      = ∫ x in hist t ⁻¹' E', g x.2 ∂K.map pack
    rw [integral_history _ t hm hf bf, integral_history _ t hm hg bg,
      show (K.map pack).map (hist t) = (J.map pack).map (hist t) by
        rw [hlaw K hl', hlaw J hl]]
    refine setIntegral_congr_ae hm ?_
    have h1 : ∀ᵐ c ∂(J.map pack).map (hist t), c ∈ Es v → A ⊆ (decodeRadial c).dom t := by
      rw [hlaw J hl]; exact hsurv
    filter_upwards [h1, he v] with c hc1 hc2 hcE
    exact hc2 (hc1 (hsub hcE))
  have hinter : ∀ Z Z', Good Z → Good Z' → Good (Z ∩ Z') := by
    have key : ∀ (v v' : ℚ) (E₁ E₂ : Set RadialCode), MeasurableSet E₁ → MeasurableSet E₂ →
        E₂ ⊆ Es v' → Real.toNNReal v ≤ Real.toNNReal v' →
        Good (hist (Real.toNNReal v) ⁻¹' E₁ ∩ hist (Real.toNNReal v') ⁻¹' E₂) := by
      intro v v' E₁ E₂ h1 h2 h3 hle
      refine ⟨v', stopRadialCode (Real.toNNReal v) ⁻¹' E₁ ∩ E₂,
        (h1.preimage (measurable_stopRadialCode _)).inter h2, inter_subset_right.trans h3, ?_⟩
      ext x
      have h : stopRadialCode (Real.toNNReal v) (hist (Real.toNNReal v') x)
          = hist (Real.toNNReal v) x := stopRadialCode_stop _ _ hle _
      simp only [preimage_inter, mem_inter_iff, mem_preimage, h]
    rintro Z Z' ⟨v, E₁, h1, h1s, rfl⟩ ⟨v', E₂, h2, h2s, rfl⟩
    rcases le_total (Real.toNNReal v) (Real.toNNReal v') with hle | hle
    · exact key v v' E₁ E₂ h1 h2 h2s hle
    · rw [inter_comm]
      exact key v' v E₂ E₁ h2 h1 h1s hle
  have hfi : ∀ Z : Set Run, IntegrableOn (fun x => f x.2) Z (J.map pack) := fun Z =>
    (Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun x => bf x.2)).integrableOn
  have hgi : ∀ Z : Set Run, IntegrableOn (fun x => g x.2) Z (K.map pack) := fun Z =>
    (Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun x => bg x.2)).integrableOn
  have hunion : ∀ s t : Set Run, MeasurableSet t → Φ s → Φ t → Φ (s ∩ t) → Φ (s ∪ t) := by
    intro s t ht h1 h2 h3
    have key : ∀ (M : Measure Run) (F : Run → ℂ), (∀ Z : Set Run, IntegrableOn F Z M) →
        (∫ x in s ∪ t, F x ∂M) + (∫ x in s ∩ t, F x ∂M)
          = (∫ x in s, F x ∂M) + ∫ x in t, F x ∂M := by
      intro M F hF
      rw [← integral_add_measure (hF _) (hF _), ← integral_add_measure (hF _) (hF _),
        Measure.restrict_union_add_inter s ht]
    have e1 := key (J.map pack) (fun x => f x.2) hfi
    have e2 := key (K.map pack) (fun x => g x.2) hgi
    simp only [hΦ] at h1 h2 h3 ⊢
    rw [h1, h2, h3, ← e2] at e1
    exact add_right_cancel e1
  have hfin : ∀ F : Finset ℚ, Φ (⋃ u ∈ F, W u) ∧ ∀ Z, Good Z → Φ (Z ∩ ⋃ u ∈ F, W u) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun Z _ => ?_⟩ <;> simp [hΦ]
    | insert v F _ ih =>
      have hUm : MeasurableSet (⋃ u ∈ F, W u) :=
        Finset.measurableSet_biUnion F fun u _ => hGm _ (hGW u)
      rw [Finset.set_biUnion_insert]
      refine ⟨hunion _ _ hUm (hGΦ _ (hGW v)) ih.1 (ih.2 _ (hGW v)), fun Z hZ => ?_⟩
      rw [inter_union_distrib_left]
      refine hunion _ _ ((hGm _ hZ).inter hUm) (hGΦ _ (hinter _ _ hZ (hGW v))) (ih.2 _ hZ) ?_
      have h : Z ∩ W v ∩ (Z ∩ ⋃ u ∈ F, W u) = (Z ∩ W v) ∩ ⋃ u ∈ F, W u := by
        ext x; simp only [mem_inter_iff]; tauto
      rw [h]
      exact ih.2 _ (hinter _ _ hZ (hGW v))
  have hall : Φ (⋃ u, W u) := by
    set e : ℕ → ℚ := ⇑(Denumerable.eqv ℚ).symm with hee
    set V : ℕ → Set Run := fun n => ⋃ u ∈ (Finset.range n).image e, W u with hV
    have hVm : ∀ n, MeasurableSet (V n) := fun n =>
      Finset.measurableSet_biUnion _ fun u _ => hGm _ (hGW u)
    have hmono : Monotone V := fun m n hmn =>
      biUnion_subset_biUnion_left (Finset.coe_subset.2
        (Finset.image_subset_image (Finset.range_mono hmn)))
    have hU : (⋃ n, V n) = ⋃ u, W u := by
      refine Subset.antisymm (iUnion_subset fun n => iUnion₂_subset fun u _ =>
        subset_iUnion W u) (iUnion_subset fun u => ?_)
      refine subset_iUnion_of_subset (Denumerable.eqv ℚ u + 1) ?_
      refine subset_biUnion_of_mem (u := W) ?_
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨Denumerable.eqv ℚ u,
        Finset.self_mem_range_succ _, ?_⟩)
      exact (Denumerable.eqv ℚ).symm_apply_apply u
    have h1 := tendsto_setIntegral_of_monotone (μ := J.map pack) (f := fun x => f x.2)
      hVm hmono (hfi _)
    have h2 := tendsto_setIntegral_of_monotone (μ := K.map pack) (f := fun x => g x.2)
      hVm hmono (hgi _)
    rw [hU] at h1 h2
    have h : (fun n => ∫ x in V n, f x.2 ∂J.map pack)
        = fun n => ∫ x in V n, g x.2 ∂K.map pack := funext fun n => (hfin _).1
    rw [h] at h1
    exact tendsto_nhds_unique h1 h2
  -- the stopped event is the union of the rational history events
  have hevent : ∀ᵐ r ∂radial q μ a, ∀ y : DiskPair, y.1 = r →
      (atRecord a τ y ∈ B ∩ S ↔ pack y ∈ ⋃ u, W u) := by
    have hER' : ∀ᵐ r ∂radial q μ a, ∀ u : ℚ,
        (stopRadialCode (Real.toNNReal u) (encodeRadial r) ∈ Ec u ↔ τ r ≤ Real.toNNReal u) ∧
        (τ r ≤ Real.toNNReal u →
          R u (stopRadialCode (Real.toNNReal u) (encodeRadial r)) = r.record a (τ r)) :=
      ae_all_iff.2 hER
    filter_upwards [hgood, hER', hS] with r hr hcode hsup y hy
    have hD : decodeRadial (encodeRadial r) = r := decodeRadial_encode hr.2.2
    have hsv : ∀ u : ℚ, (stopRadialCode (Real.toNNReal u) (encodeRadial r) ∈ Es u ↔
        A ⊆ r.dom (Real.toNNReal u)) := by
      intro u
      have h := hEs u (encodeRadial r, Classical.arbitrary DiskField)
        (by rw [hD]; exact hr.1) (by rw [hD]; exact hr.2.1)
      rw [hD] at h
      exact h
    have hgen : ∀ d : ℝ≥0, diskGenerated r.W d := fun d =>
      hr.1.2 d (hr.2.1.symm ▸ ENNReal.coe_lt_top)
    have hanti : ∀ s t : ℝ≥0, s ≤ t → r.dom t ⊆ r.dom s :=
      fun s t hst => N23_1.radialDomain_mono_of_generated (hgen s) (hgen t) hst
    have hmem : ∀ u : ℚ, pack y ∈ W u ↔ τ r ≤ Real.toNNReal u ∧ r.record a (τ r) ∈ B ∧
        A ⊆ r.dom (Real.toNNReal u) := by
      intro u
      have h : hist (Real.toNNReal u) (pack y)
          = stopRadialCode (Real.toNNReal u) (encodeRadial r) := by
        rw [← hy]; rfl
      change hist (Real.toNNReal u) (pack y) ∈ E u ↔ _
      rw [h]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have ht := (hcode u).1.1 h1
        rw [mem_preimage, (hcode u).2 ht] at h2
        exact ⟨ht, h2, (hsv u).1 h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨(hcode u).1.2 h1, ?_⟩, (hsv u).2 h3⟩
        rw [mem_preimage, (hcode u).2 h1]
        exact h2
    have hat : atRecord a τ y = r.record a (τ r) := by rw [atRecord, hy]
    rw [hat, mem_inter_iff, hsup, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      have hcont : Continuous r.W := hr.2.2.1
      obtain ⟨t', ht', hA⟩ := survive_later hcont hr.1 hr.2.1 hc h2
      obtain ⟨u, k1, k2⟩ := exists_rat_btwn (show ((τ r : ℝ≥0) : ℝ) < t' by exact_mod_cast ht')
      have hu0 : (0 : ℝ) ≤ u := (τ r).coe_nonneg.trans k1.le
      have hTu : τ r ≤ Real.toNNReal u := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
        exact k1.le
      have hut : Real.toNNReal u ≤ t' := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
        exact k2.le
      exact ⟨u, (hmem u).2 ⟨hTu, h1, hA.trans (hanti _ _ hut)⟩⟩
    · rintro ⟨u, h⟩
      obtain ⟨h1, h2, h3⟩ := (hmem u).1 h
      exact ⟨h2, h3.trans (hanti _ _ h1)⟩
  have hUm : MeasurableSet (⋃ u, W u) := MeasurableSet.iUnion fun u => hGm _ (hGW u)
  have htr : ∀ (M : Measure DiskPair), M.map Prod.fst = radial q μ a →
      ∀ F : DiskField → ℂ, Measurable F →
      (∫ x in (atRecord a τ) ⁻¹' (B ∩ S), F x.2 ∂M) = ∫ x in ⋃ u, W u, F x.2 ∂M.map pack := by
    intro M hM F hF
    have hset : (atRecord a τ) ⁻¹' (B ∩ S) =ᵐ[M] pack ⁻¹' (⋃ u, W u) := by
      rw [Filter.eventuallyEqSet_iff]
      have h := ae_of_ae_map (μ := M) measurable_fst.aemeasurable
        (p := fun r => ∀ y : DiskPair, y.1 = r →
          (atRecord a τ y ∈ B ∩ S ↔ pack y ∈ ⋃ u, W u)) (by rw [hM]; exact hevent)
      filter_upwards [h] with y hy
      exact hy y rfl
    rw [Measure.restrict_congr_set hset,
      setIntegral_map (f := fun x : Run => F x.2) hUm
        (hF.comp measurable_snd).aestronglyMeasurable hpack.aemeasurable]
    rfl
  rw [htr J hl f hf, htr K hl' g hg]
  exact hall

end IGBlueprint.Lib.N24_2
