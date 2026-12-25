import MoT.POIAH

/-!
# Marks: `Lev.CondIndepMarks`, and from the points to the marked points
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIA

/-- The measure `∑_{v ∈ J} δ_{(v, m v)}` of `{v} × C`. -/
theorem markMeasure_singleton {S : Type*} [MeasurableSpace S] {J : Set ℝ≥0} {m : ℝ≥0 → S} {v : ℝ≥0} (hv : v ∈ J) {C : Set S}
    (hC : MeasurableSet C) : markMeasure J m ({v} ×ˢ C) = C.indicator 1 (m v) := by
  have hvC : MeasurableSet (({v} : Set ℝ≥0) ×ˢ C) := (measurableSet_singleton v).prod hC
  rw [markMeasure, Measure.sum_apply _ hvC, tsum_eq_single (⟨v, hv⟩ : J)]
  · rw [Measure.dirac_apply' _ hvC]
    by_cases h : m v ∈ C <;> simp [h]
  · intro w hw
    rw [Measure.dirac_apply' _ hvC, indicator_of_notMem]
    exact fun h => hw (Subtype.ext h.1)

/-- Marks in the sense of `Lev.CondIndepMarks`. -/
theorem condMarks_aux {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {μ : Measure ℝ≥0} [SigmaFinite μ]
    {K : Kernel ℝ≥0 S} [IsMarkovKernel K] {J : Ω → Set ℝ≥0} {m : ℝ≥0 → Ω → S}
    (h : IsPoisson (fun ω => markMeasure (J ω) fun v => m v ω) (μ ⊗ₘ K) P)
    (hN : AEMeasurable (fun ω => markMeasure (J ω) fun v => m v ω) P) :
    CondIndepMarks P (MeasurableSpace.comap (fun ω => (markMeasure (J ω) fun v => m v ω).map Prod.fst) inferInstance) J m
      fun v _ => K v := by
  intro r V hV hVJ hVi G hG A hA
  choose v hv hVv using fun i => (hV i).exists_eq_measurable_comp
  obtain ⟨G', hG', rfl⟩ := hG
  have hVv' : ∀ i ω, V i ω = v i ((markMeasure (J ω) fun v => m v ω).map Prod.fst) := fun i ω => congrFun (hVv i) ω
  have h1 := marks_aux h hN hv ?_ ?_ hG' hA
  · refine (measure_congr ?_).trans (h1.trans ?_)
    · filter_upwards [hVJ] with ω hω
      refine propext (and_congr Iff.rfl (forall_congr' fun i => ?_))
      show m (V i ω) ω ∈ A i ↔ (markMeasure (J ω) fun v => m v ω) ({v i _} ×ˢ (A i)ᶜ) = 0
      rw [← hVv' i ω, markMeasure_singleton (hω i) (hA i).compl]
      by_cases hx : m (V i ω) ω ∈ A i <;> simp [hx]
    · refine lintegral_congr fun ω => Finset.prod_congr rfl fun i _ => ?_
      rw [← hVv' i ω]
  · filter_upwards [hVJ] with ω hω i
    rw [← hVv' i ω, Measure.map_apply measurable_fst (measurableSet_singleton _), ← prod_univ,
      markMeasure_singleton (hω i) MeasurableSet.univ]
    simp
  · filter_upwards [hVi] with ω hω
    simpa only [← hVv'] using hω

/-! ## From the points to the marked points -/

section Marked

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Independent marks at finitely many points, as a kernel. -/
def piK {ι : Type*} [Fintype ι] (K : Kernel S T) [IsMarkovKernel K] : Kernel (ι → S) (ι → T) where
  toFun s := Measure.pi fun i => K (s i)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨A, hA, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ =>
      (Kernel.measurable_coe K (hA i (mem_univ i))).comp (measurable_pi_apply i)

theorem piK_apply {ι : Type*} [Fintype ι] (K : Kernel S T) [IsMarkovKernel K] (s : ι → S) : piK K s = Measure.pi fun i => K (s i) := rfl

instance {ι : Type*} [Fintype ι] (K : Kernel S T) [IsMarkovKernel K] : IsMarkovKernel (piK (ι := ι) K) :=
  ⟨fun s => by rw [piK_apply]; infer_instance⟩

variable {Ω : Type*} {𝓢 mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} {K : Kernel S T} [IsMarkovKernel K]

/-- Conditional independence of the marks, for functions of the points and marks. -/
theorem marked_fin [IsProbabilityMeasure P] (h𝓢 : 𝓢 ≤ mΩ) {E : ι → Set Ω} {x : ι → Ω → S} (hx : ∀ i, Measurable[𝓢] (x i))
    {y : ι → Ω → T} (hy : ∀ i, Measurable (y i))
    (hc : ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) → ∀ G, MeasurableSet[𝓢] G → (∀ i ∈ F, G ⊆ E i) →
      P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K (x i ω) (A i) ∂P)
    (F : Finset ι) {G : Set Ω} (hG : MeasurableSet[𝓢] G) (hGE : ∀ i ∈ F, G ⊆ E i) {u : S × T → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ ω in G, ∏ i ∈ F, u (x i ω, y i ω) ∂P = ∫⁻ ω in G, ∏ i ∈ F, ∫⁻ z, u (x i ω, z) ∂K (x i ω) ∂P := by
  classical
  let X : Ω → F → S := fun ω i => x i ω
  let Y : Ω → F → T := fun ω i => y i ω
  have hX𝓢 : Measurable[𝓢] X := (@measurable_pi_iff _ _ _ 𝓢 _ _).2 fun i => hx i
  have hX : Measurable X := hX𝓢.mono h𝓢 le_rfl
  have hY : Measurable Y := measurable_pi_iff.2 fun i => hy i
  -- sets of marks
  have hA : ∀ G' : Set Ω, MeasurableSet[𝓢] G' → G' ⊆ G → ∀ D : Set (F → T), MeasurableSet D →
      P (G' ∩ Y ⁻¹' D) = ∫⁻ ω in G', piK K (X ω) D ∂P := by
    intro G' hG' hG'G D hD
    have hkm : Measurable fun ω => piK K (X ω) := (piK K).measurable.comp hX
    have e1 : ∀ D, MeasurableSet D → ((P.restrict G').map Y) D = P (G' ∩ Y ⁻¹' D) := fun D hD => by
      rw [Measure.map_apply hY hD, Measure.restrict_apply (hY hD), inter_comm]
    have e2 : ∀ D, MeasurableSet D → ((P.restrict G').bind fun ω => piK K (X ω)) D = ∫⁻ ω in G', piK K (X ω) D ∂P := fun D hD =>
      Measure.bind_apply hD hkm.aemeasurable
    rw [← e1 D hD, ← e2 D hD]
    congr 1
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨A, hA, rfl⟩
      have hA' : ∀ i, MeasurableSet (A i) := fun i => hA i (mem_univ i)
      rw [e1 _ (MeasurableSet.univ_pi hA'), e2 _ (MeasurableSet.univ_pi hA')]
      let A₀ : ι → Set T := fun i => if hi : i ∈ F then A ⟨i, hi⟩ else univ
      have hA₀ : ∀ i, MeasurableSet (A₀ i) := fun i => by
        simp only [A₀]
        split_ifs with hi
        · exact hA' _
        · exact MeasurableSet.univ
      have hA₀F : ∀ i : F, A₀ i = A i := fun i => by simp [A₀]
      have h1 := hc F A₀ hA₀ G' hG' fun i hi => hG'G.trans (hGE i hi)
      have h2 : Y ⁻¹' univ.pi A = {ω | ∀ i ∈ F, y i ω ∈ A₀ i} := by
        ext ω
        simp only [mem_preimage, mem_univ_pi, mem_ofPred_eq]
        exact ⟨fun h i hi => (hA₀F ⟨i, hi⟩) ▸ h ⟨i, hi⟩, fun h i => (hA₀F i) ▸ h i i.2⟩
      rw [h2, h1]
      refine lintegral_congr fun ω => ?_
      rw [piK_apply, Measure.pi_pi, ← Finset.prod_coe_sort F]
      exact Finset.prod_congr rfl fun i _ => by rw [hA₀F i]
    · rw [e1 _ MeasurableSet.univ, e2 _ MeasurableSet.univ]
      simp
  -- points and marks together
  have hjoint : (P.restrict G).map (fun ω => (X ω, Y ω)) = ((P.restrict G).map X) ⊗ₘ piK K := by
    refine Measure.ext_prod fun {C D} hC hD => ?_
    rw [Measure.map_apply (hX.prodMk hY) (hC.prod hD), Measure.compProd_apply_prod hC hD,
      setLIntegral_map hC (Kernel.measurable_coe _ hD) hX, Measure.restrict_restrict (hX hC),
      ← hA _ ((hX𝓢 hC).inter hG) inter_subset_right D hD, Measure.restrict_apply ((hX.prodMk hY) (hC.prod hD))]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  have hΦ : Measurable fun p : (F → S) × (F → T) => ∏ i, u (p.1 i, p.2 i) :=
    Finset.measurable_fun_prod _ fun i _ => hu.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have h1 := congrArg (fun ρ => ∫⁻ p, (∏ i, u (p.1 i, p.2 i)) ∂ρ) hjoint
  have h2 : ∀ s : F → S, ∫⁻ z, ∏ i, u (s i, z i) ∂piK K s = ∏ i, ∫⁻ z, u (s i, z) ∂K (s i) := fun s => by
    rw [piK_apply]
    exact lintegral_pi_prod _ (f := fun i z => u (s i, z)) fun i => hu.comp measurable_prodMk_left
  have hm : Measurable fun s : F → S => ∏ i, ∫⁻ z, u (s i, z) ∂K (s i) :=
    Finset.measurable_fun_prod _ fun i _ => (Measurable.lintegral_kernel_prod_right' hu).comp (measurable_pi_apply i)
  rw [lintegral_map hΦ (hX.prodMk hY), Measure.lintegral_compProd hΦ] at h1
  simp only [h2] at h1
  rw [lintegral_map hm hX] at h1
  simp only [X, Y] at h1
  simp only [← Finset.prod_coe_sort F]
  exact h1

/-- **From the points to the marked points.** -/
theorem marked_aux [Countable ι] {M : Measure S} [SigmaFinite M] (h𝓢 : 𝓢 ≤ mΩ) {E : ι → Set Ω} (hE : ∀ i, MeasurableSet[𝓢] (E i))
    {x : ι → Ω → S} (hx : ∀ i, Measurable[𝓢] (x i)) {y : ι → Ω → T} (hy : ∀ i, Measurable (y i))
    (h : IsPoisson (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω)) ω) M P)
    (hc : ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) → ∀ G, MeasurableSet[𝓢] G → (∀ i ∈ F, G ⊆ E i) →
      P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K (x i ω) (A i) ∂P) :
    IsPoisson (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω, y i ω)) ω) (M ⊗ₘ K) P := by
  classical
  have := prob h
  have hE' : ∀ i, MeasurableSet (E i) := fun i => h𝓢 _ (hE i)
  have hx' : ∀ i, Measurable (x i) := fun i => (hx i).mono h𝓢 le_rfl
  have hint : ∀ {f : S × T → ℝ≥0∞}, Measurable f → ∀ ω, ∫⁻ z, f z ∂(Measure.sum fun i =>
      (E i).indicator (fun ω => Measure.dirac (x i ω, y i ω)) ω) = ∑' i, (E i).indicator (fun ω => f (x i ω, y i ω)) ω := by
    intro f hf ω
    rw [lintegral_sum_measure]
    refine tsum_congr fun i => ?_
    by_cases hω : ω ∈ E i
    · simp only [indicator_of_mem hω, lintegral_dirac' _ hf]
    · simp only [indicator_of_notMem hω, lintegral_zero_measure]
  have hint' : ∀ {g : S → ℝ≥0∞}, Measurable g → ∀ ω, ∫⁻ z, g z ∂(Measure.sum fun i =>
      (E i).indicator (fun ω => Measure.dirac (x i ω)) ω) = ∑' i, (E i).indicator (fun ω => g (x i ω)) ω := by
    intro g hg ω
    rw [lintegral_sum_measure]
    refine tsum_congr fun i => ?_
    by_cases hω : ω ∈ E i
    · simp only [indicator_of_mem hω, lintegral_dirac' _ hg]
    · simp only [indicator_of_notMem hω, lintegral_zero_measure]
  have hmf : ∀ {f : S × T → ℝ≥0∞}, Measurable f → ∀ i, Measurable ((E i).indicator fun ω => f (x i ω, y i ω)) := fun hf i =>
    (hf.comp ((hx' i).prodMk (hy i))).indicator (hE' i)
  have hmg : ∀ {g : S → ℝ≥0∞}, Measurable g → ∀ i, Measurable ((E i).indicator fun ω => g (x i ω)) := fun hg i =>
    (hg.comp (hx' i)).indicator (hE' i)
  refine of_lap (fun A hA _ => ?_) fun f hf => ?_
  · have h1 := hint (measurable_one.indicator hA)
    simp only [lintegral_indicator_one hA] at h1
    simp_rw [h1]
    exact (Measurable.tsum fun i => hmf (measurable_one.indicator hA) i).aemeasurable
  · have hg := measurable_gK (K := K) hf
    have hfin : ∀ F : Finset ι, ∫⁻ ω, nexp (∑ i ∈ F, (E i).indicator (fun ω => f (x i ω, y i ω)) ω) ∂P =
        ∫⁻ ω, nexp (∑ i ∈ F, (E i).indicator (fun ω => gK K f (x i ω)) ω) ∂P := by
      intro F
      have hsplit : ∀ (a : ι → Ω → ℝ≥0∞) (ω : Ω), nexp (∑ i ∈ F, (E i).indicator (a i) ω) =
          ∑ t ∈ F.powerset, ((⋂ i ∈ t, E i) ∩ ⋂ i ∈ F \ t, (E i)ᶜ).indicator (fun ω => ∏ i ∈ t, nexp (a i ω)) ω := by
        intro a ω
        have h1 : ∀ i, nexp ((E i).indicator (a i) ω) = (E i).indicator (fun ω => nexp (a i ω)) ω + (E i)ᶜ.indicator 1 ω := by
          intro i
          by_cases hω : ω ∈ E i <;> simp [hω]
        rw [nexp_sum]
        simp_rw [h1]
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hω : ω ∈ (⋂ i ∈ t, E i) ∩ ⋂ i ∈ F \ t, (E i)ᶜ
        · rw [indicator_of_mem hω]
          have h2 := mem_iInter₂.1 hω.1
          have h3 := mem_iInter₂.1 hω.2
          rw [Finset.prod_eq_one (s := F \ t) fun i hi => by rw [indicator_of_mem (h3 i hi)]; rfl, mul_one]
          exact Finset.prod_congr rfl fun i hi => indicator_of_mem (h2 i hi) _
        · rw [indicator_of_notMem hω]
          by_cases h2 : ω ∈ ⋂ i ∈ t, E i
          · have h3 : ω ∉ ⋂ i ∈ F \ t, (E i)ᶜ := fun h3 => hω ⟨h2, h3⟩
            simp only [mem_iInter, not_forall] at h3
            obtain ⟨i, hi, h4⟩ := h3
            rw [Finset.prod_eq_zero (s := F \ t) hi (indicator_of_notMem h4 _), mul_zero]
          · simp only [mem_iInter, not_forall] at h2
            obtain ⟨i, hi, h4⟩ := h2
            rw [Finset.prod_eq_zero (s := t) hi (indicator_of_notMem h4 _), zero_mul]
      have hGt : ∀ t : Finset ι, MeasurableSet[𝓢] ((⋂ i ∈ t, E i) ∩ ⋂ i ∈ F \ t, (E i)ᶜ) := fun t =>
        @MeasurableSet.inter _ 𝓢 _ _ (@Finset.measurableSet_biInter _ _ 𝓢 _ t fun i _ => hE i)
          (@Finset.measurableSet_biInter _ _ 𝓢 _ (F \ t) fun i _ => @MeasurableSet.compl _ _ 𝓢 (hE i))
      simp_rw [hsplit]
      have hf' : Measurable fun z => nexp (f z) := measurable_nexp.comp hf
      have hg' : Measurable fun z => nexp (gK K f z) := measurable_nexp.comp hg
      have m1 : ∀ i, Measurable fun ω => nexp (f (x i ω, y i ω)) := fun i => hf'.comp ((hx' i).prodMk (hy i))
      have m2 : ∀ i, Measurable fun ω => nexp (gK K f (x i ω)) := fun i => hg'.comp (hx' i)
      rw [lintegral_finsetSum _ fun t _ => (Finset.measurable_fun_prod t fun i _ => m1 i).indicator (h𝓢 _ (hGt t)),
        lintegral_finsetSum _ fun t _ => (Finset.measurable_fun_prod t fun i _ => m2 i).indicator (h𝓢 _ (hGt t))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [lintegral_indicator (h𝓢 _ (hGt t)), lintegral_indicator (h𝓢 _ (hGt t)),
        marked_fin h𝓢 hx hy hc t (hGt t) (fun i hi => inter_subset_left.trans (biInter_subset_of_mem hi)) hf']
      simp_rw [nexp_gK]
    obtain ⟨F, hF⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
    have t1 := tendsto_lintegral_nexp (P := P) (Y := fun ω => ∑' i, (E i).indicator (fun ω => f (x i ω, y i ω)) ω)
      (fun n => (Finset.measurable_fun_sum (F n) fun i _ => hmf hf i).aemeasurable) (.of_forall fun ω => ENNReal.summable.hasSum.comp hF)
    have t2 := tendsto_lintegral_nexp (P := P) (Y := fun ω => ∑' i, (E i).indicator (fun ω => gK K f (x i ω)) ω)
      (fun n => (Finset.measurable_fun_sum (F n) fun i _ => hmg hg i).aemeasurable) (.of_forall fun ω => ENNReal.summable.hasSum.comp hF)
    have h1 := tendsto_nhds_unique t1 (t2.congr fun n => (hfin (F n)).symm)
    simp_rw [hint hf]
    rw [h1]
    simp_rw [← hint' hg]
    rw [lap h hg, Measure.lintegral_compProd (f := fun z => 1 - nexp (f z)) (measurable_const.sub (measurable_nexp.comp hf))]
    congr 1
    refine lintegral_congr fun s => ?_
    have hm : Measurable fun z => nexp (f (s, z)) := measurable_nexp.comp (hf.comp measurable_prodMk_left)
    rw [lintegral_sub hm (by rw [← nexp_gK]; exact nexp_ne_top _) (.of_forall fun z => nexp_le_one _), nexp_gK]
    simp

end Marked

end MoT.POIA
