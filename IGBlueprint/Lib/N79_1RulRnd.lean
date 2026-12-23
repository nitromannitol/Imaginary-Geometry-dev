import IGBlueprint.Lib.AeFactor

/-!
# Node 79.1, step 1b: independent variables from one variable without atoms

`exists_uniforms`: a law without atoms gives, by a measurable map, countably many independent uniform variables.
`indep_pairs`: an independent family and an independent family which is independent of the first one give independent pairs.
`exists_partners`: if the variables `X i` are independent and `T` has no atoms and is independent of them, then there are partners
`g i (X i) T` such that the pairs have given laws and are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N79_1Rul

section

/-- The distribution function of a law without atoms has a uniform value. -/
theorem cdf_le (F : Measure ℝ) [IsProbabilityMeasure F] (h : ∀ x, F {x} = 0) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    F {x | cdf F x ≤ s} = ENNReal.ofReal s := by
  have hc : Continuous (cdf F) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : (cdf F).measure {x} = 0 := by rw [measure_cdf]; exact h x
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
    have h2 : Function.leftLim (cdf F) x = cdf F x := le_antisymm ((cdf F).mono.leftLim_le le_rfl) h1
    exact ((cdf F).mono.continuousAt_iff_leftLim_eq_rightLim).2 (h2.trans ((cdf F).rightLim_eq x).symm)
  have hex : ∀ u ∈ Ioo (0:ℝ) 1, ∃ x, cdf F x = u := fun u hu => by
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot F).eventually (gt_mem_nhds hu.1)).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop F).eventually (lt_mem_nhds hu.2)).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have hI : ∀ x, F (Iic x) = ENNReal.ofReal (cdf F x) := fun x => by rw [ofReal_cdf]
  refine le_antisymm (le_of_forall_gt fun c hc' => ?_) ?_
  · obtain ⟨u, hu1, hu2⟩ : ∃ u ∈ Ioo s 1, ENNReal.ofReal u < c := by
      have h1 : Tendsto ENNReal.ofReal (𝓝[>] s) (𝓝 (ENNReal.ofReal s)) :=
        (ENNReal.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds
      exact (show ∀ᶠ u in 𝓝[>] s, u ∈ Ioo s 1 from Ioo_mem_nhdsGT hs.2).and (h1.eventually (gt_mem_nhds hc')) |>.exists
    obtain ⟨x, hx⟩ := hex u ⟨hs.1.trans hu1.1, hu1.2⟩
    refine lt_of_le_of_lt (measure_mono (t := Iic x) fun y hy => ?_) (by rw [hI, hx]; exact hu2)
    by_contra hxy
    have := (cdf F).mono (not_le.1 hxy).le
    rw [hx] at this
    exact absurd (hy.trans_lt hu1.1) (not_lt.2 this)
  · obtain ⟨x, hx⟩ := hex s hs
    rw [← hx, ← hI]
    exact measure_mono fun y hy => (cdf F).mono hy

theorem exists_uniform {α : Type} [MeasurableSpace α] [StandardBorelSpace α] (F : Measure α) [IsProbabilityMeasure F]
    (h : ∀ c, F {c} = 0) : ∃ u : α → I, Measurable u ∧ F.map u = volume := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real α
  have hP : IsProbabilityMeasure (F.map e) := (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  have hn : ∀ x, F.map e {x} = 0 := fun x => by
    rw [Measure.map_apply he.measurable (measurableSet_singleton x)]
    by_cases hx : ∃ c, e c = x
    · obtain ⟨c, rfl⟩ := hx
      refine measure_mono_null (fun y hy => ?_) (h c)
      exact he.injective hy
    · rw [show e ⁻¹' {x} = ∅ from eq_empty_of_forall_notMem fun c hc => hx ⟨c, hc⟩, measure_empty]
  have hcm : Measurable (cdf (F.map e)) := (cdf (F.map e)).mono.measurable
  have hm : Measurable fun x => (⟨cdf (F.map e) x, cdf_nonneg _ _, cdf_le_one _ _⟩ : I) := hcm.subtype_mk
  refine ⟨_, hm.comp he.measurable, ?_⟩
  rw [← Measure.map_map hm he.measurable]
  have : IsProbabilityMeasure ((F.map e).map fun x => (⟨cdf (F.map e) x, cdf_nonneg _ _, cdf_le_one _ _⟩ : I)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun s => ?_
  rw [Measure.map_apply hm measurableSet_Iic, unitInterval.volume_Iic]
  show (F.map e) {x | cdf (F.map e) x ≤ s} = _
  rcases eq_or_lt_of_le s.2.2 with h1 | h1
  · rw [h1, ENNReal.ofReal_one, show {x | cdf (F.map e) x ≤ 1} = univ from eq_univ_of_forall fun x => cdf_le_one _ _]
    exact measure_univ
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · rw [← h0, ENNReal.ofReal_zero, ← nonpos_iff_eq_zero]
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨u, hu1, hu2⟩ : ∃ u ∈ Ioo (0:ℝ) 1, ENNReal.ofReal u < c := by
      have h1 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT one_pos).and (h1.eventually (gt_mem_nhds hc)) |>.exists
    refine lt_of_le_of_lt (measure_mono fun x hx => ?_) ((cdf_le _ hn hu1).trans_lt hu2)
    exact (show cdf (F.map e) x ≤ 0 from hx).trans hu1.1.le
  · exact cdf_le _ hn ⟨h0, h1⟩

/-- Countably many independent uniform variables from one variable without atoms. -/
theorem exists_uniforms {α : Type} [MeasurableSpace α] [StandardBorelSpace α] (F : Measure α) [IsProbabilityMeasure F]
    (h : ∀ c, F {c} = 0) (S : Type) [Countable S] :
    ∃ V : α → S → I, Measurable V ∧ F.map V = Measure.infinitePi fun _ : S => (volume : Measure I) := by
  obtain ⟨u, hu, hu'⟩ := exists_uniform F h
  obtain ⟨f, hf, hf'⟩ := (Measure.infinitePi fun _ : S => (volume : Measure I)).exists_measurable_map_eq
  exact ⟨f ∘ u, hf.comp hu, by rw [← Measure.map_map hf hu, hu', hf']⟩

end

section

variable {Ω S α β : Type} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem indep_pairs {X : S → Ω → α} {V : S → Ω → β} (hX : ∀ i, Measurable (X i)) (hV : ∀ i, Measurable (V i))
    (iX : iIndepFun X ν) (iV : iIndepFun V ν) (i2 : IndepFun (fun ω i => X i ω) (fun ω i => V i ω) ν) :
    iIndepFun (fun i ω => (X i ω, V i ω)) ν := by
  refine iIndepSets.iIndep (fun i => ((hX i).prodMk (hV i)).comap_le)
    (fun i => Set.preimage (fun ω => (X i ω, V i ω)) '' image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}) ?_ ?_ ?_
  · intro i
    exact isPiSystem_prod.comap _
  · intro i
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  · rw [iIndepSets_iff]
    intro s f hf
    choose! g hg hgf using hf
    choose! a ha b hb hab using hg
    have e : ∀ i ∈ s, f i = X i ⁻¹' a i ∩ V i ⁻¹' b i := fun i hi => by
      rw [← hgf i hi, ← hab i hi]; rfl
    have e1 : (⋂ i ∈ s, f i) = (⋂ i ∈ s, X i ⁻¹' a i) ∩ ⋂ i ∈ s, V i ⁻¹' b i := by
      ext ω
      simp only [mem_iInter, mem_inter_iff]
      exact ⟨fun h => ⟨fun i hi => (e i hi ▸ h i hi).1, fun i hi => (e i hi ▸ h i hi).2⟩,
        fun h i hi => (e i hi).symm ▸ ⟨h.1 i hi, h.2 i hi⟩⟩
    have h1 := i2.measure_inter_preimage_eq_mul {x | ∀ i ∈ s, x i ∈ a i} {x | ∀ i ∈ s, x i ∈ b i}
      (by
        rw [show {x : S → α | ∀ i ∈ s, x i ∈ a i} = ⋂ i ∈ s, (fun x => x i) ⁻¹' a i from by ext; simp]
        exact .biInter s.countable_toSet fun i hi => measurable_pi_apply i (ha i hi))
      (by
        rw [show {x : S → β | ∀ i ∈ s, x i ∈ b i} = ⋂ i ∈ s, (fun x => x i) ⁻¹' b i from by ext; simp]
        exact .biInter s.countable_toSet fun i hi => measurable_pi_apply i (hb i hi))
    have h2 := iX.measure_inter_preimage_eq_mul s (sets := a) ha
    have h3 := iV.measure_inter_preimage_eq_mul s (sets := b) hb
    have h4 : ∀ i ∈ s, ν (f i) = ν (X i ⁻¹' a i) * ν (V i ⁻¹' b i) := fun i hi => by
      rw [e i hi]
      have := (i2.comp (measurable_pi_apply i) (measurable_pi_apply i)).measure_inter_preimage_eq_mul (a i) (b i)
        (ha i hi) (hb i hi)
      exact this
    rw [Finset.prod_congr rfl h4, Finset.prod_mul_distrib, ← h2, ← h3, e1, ← (by ext; simp :
      (fun ω i => X i ω) ⁻¹' {x | ∀ i ∈ s, x i ∈ a i} = ⋂ i ∈ s, X i ⁻¹' a i), ← (by ext; simp :
      (fun ω i => V i ω) ⁻¹' {x | ∀ i ∈ s, x i ∈ b i} = ⋂ i ∈ s, V i ⁻¹' b i)]
    exact h1

/-- A law on pairs from its first marginal and a uniform variable. -/
theorem map_partner [StandardBorelSpace β] [Nonempty β] {J : Measure (α × β)} [IsProbabilityMeasure J] {f : α → I → β}
    (hf : Measurable (Function.uncurry f)) (hf' : ∀ a, volume.map (f a) = J.condKernel a) :
    ((J.map Prod.fst).prod (volume : Measure I)).map (fun x => (x.1, f x.1 x.2)) = J := by
  have hm : Measurable fun x : α × I => (x.1, f x.1 x.2) := measurable_fst.prodMk hf
  have hP : IsProbabilityMeasure (J.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  conv_rhs => rw [← J.disintegrate J.condKernel]
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have hfa : Measurable (f a) := hf.comp measurable_prodMk_left
  rw [← hf' a, Measure.map_apply hfa (measurable_prodMk_left hs)]
  rfl

theorem exists_partners_meas {γ : Type} [MeasurableSpace γ] [StandardBorelSpace γ] [Countable S] [StandardBorelSpace β]
    [Nonempty β] {X : S → Ω → α} (hX : ∀ i, Measurable (X i)) {T : Ω → γ} (hT : Measurable T) (iX : iIndepFun X ν)
    (hn : ∀ c, ν.map T {c} = 0) (i2 : IndepFun (fun ω i => X i ω) T ν) (J : S → Measure (α × β))
    [∀ i, IsProbabilityMeasure (J i)] (hJ : ∀ i, (J i).map Prod.fst = ν.map (X i)) :
    ∃ g : S → α → γ → β, (∀ i, Measurable (Function.uncurry (g i))) ∧
      (∀ i, ν.map (fun ω => (X i ω, g i (X i ω) (T ω))) = J i) ∧ iIndepFun (fun i ω => (X i ω, g i (X i ω) (T ω))) ν := by
  have hP : IsProbabilityMeasure (ν.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  obtain ⟨V, hV, hV'⟩ := exists_uniforms (ν.map T) hn S
  choose f hf hf' using fun i => (J i).condKernel.exists_measurable_map_eq_unitInterval
  have hVi : ∀ i, Measurable fun c => V c i := fun i => (measurable_pi_apply i).comp hV
  have hW : ∀ i, Measurable fun ω => V (T ω) i := fun i => (hVi i).comp hT
  have hmap : ν.map (fun ω i => V (T ω) i) = Measure.infinitePi fun _ : S => (volume : Measure I) := by
    rw [← hV', Measure.map_map hV hT]; rfl
  have hone : ∀ i, ν.map (fun ω => V (T ω) i) = volume := fun i => by
    rw [← Measure.infinitePi_map_eval (fun _ : S => (volume : Measure I)) i, ← hmap,
      Measure.map_map (measurable_pi_apply i) (show Measurable fun ω i => V (T ω) i from hV.comp hT)]; rfl
  have iV : iIndepFun (fun i ω => V (T ω) i) ν := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hW, hmap]
    congr 1; funext i; exact (hone i).symm
  have i3 : IndepFun (fun ω i => X i ω) (fun ω i => V (T ω) i) ν := i2.comp measurable_id hV
  have h1 := indep_pairs hX hW iX iV i3
  have hm : ∀ i, Measurable fun x : α × I => (x.1, f i x.1 x.2) := fun i => measurable_fst.prodMk (hf i)
  refine ⟨fun i a c => f i a (V c i), fun i => ?_, fun i => ?_, h1.comp _ hm⟩
  · exact (hf i).comp (measurable_fst.prodMk ((hVi i).comp measurable_snd))
  · have h2 : IndepFun (X i) (fun ω => V (T ω) i) ν := i3.comp (measurable_pi_apply i) (measurable_pi_apply i)
    have h3 := (indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable (hW i).aemeasurable).1 h2
    rw [hone i, ← hJ i] at h3
    rw [← map_partner (hf i) (hf' i), ← h3, Measure.map_map (hm i) ((hX i).prodMk (hW i))]
    rfl

/-- Partners for independent variables, from one more variable without atoms. -/
theorem exists_partners {γ : Type} [MeasurableSpace γ] [StandardBorelSpace γ] [Countable S] [StandardBorelSpace β]
    [Nonempty β] {X : S → Ω → α} (hX : ∀ i, AEMeasurable (X i) ν) {T : Ω → γ} (hT : AEMeasurable T ν) (iX : iIndepFun X ν)
    (hn : ∀ c, ν.map T {c} = 0) (i2 : IndepFun (fun ω i => X i ω) T ν) (J : S → Measure (α × β))
    [∀ i, IsProbabilityMeasure (J i)] (hJ : ∀ i, (J i).map Prod.fst = ν.map (X i)) :
    ∃ G : S → Ω → β, (∀ i, AEMeasurable (fun ω => (X i ω, G i ω)) ν ∧ ν.map (fun ω => (X i ω, G i ω)) = J i) ∧
      iIndepFun (fun i ω => (X i ω, G i ω)) ν := by
  have eX := fun i => (hX i).ae_eq_mk
  have eT := hT.ae_eq_mk
  have hXm : ∀ i, Measurable ((hX i).mk (X i)) := fun i => (hX i).measurable_mk
  obtain ⟨g, hg, h1, h2⟩ := exists_partners_meas hXm hT.measurable_mk (iX.congr eX)
    (fun c => by rw [← Measure.map_congr eT]; exact hn c)
    (i2.congr (by filter_upwards [ae_all_iff.2 eX] with ω h; funext i; exact h i) eT) J
    (fun i => by rw [← Measure.map_congr (eX i)]; exact hJ i)
  have e : ∀ i, (fun ω => (X i ω, g i ((hX i).mk (X i) ω) (hT.mk T ω))) =ᵐ[ν]
      fun ω => ((hX i).mk (X i) ω, g i ((hX i).mk (X i) ω) (hT.mk T ω)) := fun i => by
    filter_upwards [eX i] with ω h; rw [← h]
  have hm : ∀ i, Measurable fun ω => ((hX i).mk (X i) ω, g i ((hX i).mk (X i) ω) (hT.mk T ω)) := fun i =>
    (hXm i).prodMk ((hg i).comp ((hXm i).prodMk hT.measurable_mk))
  exact ⟨fun i ω => g i ((hX i).mk (X i) ω) (hT.mk T ω), fun i => ⟨(hm i).aemeasurable.congr (e i).symm,
    (Measure.map_congr (e i)).trans (h1 i)⟩, h2.congr fun i => (e i).symm⟩

end

end IGBlueprint.Lib.N79_1Rul
