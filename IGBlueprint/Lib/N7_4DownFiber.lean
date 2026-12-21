import IGBlueprint.Lib.N7_4SideKernel

/-!
# Node 7.4, Module 27 (board draft): `given_compProd_swap`, Conformal Pullback of `upWalk`,
# and Complete Discharge of `UpPassExchange.down_fiber_oneWall`

Proves strictly from exact `N7_2At k` and `N7_3At k` ALONE (standard axioms only, zero `sorry`):
1. **`given_compProd_swap`**: explicit `compProd` fiber construction for three-variable systems
   `(M, (U, V))` where `(U, V) | M = K₁(M) ⊗ₘ K₂(M, ·)` and `M | U = K_M(U)`, avoiding `condDistrib`.
2. **`isBetween_push_stripChart`** & **`stripChart_incident_push_dil`**: for any conformal
   `StripChart f D (pt 0) pole` with `D ⊆ half` and `bank f s = s.physicalRay`, and any `M₁`
   (`Simple`, `halfChord`, avoids `s.ray`), setting `M := M₁.map f`, we have
   `∃ a > 0, EqOn (f ∘ (incident M₁ s.sign).chart) ((incident M s.sign).chart ∘ dilation a) (closure half)`.
3. **`upWalk_push_stripChart_eq`**: under the same `f`, `M = M₁.map f`, and
   `u₁.inSide (incident M₁ s.sign) = (u.inSide (incident M s.sign)).dil a`,
   `inChart f ((bufferedWalks k s u₁ M₁).map Prod.fst) = (bufferedWalks k s u M).map Prod.fst`
   (directly via `N7_4PassDilLaw.upPass_arc_dil_law`).
4. **`down_fiber_oneWall_of_n7_2_n7_3`**: completely discharges `UpPassExchange.down_fiber_oneWall`
   for `remWall := physRemaining` from exact `N7_2At k` and `N7_3At k`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 1. General `compProd` three-variable fiber swap -/

/-- If `(M, (U, V)) ~ J` satisfies `Given J M (U, V) (K₁ M ⊗ₘ K₂(M, ·))` with `K₁, K₂` Markov
kernels and `Given J U M K_M`, then conditioning on `U` gives the explicit `compProd` fiber
`K_U U = (κ_M U) ⊗ₘ (M ↦ K₂ (M, U))` where `κ_M` is a Markov version of `K_M`. -/
theorem given_compProd_swap {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {J : Measure (α × (β × γ))} [IsProbabilityMeasure J]
    {K₁ : Kernel α β} [IsMarkovKernel K₁]
    {K₂ : Kernel (α × β) γ} [IsMarkovKernel K₂]
    {K_M : β → Measure α}
    (hG_fwd : Given J Prod.fst Prod.snd
      (fun x => (K₁ x) ⊗ₘ ⟨fun y => K₂ (x, y), K₂.measurable.comp (measurable_const.prodMk measurable_id)⟩))
    (hG_rev : Given J (Prod.fst ∘ Prod.snd) Prod.fst K_M) :
    ∃ κ_M : Kernel β α, IsMarkovKernel κ_M ∧ (∀ᵐ y ∂J.map (Prod.fst ∘ Prod.snd), κ_M y = K_M y) ∧
      Given J (Prod.fst ∘ Prod.snd) (fun z => (z.1, z.2.2))
        (fun y => (κ_M y) ⊗ₘ ⟨fun x => K₂ (x, y), K₂.measurable.comp (measurable_id.prodMk measurable_const)⟩) := by
  obtain ⟨κ_M, hκM, hκae, hpair_M⟩ := N1_1.map_pair_eq_compProd hG_rev
  haveI : IsMarkovKernel κ_M := hκM
  -- Define the explicit `compProd` kernel `K_U y := (κ_M y) ⊗ₘ (x ↦ K₂ (x, y))`
  let K_U : β → Measure (α × γ) := fun y =>
    (κ_M y) ⊗ₘ ⟨fun x => K₂ (x, y), K₂.measurable.comp (measurable_id.prodMk measurable_const)⟩
  have hKU_m : Measurable K_U := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have heq : (fun y : β => K_U y B) =
        fun y => ∫⁻ x, K₂ (x, y) (Prod.mk x ⁻¹' B) ∂κ_M y := funext fun y => Measure.compProd_apply hB
    rw [heq]
    have hinner : Measurable (fun yx : β × α => K₂ (yx.2, yx.1) (Prod.mk yx.2 ⁻¹' B)) := by
      let K₂' : Kernel (β × α) γ := K₂.comap Prod.swap measurable_swap
      have hB' : MeasurableSet {q : (β × α) × γ | (q.1.2, q.2) ∈ B} :=
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hB
      have heq' : (fun yx : β × α => K₂ (yx.2, yx.1) (Prod.mk yx.2 ⁻¹' B)) =
          fun yx => ∫⁻ z, ({q : (β × α) × γ | (q.1.2, q.2) ∈ B}).indicator 1 (yx, z) ∂K₂' yx := funext fun yx => by
        have h1 : (fun z => ({q : (β × α) × γ | (q.1.2, q.2) ∈ B}).indicator (1 : (β × α) × γ → ℝ≥0∞) (yx, z)) =
            (Prod.mk yx.2 ⁻¹' B).indicator 1 := by
          funext z; by_cases hm : (yx.2, z) ∈ B <;> simp [hm]
        rw [h1, lintegral_indicator_one (measurable_prodMk_left hB)]
        rfl
      rw [heq']
      exact (measurable_const.indicator hB').lintegral_kernel_prod_right
    exact hinner.lintegral_kernel_prod_right
  have hKU_prob : ∀ y : β, IsProbabilityMeasure (K_U y) := fun y => inferInstance
  -- Also identify `J.map (fun z => (z.1, z.2.1))` from BOTH `hG_fwd` and `hpair_M`!
  have hJ_MU_eq : ((J.map Prod.fst) ⊗ₘ K₁) = ((J.map (Prod.fst ∘ Prod.snd)) ⊗ₘ κ_M).map Prod.swap := by
    have h1 : J.map (fun z : α × (β × γ) => (z.1, z.2.1)) = (J.map Prod.fst) ⊗ₘ K₁ := by
      refine Measure.ext_prod fun {S T} hS hT => ?_
      rw [Measure.map_apply (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (hS.prod hT),
        Measure.compProd_apply_prod hS hT]
      have hG := hG_fwd.2.2.2.2 S (T ×ˢ univ) hS (hT.prod MeasurableSet.univ)
      have hset : (fun z : α × (β × γ) => (z.1, z.2.1)) ⁻¹' (S ×ˢ T) =
          {z : α × (β × γ) | z.1 ∈ S ∧ z.2 ∈ T ×ˢ univ} := by ext z; simp
      rw [hset, hG]
      have hK_eq : ∀ x : α,
          ((K₁ x) ⊗ₘ ⟨fun y => K₂ (x, y), K₂.measurable.comp (measurable_const.prodMk measurable_id)⟩) (T ×ˢ univ) =
            K₁ x T := fun x => by
        rw [Measure.compProd_apply_prod hT MeasurableSet.univ]
        simp [measure_univ]
      simp_rw [hK_eq]
      rw [setLIntegral_map_aem hS ((Measure.measurable_coe hT).comp K₁.measurable).aemeasurable measurable_fst.aemeasurable]
      rfl
    have h2 : J.map (fun z : α × (β × γ) => (z.1, z.2.1)) = ((J.map (Prod.fst ∘ Prod.snd)) ⊗ₘ κ_M).map Prod.swap := by
      rw [← hpair_M, Measure.map_map measurable_swap ((measurable_fst.comp measurable_snd).prodMk measurable_fst)]
      rfl
    exact h1.symm.trans h2
  -- Now prove `Given J (Prod.fst ∘ Prod.snd) (fun z => (z.1, z.2.2)) K_U`!
  refine ⟨κ_M, hκM, hκae, (measurable_fst.comp measurable_snd).aemeasurable,
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable,
    hKU_m.aemeasurable, Filter.Eventually.of_forall hKU_prob, fun A B hA hB => ?_⟩
  -- Compute `J {z | z.2.1 ∈ A ∧ (z.1, z.2.2) ∈ B}` using `N1_1.map_pair_eq_compProd hG_fwd`!
  obtain ⟨κ_fwd, hκfM, hκfae, hpair_fwd⟩ := N1_1.map_pair_eq_compProd hG_fwd
  haveI : IsMarkovKernel κ_fwd := hκfM
  have hE_m : MeasurableSet {q : α × (β × γ) | q.2.1 ∈ A ∧ (q.1, q.2.2) ∈ B} :=
    ((measurable_fst.comp measurable_snd) hA).inter
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hB)
  have hLHS : J {z : α × (β × γ) | z.2.1 ∈ A ∧ (z.1, z.2.2) ∈ B} =
      ((J.map Prod.fst) ⊗ₘ κ_fwd) {q : α × (β × γ) | q.2.1 ∈ A ∧ (q.1, q.2.2) ∈ B} := by
    have hpid : (fun z : α × (β × γ) => (z.1, z.2)) = id := rfl
    rw [← hpair_fwd, hpid, Measure.map_id]
  rw [hLHS, Measure.compProd_apply hE_m]
  have hstep1 : ∫⁻ x, κ_fwd x (Prod.mk x ⁻¹' {q : α × (β × γ) | q.2.1 ∈ A ∧ (q.1, q.2.2) ∈ B}) ∂J.map Prod.fst =
      ∫⁻ x, ∫⁻ y, (if y ∈ A then K₂ (x, y) (Prod.mk x ⁻¹' B) else 0) ∂K₁ x ∂J.map Prod.fst := by
    refine lintegral_congr_ae ?_
    filter_upwards [hκfae] with x hx
    rw [hx]
    have hsec : MeasurableSet (Prod.mk x ⁻¹' {q : α × (β × γ) | q.2.1 ∈ A ∧ (q.1, q.2.2) ∈ B}) :=
      measurable_prodMk_left hE_m
    rw [Measure.compProd_apply hsec]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ A
    · simp only [hy, ↓reduceIte]
      congr 1; ext z; simp [hy]
    · simp only [hy, ↓reduceIte]
      have hemp : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' {q : α × (β × γ) | q.2.1 ∈ A ∧ (q.1, q.2.2) ∈ B}) = ∅ := by
        ext z; simp [hy]
      rw [hemp, measure_empty]
  rw [hstep1]
  -- Rewrite the iterated integral over `((J.map Prod.fst) ⊗ₘ K₁)` as a single integral of `f(x, y)`!
  let f : α × β → ℝ≥0∞ := fun xy => if xy.2 ∈ A then K₂ xy (Prod.mk xy.1 ⁻¹' B) else 0
  have hf_m : Measurable f := by
    have hm_k : Measurable (fun xy : α × β => K₂ xy (Prod.mk xy.1 ⁻¹' B)) := by
      have hB' : MeasurableSet {q : (α × β) × γ | (q.1.1, q.2) ∈ B} :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hB
      have heq' : (fun xy : α × β => K₂ xy (Prod.mk xy.1 ⁻¹' B)) =
          fun xy => ∫⁻ z, ({q : (α × β) × γ | (q.1.1, q.2) ∈ B}).indicator 1 (xy, z) ∂K₂ xy := funext fun xy => by
        have h1 : (fun z => ({q : (α × β) × γ | (q.1.1, q.2) ∈ B}).indicator (1 : (α × β) × γ → ℝ≥0∞) (xy, z)) =
            (Prod.mk xy.1 ⁻¹' B).indicator 1 := by
          funext z; by_cases hm : (xy.1, z) ∈ B <;> simp [hm]
        rw [h1, lintegral_indicator_one (measurable_prodMk_left hB)]
      rw [heq']
      exact (measurable_const.indicator hB').lintegral_kernel_prod_right
    exact Measurable.ite (measurable_snd hA) hm_k measurable_const
  rw [← Measure.lintegral_compProd hf_m, hJ_MU_eq,
    lintegral_map hf_m measurable_swap, Measure.lintegral_compProd (hf_m.comp measurable_swap)]
  -- Match with `∫⁻ z in (Prod.fst ∘ Prod.snd) ⁻¹' A, K_U z.2.1 B ∂J`!
  rw [← setLIntegral_map_aem hA ((Measure.measurable_coe hB).comp hKU_m).aemeasurable
      (measurable_fst.comp measurable_snd).aemeasurable,
    ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
    change (∫⁻ x, (if y ∈ A then K₂ (x, y) (Prod.mk x ⁻¹' B) else 0) ∂κ_M y) = K_U y B
    simp only [hy, ↓reduceIte]
    exact (Measure.compProd_apply hB).symm
  · rw [indicator_of_notMem hy]
    simp [f, hy]

/-! ### 2. General `StripChart` pushforward of `IsBetween` and conformal pullback of `upWalk` -/

/-- General version of `isBetween_push_pocket` for ANY `StripChart f D (pt 0) pole`. -/
theorem isBetween_push_stripChart {L' R' : Curve} {U' D : Region} {g f : SphereMap}
    (hL's : L'.Simple) (hL'h : halfChord L') (hR's : R'.Simple) (hR'h : halfChord R')
    (hU'_sub : U' ⊆ half) (hg : IsBetween L' R' U' g)
    (hf_sc : StripChart f D (pt 0) pole) :
    IsBetween (L'.map f) (R'.map f) (f '' U') (f ∘ g) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfc := hf_sc.1.1.2
  have hfi := hf_sc.2
  obtain ⟨-, hL_st, hL_fn, hL_op⟩ := map_ends_and_openTrace hK hL'h.2.2 hfc hfi hL's
  obtain ⟨-, hR_st, hR_fn, hR_op⟩ := map_ends_and_openTrace hK hR'h.2.2 hfc hfi hR's
  have hL_st' : (L'.map f).start = pt 0 := by rw [hL_st, hL'h.1, hf_sc.1.2.1]
  have hL_fn' : (L'.map f).finish = pole := by rw [hL_fn, hL'h.2.1, hf_sc.1.2.2]
  have hR_st' : (R'.map f).start = pt 0 := by rw [hR_st, hR'h.1, hf_sc.1.2.1]
  have hR_fn' : (R'.map f).finish = pole := by rw [hR_fn, hR'h.2.1, hf_sc.1.2.2]
  have hpole_D : pole ∉ D := ChartChoice.pole_not_mem hf_sc
  have hg_sc : StripChart g U' (pt 0) pole := by
    have := hg.1; rwa [hL'h.1, hL'h.2.1] at this
  have hcomp : StripChart (f ∘ g) (f '' U') (pt 0) pole := by
    have h := N17_2Comp.stripChart_comp hpole_D hf_sc hg_sc hU'_sub
    simpa [hf_sc.1.2.1, hf_sc.1.2.2] using h
  refine ⟨by rw [hL_st', hL_fn']; exact hcomp, hR_st'.trans hL_st'.symm, hR_fn'.trans hL_fn'.symm, ?_, ?_⟩
  · unfold bank; rw [Set.image_comp]
    change f '' bank g .left = (L'.map f).openTrace
    rw [hg.2.2.2.1, hL_op]
  · unfold bank; rw [Set.image_comp]
    change f '' bank g .right = (R'.map f).openTrace
    rw [hg.2.2.2.2, hR_op]

/-- Any `StripChart f D (pt 0) pole` with `D ⊆ half` and `bank f s = s.physicalRay` pushes
the `s`-incident pocket of `M₁` onto the `s`-incident pocket of `M := M₁.map f` up to a positive
dilation `a > 0`. -/
theorem stripChart_incident_push_dil {s : Side} {D : Region} {f : SphereMap} {M₁ : Curve}
    (hf_sc : StripChart f D (pt 0) pole) (hD_sub : D ⊆ half)
    (hbank_s : bank f s = s.physicalRay)
    (hM₁s : M₁.Simple) (hM₁h : halfChord M₁) (hM₁free : Disjoint M₁.realTrace s.ray) :
    let M := M₁.map f
    M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray ∧
    ∃ a : ℝ, 0 < a ∧
      EqOn (f ∘ (incident M₁ s.sign).chart) ((incident M s.sign).chart ∘ dilation a) (closure half) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfc := hf_sc.1.1.2
  have hfi := hf_sc.2
  have hf_maps : MapsTo f (closure half) (closure half) := fun z hz =>
    (closure_mono hD_sub) (ChartChoice.chart_mem_closure hf_sc hz)
  set M := M₁.map f
  obtain ⟨hMs, hMst, hMfn, hMop⟩ := map_ends_and_openTrace hK hM₁h.2.2 hfc hfi hM₁s
  have hMh : halfChord M :=
    ⟨by rw [hMst, hM₁h.1, hf_sc.1.2.1], by rw [hMfn, hM₁h.2.1, hf_sc.1.2.2], by
      rw [N17_2Chart.map_eq hK hM₁h.2.2 hfc, N4_1.trace_ofRaw]
      rintro _ ⟨t, rfl⟩; exact hf_maps (hM₁h.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
  have hMfree : Disjoint M.realTrace s.ray := by
    refine disjoint_left.2 fun x hx hxr => ?_
    change realPt x ∈ M.trace at hx
    have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
      have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0)
      rw [this] at hxr; simp [Side.ray] at hxr
    have hx_op : realPt x ∈ M.openTrace := by
      rw [trace_eq_ends_union_openTrace, hMh.1, hMh.2.1] at hx
      rcases hx with (h0 | h1) | ho
      · exact absurd h0 hx_ne0
      · exact absurd h1 (OnePoint.coe_ne_infty _)
      · exact ho
    rw [hMop] at hx_op
    obtain ⟨w, hwop, hwf⟩ := hx_op
    have hw_cl : w ∈ closure half := hM₁h.2.2 (openTrace_subset_trace M₁ hwop)
    obtain ⟨y, hy_ray, hyf⟩ : realPt x ∈ f '' s.physicalRay := hbank_s.symm ▸ ⟨x, hxr, rfl⟩
    have hy_cl : y ∈ closure half := by
      obtain ⟨r, -, rfl⟩ := hy_ray; exact N9_8.realPt_mem_closure_half r
    have hwy : w = y := hfi hw_cl hy_cl (hwf.trans hyf.symm)
    obtain ⟨r, hr_ray, rfl⟩ := hy_ray
    exact disjoint_left.1 hM₁free (hwy ▸ openTrace_subset_trace M₁ hwop) hr_ray
  refine ⟨hMs, hMh, hMfree, ?_⟩
  -- Build `IsBetween` for both `qM₁` (pushed by `f`) and `qM`, then apply `isBetween_unique` + `stripChart_unique`!
  set qM₁ := incident M₁ s.sign
  set qM := incident M s.sign
  obtain ⟨-, hq1, _, hq1_f, hq1_l, _, _, hq1_base, hq1_bank⟩ := incident_side_of_free hM₁s hM₁h hM₁free
  obtain ⟨-, hq, _, hq_f, hq_l, _, _, hq_base, hq_bank⟩ := incident_side_of_free hMs hMh hMfree
  have hq1_sc : StripChart qM₁.chart (onSphere qM₁.dom) (pt 0) pole := by
    have := hq1.2.2.2.2.1; rwa [hq1_f, hq1_l, hM₁h.1, hM₁h.2.1] at this
  have hq_sc : StripChart qM.chart (onSphere qM.dom) (pt 0) pole := by
    have := hq.2.2.2.2.1; rwa [hq_f, hq_l, hMh.1, hMh.2.1] at this
  have hq1_sub : onSphere qM₁.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1
  have hal_s : (alongRay s).Simple := by
    rw [N14_1.alongRay_eq]; exact N4_5B.simple_ofRaw (N14_1.injective_rayRaw s)
  have hal_h : halfChord (alongRay s) :=
    ⟨alongRay_start s, alongRay_finish s, by
      rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace]
      rintro z ((rfl | rfl) | ⟨r, -, rfl⟩)
      · exact N6_6.pt_zero_mem_closure_half
      · exact N17_2Chart.pole_mem
      · exact N9_8.realPt_mem_closure_half r⟩
  have hdom_eq : f '' onSphere qM₁.dom = onSphere qM.dom := by
    have hmap_al_op : ((alongRay s).map f).openTrace = (alongRay s).openTrace := by
      obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hal_h.2.2 hfc hfi hal_s
      rw [hop, alongRay_openTrace]; exact hbank_s
    have hmap_al_st : ((alongRay s).map f).start = pt 0 := by
      obtain ⟨-, hst, -, -⟩ := map_ends_and_openTrace hK hal_h.2.2 hfc hfi hal_s
      rw [hst, alongRay_start, hf_sc.1.2.1]
    have hmap_al_fn : ((alongRay s).map f).finish = pole := by
      obtain ⟨-, -, hfn, -⟩ := map_ends_and_openTrace hK hal_h.2.2 hfc hfi hal_s
      rw [hfn, alongRay_finish, hf_sc.1.2.2]
    cases s with
    | left =>
      have hB1 : IsBetween (alongRay .left) M₁ (onSphere qM₁.dom) qM₁.chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hq1_sc,
         hM₁h.1.trans (alongRay_start .left).symm, hM₁h.2.1.trans (alongRay_finish .left).symm,
         by rw [alongRay_openTrace]; exact hq1_base, hq1_bank⟩
      have hB1_push := isBetween_push_stripChart hal_s hal_h hM₁s hM₁h hq1_sub hB1 hf_sc
      have hB1_fin : IsBetween (alongRay .left) M (f '' onSphere qM₁.dom) (f ∘ qM₁.chart) :=
        ⟨by have := hB1_push.1; rwa [hmap_al_st, hmap_al_fn, ← alongRay_start .left, ← alongRay_finish .left] at this,
         hMh.1.trans (alongRay_start .left).symm, hMh.2.1.trans (alongRay_finish .left).symm,
         by rw [← hmap_al_op]; exact hB1_push.2.2.2.1, hB1_push.2.2.2.2⟩
      have hB2 : IsBetween (alongRay .left) M (onSphere qM.dom) qM.chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hq_sc,
         hMh.1.trans (alongRay_start .left).symm, hMh.2.1.trans (alongRay_finish .left).symm,
         by rw [alongRay_openTrace]; exact hq_base, hq_bank⟩
      exact isBetween_unique (alongRay_start .left) (alongRay_finish .left) hB2 hB1_fin
    | right =>
      have hB1 : IsBetween M₁ (alongRay .right) (onSphere qM₁.dom) qM₁.chart :=
        ⟨by rw [hM₁h.1, hM₁h.2.1]; exact hq1_sc,
         (alongRay_start .right).trans hM₁h.1.symm, (alongRay_finish .right).trans hM₁h.2.1.symm,
         hq1_bank, by rw [alongRay_openTrace]; exact hq1_base⟩
      have hB1_push := isBetween_push_stripChart hM₁s hM₁h hal_s hal_h hq1_sub hB1 hf_sc
      have hB1_fin : IsBetween M (alongRay .right) (f '' onSphere qM₁.dom) (f ∘ qM₁.chart) :=
        ⟨hB1_push.1, (alongRay_start .right).trans hMh.1.symm, (alongRay_finish .right).trans hMh.2.1.symm,
         hB1_push.2.2.2.1, by rw [← hmap_al_op]; exact hB1_push.2.2.2.2⟩
      have hB2 : IsBetween M (alongRay .right) (onSphere qM.dom) qM.chart :=
        ⟨by rw [hMh.1, hMh.2.1]; exact hq_sc,
         (alongRay_start .right).trans hMh.1.symm, (alongRay_finish .right).trans hMh.2.1.symm,
         hq_bank, by rw [alongRay_openTrace]; exact hq_base⟩
      exact isBetween_unique hMh.1 hMh.2.1 hB2 hB1_fin
  have hcomp_sc : StripChart (f ∘ qM₁.chart) (onSphere qM.dom) (pt 0) pole := by
    rw [← hdom_eq]
    have h := N17_2Comp.stripChart_comp (ChartChoice.pole_not_mem hf_sc) hf_sc hq1_sc hq1_sub
    simpa [hf_sc.1.2.1, hf_sc.1.2.2] using h
  exact N17_2Chart.stripChart_unique (ChartChoice.pole_not_mem hq_sc) hcomp_sc hq_sc

/-- Conformal pushforward of the upward-pass law `((bufferedWalks k s u₁ M₁).map Prod.fst)` along
any `StripChart f D (pt 0) pole` satisfying `f ∘ qM₁.chart = qM.chart ∘ dilation a` and
`u₁.inSide qM₁ = (u.inSide qM).dil a⁻¹`. -/
theorem upWalk_push_stripChart_eq {k a : ℝ} {s : Side} {u u₁ : Wall} {M₁ : Curve} {D : Region} {f : SphereMap}
    (hk : ordinary k) (hu : u.valid) (hu₁ : u₁.valid) (ha : 0 < a) (h73 : N7_3At k)
    (hf_sc : StripChart f D (pt 0) pole)
    (hM₁s : M₁.Simple) (hM₁h : halfChord M₁) (hM₁free : Disjoint M₁.realTrace s.ray)
    (hMs : (M₁.map f).Simple) (hMh : halfChord (M₁.map f)) (hMfree : Disjoint (M₁.map f).realTrace s.ray)
    (hchart_eq : EqOn (f ∘ (incident M₁ s.sign).chart) ((incident (M₁.map f) s.sign).chart ∘ dilation a) (closure half))
    (hwall_eq : u₁.inSide (incident M₁ s.sign) = (u.inSide (incident (M₁.map f) s.sign)).dil a⁻¹) :
    ((bufferedWalks k s u₁ M₁).map Prod.fst).map (fun c => c.map f) =
      (bufferedWalks k s u (M₁.map f)).map Prod.fst := by
  set M := M₁.map f
  set qM₁ := incident M₁ s.sign
  set qM := incident M s.sign
  set v := u.inSide qM
  set v₁ := u₁.inSide qM₁
  have hv : v.valid := (inSide_valid_and_val hu hMs hMh hMfree).1
  have hv₁ : v₁.valid := (inSide_valid_and_val hu₁ hM₁s hM₁h hM₁free).1
  obtain ⟨hsamp, hgood_v, _, hfresh_v, _⟩ := h73 s v hv
  obtain ⟨_, hgood_v₁, _, hfresh_v₁, _⟩ := h73 s v₁ hv₁
  -- By `upPass_arc_dil_law` at `a⁻¹ > 0`:
  have ha_inv : 0 < a⁻¹ := inv_pos.2 ha
  have hdil_law := upPass_arc_dil_law hk hv ha_inv hsamp hgood_v hfresh_v
  rw [← hwall_eq] at hdil_law
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfc := hf_sc.1.1.2
  obtain ⟨hM₁_spec, hq1, _, _, _, _, _, _, _⟩ := incident_side_of_free hM₁s hM₁h hM₁free
  obtain ⟨hM_spec, hq, _, _, _, _, _, _, _⟩ := incident_side_of_free hMs hMh hMfree
  have hq1_c := hq1.2.2.2.2.1.1.1.2
  have hq_c := hq.2.2.2.2.1.1.1.2
  have hq1_maps : MapsTo qM₁.chart (closure half) (closure half) := fun z hz =>
    (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1)
      (N6_6Branch.closed_image hq1 ▸ mem_image_of_mem _ hz)
  have hch1_eq : ∀ z : N42_1ChartRead.K, wallChart s M₁ z = qM₁.chart z := fun z => by
    have := N3_2.wallChart_spec hM₁_spec z.2; rwa [N3_2.fill_at _ z.2] at this
  have hch_eq : ∀ z : N42_1ChartRead.K, wallChart s M z = qM.chart z := fun z => by
    have := N3_2.wallChart_spec hM_spec z.2; rwa [N3_2.fill_at _ z.2] at this
  have hae_arc_v : AEMeasurable (fun h => (upPass k s v h).arc) ((passWord k s v).field k) :=
    ((measurable_upArcCode s hsamp).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
      (upArcCode_eq_of_fresh hk hv h73 hgood_v hfresh_v)
  -- Express `(bufferedWalks k s u₀ M₀).map Prod.fst` as pushforward of `upPass.arc` along `q₀.chart`!
  have h_up_eq : ∀ (u₀ : Wall) (M₀ : Curve) (hu₀ : u₀.valid) (hMs₀ : M₀.Simple) (hMh₀ : halfChord M₀)
      (hMfree₀ : Disjoint M₀.realTrace s.ray),
      (bufferedWalks k s u₀ M₀).map Prod.fst =
        (((passWord k s (u₀.inSide (incident M₀ s.sign))).field k).map
          (fun h => (upPass k s (u₀.inSide (incident M₀ s.sign)) h).arc)).map
          (fun c => c.map (incident M₀ s.sign).chart) := fun u₀ M₀ hu₀ hMs₀ hMh₀ hMfree₀ => by
    set q₀ := incident M₀ s.sign
    set v₀ := u₀.inSide q₀
    have hv₀ : v₀.valid := (inSide_valid_and_val hu₀ hMs₀ hMh₀ hMfree₀).1
    obtain ⟨_, hgood₀, hgood_dn₀, hfresh₀, _⟩ := h73 s v₀ hv₀
    obtain ⟨hspec₀, hq₀, _, _, _, _, _, _, _⟩ := incident_side_of_free hMs₀ hMh₀ hMfree₀
    have hq₀_c := hq₀.2.2.2.2.1.1.1.2
    have hch₀_eq : ∀ z : N42_1ChartRead.K, wallChart s M₀ z = q₀.chart z := fun z => by
      have := N3_2.wallChart_spec hspec₀ z.2; rwa [N3_2.fill_at _ z.2] at this
    have hae_a0 : AEMeasurable (fun h => (upPass k s v₀ h).arc) ((passWord k s v₀).field k) :=
      ((measurable_upArcCode s hsamp).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
        (upArcCode_eq_of_fresh hk hv₀ h73 hgood₀ hfresh₀)
    have htr_m : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    have hm_map0 : AEMeasurable (fun c : Curve => c.map q₀.chart)
        (((passWord k s v₀).field k).map (fun h => (upPass k s v₀ h).arc)) := by
      have hm := N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart s M₀) |>.prodMk measurable_id)
      refine hm.aemeasurable.congr ?_
      rw [Measure.ae_map_iff hae_a0 htr_m]
      exact hgood₀.mono fun h hg => N42_1RecordOperations.mapCurve_eq hq₀_c hch₀_eq hg.2.1.2.2
    unfold bufferedWalks directWalkLaw
    have hae_both₀ := aemeasurable_bothPasses hk hv₀ h73
    have hm_pair : AEMeasurable (fun ab : WalkPair => (ab.1.map q₀.chart, ab.2.map q₀.chart))
        (((passWord k s v₀).field k).map (bothPasses k s v₀)) := by
      have hm := (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart s M₀) |>.prodMk measurable_fst)).prodMk
        (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart s M₀) |>.prodMk measurable_snd))
      have htr2_m : MeasurableSet {ab : WalkPair | ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half} :=
        (htr_m.preimage measurable_fst).inter (htr_m.preimage measurable_snd)
      refine hm.aemeasurable.congr ?_
      rw [Measure.ae_map_iff hae_both₀ htr2_m]
      filter_upwards [hgood₀, hgood_dn₀] with h hg hgd
      have hret_c := hg.2.2.2.2.1.2.2.2.2.1.1.1.2
      have hdn_tr : (upPass k s v₀ h).downArc.trace ⊆ closure half := by
        have hret_cl : MapsTo (upPass k s v₀ h).retained.chart (closure half) (closure half) := fun z hz =>
          (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1)
            (N6_6Branch.closed_image hg.2.2.2.2.1 ▸ mem_image_of_mem _ hz)
        rw [Pass.downArc, N17_2Chart.map_eq hK hgd.2.1.2.2 (hret_c.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange),
          N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact hret_cl (N3_2.mapsTo_exchange (hgd.2.1.2.2 (N17_2Chart.rep_mem_trace _ t)))
      exact Prod.ext (N42_1RecordOperations.mapCurve_eq hq₀_c hch₀_eq hg.2.1.2.2)
        (N42_1RecordOperations.mapCurve_eq hq₀_c hch₀_eq hdn_tr)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm_pair,
      AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp_aemeasurable hm_pair) hae_both₀,
      AEMeasurable.map_map_of_aemeasurable hm_map0 hae_a0]
    rfl
  rw [h_up_eq u₁ M₁ hu₁ hM₁s hM₁h hM₁free, h_up_eq u M hu hMs hMh hMfree, hdil_law]
  set μ_v := ((passWord k s v).field k).map (fun h => (upPass k s v h).arc)
  have htr_m : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  have htr_ae : ∀ᵐ c ∂μ_v, c.trace ⊆ closure half := by
    rw [Measure.ae_map_iff hae_arc_v htr_m]; exact hgood_v.mono fun _ hg => hg.2.1.2.2
  have hmaps_ainv : MapsTo (dilation a⁻¹) (closure half) (closure half) := by
    rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff ha_inv 0
  have hae_dil : AEMeasurable (fun c : Curve => c.map (dilation a⁻¹)) μ_v :=
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := ⟨fun z : N42_1ChartRead.K => dilation a⁻¹ z.1,
      (N61_1.continuous_dilation ha_inv.ne').comp continuous_subtype_val⟩) |>.prodMk measurable_id)).aemeasurable.congr
      (htr_ae.mono fun c hc => N42_1RecordOperations.mapCurve_eq (N61_1.continuous_dilation ha_inv.ne').continuousOn (fun _ => rfl) hc)
  have hae_qM₁ : AEMeasurable (fun c : Curve => c.map qM₁.chart) (μ_v.map (fun c => c.map (dilation a⁻¹))) := by
    refine (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart s M₁) |>.prodMk measurable_id)).aemeasurable.congr ?_
    rw [Measure.ae_map_iff hae_dil htr_m]
    filter_upwards [htr_ae] with c hc
    have htr_da : (c.map (dilation a⁻¹)).trace ⊆ closure half := by
      rw [N17_2Chart.map_eq hK hc (N61_1.continuous_dilation ha_inv.ne').continuousOn, N4_1.trace_ofRaw]
      rintro _ ⟨t, rfl⟩; exact hmaps_ainv (hc (N17_2Chart.rep_mem_trace _ t))
    exact N42_1RecordOperations.mapCurve_eq hq1_c hch1_eq htr_da
  have hae_f : AEMeasurable (fun c : Curve => c.map f)
      ((μ_v.map (fun c => c.map (dilation a⁻¹))).map (fun c => c.map qM₁.chart)) := by
    let fK : ContinuousMap N42_1ChartRead.K Sph := ⟨fun z => f z.1, hfc.comp_continuous continuous_subtype_val fun z => z.2⟩
    refine (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := fK) |>.prodMk measurable_id)).aemeasurable.congr ?_
    rw [Measure.ae_map_iff hae_qM₁ htr_m, Measure.ae_map_iff hae_dil htr_m]
    filter_upwards [htr_ae] with c hc
    have htr_da : (c.map (dilation a⁻¹)).trace ⊆ closure half := by
      rw [N17_2Chart.map_eq hK hc (N61_1.continuous_dilation ha_inv.ne').continuousOn, N4_1.trace_ofRaw]
      rintro _ ⟨t, rfl⟩; exact hmaps_ainv (hc (N17_2Chart.rep_mem_trace _ t))
    have htr_q1 : ((c.map (dilation a⁻¹)).map qM₁.chart).trace ⊆ closure half := by
      rw [N17_2Chart.map_eq hK htr_da hq1_c, N4_1.trace_ofRaw]
      rintro _ ⟨t, rfl⟩; exact hq1_maps (htr_da (N17_2Chart.rep_mem_trace _ t))
    exact N42_1RecordOperations.mapCurve_eq hfc (fun _ => rfl) htr_q1
  rw [AEMeasurable.map_map_of_aemeasurable hae_f hae_qM₁,
    AEMeasurable.map_map_of_aemeasurable (hae_f.comp_aemeasurable hae_qM₁) hae_dil]
  refine Measure.map_congr ?_
  filter_upwards [htr_ae] with c hc
  have htr_da : (c.map (dilation a⁻¹)).trace ⊆ closure half := by
    rw [N17_2Chart.map_eq hK hc (N61_1.continuous_dilation ha_inv.ne').continuousOn, N4_1.trace_ofRaw]
    rintro _ ⟨t, rfl⟩; exact hmaps_ainv (hc (N17_2Chart.rep_mem_trace _ t))
  rw [N17_2Chart.map_map hK hK htr_da hq1_c hq1_maps hfc,
    N17_2Chart.map_map hK hK hc (N61_1.continuous_dilation ha_inv.ne').continuousOn hmaps_ainv (hfc.comp hq1_c hq1_maps)]
  refine N17_2Chart.map_congr hc fun z hz => ?_
  change (f ∘ qM₁.chart) (dilation a⁻¹ z) = qM.chart z
  rw [hchart_eq (hmaps_ainv hz)]
  change qM.chart (dilation a (dilation a⁻¹ z)) = qM.chart z
  congr 1
  cases z with
  | infty => rfl
  | coe w =>
    simp only [dilation, atInfinity, OnePoint.map, OnePoint.coe_eq_coe]
    change ((a : ℂ) * ((a⁻¹ : ℂ) * w)) = w
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

/-! ### 3. Complete discharge of `UpPassExchange.down_fiber_oneWall` -/

/-- **Complete discharge of `UpPassExchange.down_fiber_oneWall`** for `remWall := physRemaining`
from exact `N7_2At k` and `N7_3At k` ALONE! -/
theorem down_fiber_oneWall_of_n7_2_n7_3 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = some s)
    (h72 : N7_2At k) (h73 : N7_3At k)
    (J₁ : Measure (Curve × WalkPair)) (hJ₁P : IsProbabilityMeasure J₁)
    (hJ₁fst : J₁.map Prod.fst = p.ordinaryLaw k)
    (hG₁ : Given J₁ Prod.fst Prod.snd (bufferedWalks k s (p.wall s)))
    (hG_U : Given J₁ (Prod.fst ∘ Prod.snd) Prod.fst
      (fun U => inChart (incident U s.opp.sign).chart
        ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).ordinaryLaw k))) :
    ∃ K_U : Curve → Measure (Curve × Curve),
      Given J₁ (Prod.fst ∘ Prod.snd) (fun z => (z.1, z.2.2)) K_U ∧
      ∀ᵐ U ∂J₁.map (Prod.fst ∘ Prod.snd),
        let qU := incident U s.opp.sign
        let p₁ := p.afterUp s qU (physRemaining s (p.wall s) U)
        let fM : Curve → Curve := fun M => revEx (pocketPullback s U M)
        let fV : Curve → Curve := fun V => downPullbackEx s U V
        let K' := (K_U U).map (fun mv => (fM mv.1, fV mv.2))
        IsProbabilityMeasure K' ∧
        K'.map Prod.fst = p₁.turned.ordinaryLaw k ∧
        Given K' Prod.fst Prod.snd (fun M' => (bufferedWalks k s.opp (physRemaining s (p.wall s) U).flip M').map Prod.fst) ∧
        (∀ᵐ mv ∂K_U U,
          pocketTransport s U (revEx (fM mv.1)) = mv.1 ∧
          downTransport s U (fV mv.2) = mv.2 ∧
          mv.2.Simple ∧ halfChord mv.2.rev ∧ Disjoint mv.2.rev.realTrace s.opp.ray) := by
  haveI : IsProbabilityMeasure J₁ := hJ₁P
  set u := p.wall s
  have hu : u.valid := hp.1 s
  have hreq : p.required s := Or.inr hone
  have hsamp : Sampler sampleStage := (h73 s u hu).1
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM_good : ∀ᵐ M ∂J₁.map Prod.fst, M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray := by
    rw [hJ₁fst]
    filter_upwards [hmid] with M ⟨hMh, hMs, hav⟩
    exact ⟨hMs, hMh, disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s hreq) hx ⟨x, hxr, rfl⟩⟩
  -- Build the two Markov kernels `K₁ M = upWalkCode (u, M)` and `K₂ (M, U) = downWalkCode u M U`!
  let K₁ : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 s (u, M),
      (measurable_upWalkCode hk.1 s hsamp).comp (measurable_const.prodMk measurable_id)⟩
  let K₂ : Kernel (Curve × Curve) Curve :=
    ⟨fun MU => downWalkCode k hk.1 s u MU.1 MU.2,
      (measurable_downWalkCode hk.1 s hsamp).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)⟩
  haveI : IsMarkovKernel K₁ := ⟨fun M => by
    change IsProbabilityMeasure (upWalkCode k hk.1 s (u, M))
    unfold upWalkCode
    set L := (N5_3.exists_word_field_kernel k hk.1).choose
    set v := inSideCode s (u, M)
    set P_v := L (passWordCode k s v)
    haveI : IsProbabilityMeasure (if IsProbabilityMeasure P_v then P_v else Measure.dirac 0) := by
      split_ifs with h <;> [exact h; infer_instance]
    have hm : Measurable (fun h : HField =>
        N42_1RecordOperations.mapCurve (wallChart s M) (upArcCode k s (v, h))) :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk ((measurable_upArcCode s hsamp).comp (measurable_const.prodMk measurable_id)))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩
  haveI : IsMarkovKernel K₂ := ⟨fun MU => isProbabilityMeasure_downWalkCode hk.1 s hsamp u MU.1 MU.2⟩
  -- Upgrade `hG₁` to the exact `compProd` kernel `K₁ M ⊗ₘ K₂ (M, ·)` using `bufferedWalks_characterization`!
  have hG₁_cp : Given J₁ Prod.fst Prod.snd
      (fun M => (K₁ M) ⊗ₘ ⟨fun U => K₂ (M, U), K₂.measurable.comp (measurable_const.prodMk measurable_id)⟩) := by
    refine N20_0.given_kernel_congr hG₁ ?_
    filter_upwards [hM_good] with M ⟨hMs, hMh, hMfree⟩
    exact (bufferedWalks_characterization hk hu h73 hMs hMh hMfree).2.2.2.2
  -- Apply `given_compProd_swap` to obtain `κ_M` and the explicit fiber kernel `K_U`!
  obtain ⟨κ_M, hκM, hκae, hG_KU⟩ := given_compProd_swap hG₁_cp hG_U
  haveI : IsMarkovKernel κ_M := hκM
  let K_U : Curve → Measure (Curve × Curve) := fun U =>
    (κ_M U) ⊗ₘ ⟨fun M => K₂ (M, U), K₂.measurable.comp (measurable_id.prodMk measurable_const)⟩
  refine ⟨K_U, hG_KU, ?_⟩
  -- Show `U` satisfies all `physRemaining` properties for `J₁.map (Prod.fst ∘ Prod.snd)`-a.e. `U`!
  -- First, transfer the measurable `physRemaining` properties from `bufferedWalks_characterization` along `hG₁`!
  have hU_good_ae : ∀ᵐ U ∂J₁.map (Prod.fst ∘ Prod.snd),
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      physDescribes s u U (physRemaining s u U) ∧
      (physRemaining s u U).valid ∧ (physRemaining s u U).bottom = 0 ∧
      (physRemaining s u U).top = 0 ∧
      (∀ x : ℝ, 0 ≤ x → (physRemaining s u U).val x ≤ 0) := by
    -- Reuse the exact measurable subset `E_U : Set Curve` via `remCode` + Tonelli integral = 0!
    let rC : Curve → Wall := fun U => remCode s (u, U)
    have hrC_m : Measurable rC := (measurable_remCode s).comp (measurable_const.prodMk measurable_id)
    have hm_hc : MeasurableSet {U : Curve | halfChord U} :=
      (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
        ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
    have hm_disj : MeasurableSet {U : Curve | Disjoint U.realTrace s.opp.ray} := by
      have he : {U : Curve | Disjoint U.realTrace s.opp.ray} = {U | Disjoint U.trace s.opp.physicalRay} := by
        ext U; simp only [mem_setOf_eq, Set.disjoint_left]
        exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
      rw [he]; exact measurableSet_disjoint_ray s.opp
    have hm_wall_valid : MeasurableSet {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
        (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0)} := by
      have hm_v : MeasurableSet {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} := by
        have he : {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} =
            ⋃ n : ℕ, {w | w.steps.length = n} ∩
              (⋂ i : Fin n, {w | 0 < (w.steps.getD i.1 (0, 0)).1 ∧ (w.steps.getD i.1 (0, 0)).2 ≠ 0}) ∩
              (⋂ i : Fin n, ⋂ j : Fin n, {w | i.1 < j.1 → (w.steps.getD i.1 (0, 0)).1 < (w.steps.getD j.1 (0, 0)).1}) := by
          ext w; simp only [Wall.valid, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
          constructor
          · rintro ⟨⟨hsm, hpos⟩, hdne⟩
            refine ⟨w.steps.length, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, fun i j hij => ?_⟩
            · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using hpos i
            · simpa [Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using hdne i
            · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2, j.2] using hsm hij
          · rintro ⟨n, ⟨rfl, h1⟩, hsm⟩
            refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i => ?_⟩
            · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2, j.2] using hsm i j hij
            · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using (h1 i).1
            · simpa [Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using (h1 i).2
        rw [he]
        refine MeasurableSet.iUnion fun n => ?_
        have hlen := (N42_1ListCode.measurable_length.comp measurable_wall_steps) (MeasurableSet.singleton n)
        have h1 := MeasurableSet.iInter fun i : Fin n =>
          (measurableSet_lt measurable_const (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps))).inter
            (((measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps)) (MeasurableSet.singleton 0)).compl)
        have h2 := MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun j : Fin n => by
          by_cases hij : i.1 < j.1
          · simp only [hij, true_implies]
            exact measurableSet_lt
              (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps))
              (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp measurable_wall_steps))
          · simp only [hij, false_implies]; exact MeasurableSet.univ
        exact (hlen.inter h1).inter h2
      have hm_val_q : ∀ q : ℚ, Measurable (fun w : Wall => w.val q) := fun q => by
        have hsum : Measurable (fun w : Wall => ∑ i : w.Idx, if w.pos i ≤ (q : ℝ) then w.diff i else 0) := by
          refine measurable_of_measurable_union_cover (fun n : ℕ => {w : Wall | w.steps.length = n})
            (fun n => (N42_1ListCode.measurable_length.comp measurable_wall_steps) (MeasurableSet.singleton n))
            (by ext w; simp) fun n => ?_
          have heq : ({w : Wall | w.steps.length = n}).restrict (fun w => ∑ i : w.Idx, if w.pos i ≤ (q : ℝ) then w.diff i else 0) =
              ({w : Wall | w.steps.length = n}).restrict (fun w =>
                ∑ i : Fin n, if (w.steps.getD i.1 (0, 0)).1 ≤ (q : ℝ) then (w.steps.getD i.1 (0, 0)).2 else 0) := by
            funext ⟨w, hw⟩; simp only [restrict_apply, mem_setOf_eq] at hw ⊢; subst hw
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Wall.pos, Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2]
          rw [heq]
          refine (Finset.measurable_sum Finset.univ fun i _ => ?_).restrict
          have hm_i := (N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps
          exact Measurable.ite (measurableSet_le (measurable_fst.comp hm_i) measurable_const)
            (measurable_snd.comp hm_i) measurable_const
        exact measurable_wall_bottom.add hsum
      have he : {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
          (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0)} =
          {w | w.valid ∧ ∀ i, w.diff i ≠ 0} ∩ {w | w.bottom = 0} ∩ {w | w.top = 0} ∩
          (⋂ q : ℚ, {w | 0 ≤ (q : ℝ) → w.val q ≤ 0}) := by ext w; simp [and_assoc]
      rw [he]
      exact ((hm_v.inter (measurable_wall_bottom (MeasurableSet.singleton 0))).inter
        (measurable_wall_top (MeasurableSet.singleton 0))).inter
        (MeasurableSet.iInter fun q : ℚ => by
          by_cases hq : 0 ≤ (q : ℝ)
          · simp only [hq, true_implies]; exact (hm_val_q q) measurableSet_Iic
          · simp only [hq, false_implies]; exact MeasurableSet.univ)
    have hm_exp_Ur : Measurable (fun q : Curve × ℝ => exposedCode s (u, q.1) q.2) := by
      have hm_val_re : Measurable (fun p : Sph => (value p).re) := by
        refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
        · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).re) = fun _ => (value pole).re := by
            funext ⟨p, hp⟩; simp at hp; subst hp; rfl
          rw [this]; exact measurable_const
        · have hcont : ContinuousOn (fun p : Sph => (value p).re) ({pole} : Set Sph)ᶜ := fun p hp => by
            rw [← N17_2Chart.pt_value hp]
            exact (Complex.continuous_re.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
          exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
      have hm_val_im : Measurable (fun p : Sph => (value p).im) := by
        refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
        · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).im) = fun _ => (value pole).im := by
            funext ⟨p, hp⟩; simp at hp; subst hp; rfl
          rw [this]; exact measurable_const
        · have hcont : ContinuousOn (fun p : Sph => (value p).im) ({pole} : Set Sph)ᶜ := fun p hp => by
            rw [← N17_2Chart.pt_value hp]
            exact (Complex.continuous_im.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
          exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
      have hm_eval : Measurable (fun q : Curve × ℝ =>
          wallChart s.opp q.1 ⟨realPt (s.sign * q.2), N9_8.realPt_mem_closure_half _⟩) := by
        have hpt : Measurable (fun r : ℝ => (⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩ : N42_1ChartRead.K)) :=
          ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).subtype_mk _).measurable
        exact continuous_eval.measurable.comp (((measurable_wallChart s.opp).comp measurable_fst).prodMk (hpt.comp measurable_snd))
      have hm_orig : MeasurableSet {q : Curve × ℝ | origCode s q.1 q.2} := by
        have heq : {q : Curve × ℝ | origCode s q.1 q.2} =
            ⋃ m : ℕ, ⋂ q : ℚ,
              {x : Curve × ℝ | |x.2 - (q : ℝ)| < 1 / ((m : ℝ) + 1)}ᶜ ∪
              {x : Curve × ℝ | 0 < (q : ℝ)}ᶜ ∪
              {x : Curve × ℝ |
                let p := wallChart s.opp x.1 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
                p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re} := by
          ext x; simp only [origCode, mem_setOf_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]; tauto
        rw [heq]
        refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
        have h1 := measurableSet_lt (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)) measurable_const
        have h2 : MeasurableSet {x : Curve × ℝ | (0 : ℝ) < (q : ℝ)} := MeasurableSet.const _
        have hm_pq := hm_eval.comp (measurable_fst.prodMk measurable_const)
        have h3 := ((hm_pq (MeasurableSet.singleton pole)).compl).inter
          (((hm_val_im.comp hm_pq) (MeasurableSet.singleton 0)).inter
            ((measurable_const.mul (hm_val_re.comp hm_pq)) measurableSet_Ioi))
        exact (h1.compl.union h2.compl).union h3
      have hm_uval : Measurable (fun x : ℝ => u.val x) := by
        unfold Wall.val
        exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
          Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)
      unfold exposedCode
      exact Measurable.ite hm_orig (hm_uval.comp (continuous_abs.measurable.comp (hm_val_re.comp hm_eval))) measurable_const
    let errInt : Curve → ℝ≥0∞ := fun U =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |(rC U).val r - exposedCode s (u, U) r| ∂volume
    have herr_m : Measurable errInt := by
      have hm_rC_val : Measurable (fun q : Curve × ℝ => (rC q.1).val q.2) := by
        have hsum : Measurable (fun q : Curve × ℝ => ∑ i : (rC q.1).Idx, if (rC q.1).pos i ≤ q.2 then (rC q.1).diff i else 0) := by
          refine measurable_of_measurable_union_cover (fun n : ℕ => {q : Curve × ℝ | (rC q.1).steps.length = n})
            (fun n => (N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp (hrC_m.comp measurable_fst))) (MeasurableSet.singleton n))
            (by ext q; simp) fun n => ?_
          have heq : ({q : Curve × ℝ | (rC q.1).steps.length = n}).restrict (fun q => ∑ i : (rC q.1).Idx, if (rC q.1).pos i ≤ q.2 then (rC q.1).diff i else 0) =
              ({q : Curve × ℝ | (rC q.1).steps.length = n}).restrict (fun q =>
                ∑ i : Fin n, if ((rC q.1).steps.getD i.1 (0, 0)).1 ≤ q.2 then ((rC q.1).steps.getD i.1 (0, 0)).2 else 0) := by
            funext ⟨⟨U, r⟩, hlen⟩; simp only [restrict_apply, mem_setOf_eq] at hlen ⊢
            let w := rC U; change ∑ i : w.Idx, _ = _; change w.steps.length = n at hlen; subst hlen
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Wall.pos, Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2]
          rw [heq]
          refine (Finset.measurable_sum Finset.univ fun i _ => ?_).restrict
          have hm_i := (N42_1ListCode.measurable_getD (0, 0) i.1).comp (measurable_wall_steps.comp (hrC_m.comp measurable_fst))
          exact Measurable.ite (measurableSet_le (measurable_fst.comp hm_i) measurable_snd) (measurable_snd.comp hm_i) measurable_const
        exact (measurable_wall_bottom.comp (hrC_m.comp measurable_fst)).add hsum
      exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hm_rC_val.sub hm_exp_Ur))).lintegral_prod_right'
    let E_U : Set Curve :=
      {U | U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        (rC U).valid ∧ (∀ i, (rC U).diff i ≠ 0) ∧ (rC U).bottom = 0 ∧ (rC U).top = 0 ∧
        (∀ q : ℚ, 0 ≤ (q : ℝ) → (rC U).val q ≤ 0) ∧ errInt U = 0}
    have hEU_m : MeasurableSet E_U :=
      (N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disj)).inter
        ((hrC_m hm_wall_valid).inter (herr_m (MeasurableSet.singleton 0)))
    have hEU_ae : ∀ᵐ U ∂J₁.map (Prod.fst ∘ Prod.snd), U ∈ E_U := by
      rw [ae_iff, Measure.map_apply (measurable_fst.comp measurable_snd) hEU_m.compl]
      have hG := hG₁.2.2.2.2 univ (Prod.fst ⁻¹' E_Uᶜ) MeasurableSet.univ (measurable_fst hEU_m.compl)
      have hset : (Prod.fst ∘ Prod.snd) ⁻¹' E_Uᶜ = {z : Curve × WalkPair | z.1 ∈ univ ∧ z.2 ∈ Prod.fst ⁻¹' E_Uᶜ} := by
        ext z; simp
      rw [hset, hG, setLIntegral_univ]
      have h0 : ∀ᵐ M ∂J₁.map Prod.fst, bufferedWalks k s u M (Prod.fst ⁻¹' E_Uᶜ) = 0 := by
        filter_upwards [hM_good] with M ⟨hMs, hMh, hMfree⟩
        have hch := (bufferedWalks_characterization hk hu h73 hMs hMh hMfree).2.2.1
        rw [← ae_iff]
        filter_upwards [hch] with W ⟨hUs, hUh, hUfree, hdesc, hv1, hbot, htop, hle, -⟩
        have hrc : rC W.1 = physRemaining s u W.1 := remCode_eq_physRemaining hUs hUh hUfree hdesc
        refine ⟨hUs, hUh, hUfree, hrc ▸ hv1, hrc ▸ hdesc.2.1, hrc ▸ hbot, hrc ▸ htop,
          fun q hq => hrc ▸ hle q hq, ?_⟩
        dsimp only [errInt]
        have hm_f : Measurable (fun r : ℝ => ENNReal.ofReal |(rC W.1).val r - exposedCode s (u, W.1) r|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((by unfold Wall.val; exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
                Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)).sub
              (hm_exp_Ur.comp (measurable_const.prodMk measurable_id))))
        rw [lintegral_eq_zero_iff' hm_f.aemeasurable, hrc]
        filter_upwards [hdesc.2.2, ae_restrict_mem measurableSet_Ioi] with r hr hpos
        rw [exposedCode_eq_physExposed hUs hUh hUfree hpos, hr, sub_self, abs_zero, ENNReal.ofReal_zero]
      have h0_J : ∀ᵐ z ∂J₁, bufferedWalks k s u z.1 (Prod.fst ⁻¹' E_Uᶜ) = 0 :=
        ae_of_ae_map measurable_fst.aemeasurable h0
      exact (lintegral_eq_zero_iff' ((Measure.measurable_coe (measurable_fst hEU_m.compl)).comp_aemeasurable
        (hG₁.2.2.1.comp_aemeasurable measurable_fst.aemeasurable))).2 h0_J
    filter_upwards [hEU_ae] with U ⟨hUs, hUh, hUfree, hv, hdne, hbot, htop, hle_q, herr0⟩
    have hdesc_rC : physDescribes s u U (rC U) := by
      refine ⟨hv, hdne, ?_⟩
      have hm_f : Measurable (fun r : ℝ => ENNReal.ofReal |(rC U).val r - exposedCode s (u, U) r|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((by unfold Wall.val; exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
              Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)).sub
            (hm_exp_Ur.comp (measurable_const.prodMk measurable_id))))
      have hae_diff := (lintegral_eq_zero_iff' hm_f.aemeasurable).1 herr0
      filter_upwards [hae_diff, ae_restrict_mem measurableSet_Ioi] with r hr hpos
      have habs0 : |(rC U).val r - exposedCode s (u, U) r| = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.1 hr) (abs_nonneg _)
      rw [sub_eq_zero.1 (abs_eq_zero.1 habs0), exposedCode_eq_physExposed hUs hUh hUfree hpos]
    have hdesc_eps : physDescribes s u U (physRemaining s u U) := Classical.epsilon_spec ⟨rC U, hdesc_rC⟩
    have heq_phys : physRemaining s u U = rC U :=
      wall_eq_of_ae_val hdesc_eps.1 hv hdesc_eps.2.1 hdne
        (hdesc_eps.2.2.and hdesc_rC.2.2 |>.mono fun _ ⟨h1, h2⟩ => h1.trans h2.symm)
    rw [heq_phys]
    refine ⟨hUs, hUh, hUfree, heq_phys ▸ hdesc_eps, hv, hbot, htop, fun x hx => ?_⟩
    have hev := wall_val_eventually_eq_right hv x
    rw [Metric.eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hδ_eq⟩ := hev
    obtain ⟨q, hqx, hqlt⟩ := exists_rat_btwn (show x < x + δ by linarith)
    rw [← hδ_eq (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hqx)]; linarith) hqx.le]
    exact hle_q q (hx.trans hqx.le)
  -- Now verify all four properties of `K_U U` for a.e. `U`!
  filter_upwards [hκae, hU_good_ae] with U hκU ⟨hUs, hUh, hUfree, hdesc, hurem_v, hurem_bot, hurem_top, hurem_np⟩
  set qU := incident U s.opp.sign
  set u_rem := physRemaining s u U
  set p₁ := p.afterUp s qU u_rem
  let fM : Curve → Curve := fun M => revEx (pocketPullback s U M)
  let fV : Curve → Curve := fun V => downPullbackEx s U V
  have hfM_m : Measurable fM := measurable_revEx.comp
    ((measurable_pocketPullback s).comp (measurable_const.prodMk measurable_id))
  have hfV_m : Measurable fV :=
    (measurable_downPullbackEx s).comp (measurable_const.prodMk measurable_id)
  have hKU_prob : IsProbabilityMeasure (K_U U) := inferInstance
  set K' := (K_U U).map (fun mv => (fM mv.1, fV mv.2))
  have hK'_prob : IsProbabilityMeasure K' :=
    (Measure.isProbabilityMeasure_map_iff
      ((hfM_m.comp measurable_fst).prodMk (hfV_m.comp measurable_snd)).aemeasurable).2 hKU_prob
  -- Validity & endsOK of `p₁` and `p₁.turned`!
  obtain ⟨hU_spec, hqU, hqU_side, hqU_f, hqU_l, _, _, hqU_base, hqU_bank⟩ := incident_side_of_free hUs hUh hUfree
  have hp₁_v : p₁.valid := Profile.afterUp_valid hp hurem_v hUs hUh hUfree hqU hqU_side
  have hp₁_end : p₁.endsOK := Profile.afterUp_endsOK he hurem_bot hurem_top
  have hp₁_one : p₁.one = some s := by simp [p₁, Profile.afterUp, hone]
  have hp₁_np : ∀ s' : Side, p₁.required s' → ∀ x : ℝ, 0 ≤ x → (p₁.wall s').val x ≤ 0 := by
    intro s' hs' x hx
    have hss : s' = s := by rcases hs' with h | h <;> simp [hp₁_one] at h; exact h.symm
    subst hss; simpa [p₁, Profile.afterUp] using hurem_np x hx
  have hp₁_t_end : p₁.turned.endsOK := Profile.turned_endsOK_of_nonpos hp₁_v hp₁_np
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqU_pc := hqU.2.2.2.2.1.1.1.2
  have hqU_pi := hqU.2.2.2.2.1.2
  have hqU_sc : StripChart qU.chart (onSphere qU.dom) (pt 0) pole := by
    have := hqU.2.2.2.2.1; rwa [hqU_f, hqU_l, hUh.1, hUh.2.1] at this
  have hqU_maps : MapsTo qU.chart (closure half) (closure half) := fun z hz =>
    (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hqU hw).1)
      (N6_6Branch.closed_image hqU ▸ mem_image_of_mem _ hz)
  -- `K_U U`'s first marginal is `κ_M U = inChart qU.chart (p₁.ordinaryLaw k)`!
  have hKU_fst : (K_U U).map Prod.fst = inChart qU.chart (p₁.ordinaryLaw k) := by
    have h1 : (K_U U).map Prod.fst = κ_M U := by
      refine Measure.ext fun S hS => ?_
      rw [Measure.map_apply measurable_fst hS]
      have hset : Prod.fst ⁻¹' S = S ×ˢ univ := by ext z; simp
      rw [hset, Measure.compProd_apply_prod hS MeasurableSet.univ]
      simp [measure_univ]
    rw [h1, hκU]
  -- Property 1: `K'.map Prod.fst = p₁.turned.ordinaryLaw k`!
  obtain ⟨-, -, -, -, hmid₁⟩ := ordinaryLaw_of_n7_2 hp₁_end (h72 p₁ hp₁_v)
  have hK'_fst : K'.map Prod.fst = p₁.turned.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst ((hfM_m.comp measurable_fst).prodMk (hfV_m.comp measurable_snd))]
    change (K_U U).map (fM ∘ Prod.fst) = _
    rw [← Measure.map_map hfM_m measurable_fst, hKU_fst, inChart]
    have hae_qU : AEMeasurable (fun c : Curve => c.map qU.chart) (p₁.ordinaryLaw k) := by
      have hch_eq : ∀ z : N42_1ChartRead.K, wallChart s.opp U z = qU.chart z := fun z => by
        have := N3_2.wallChart_spec hU_spec z.2; rwa [N3_2.fill_at _ z.2] at this
      exact (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart s.opp U) |>.prodMk measurable_id)).aemeasurable.congr
        (hmid₁.mono fun c hc => N42_1RecordOperations.mapCurve_eq hqU_pc hch_eq hc.1.2.2)
    rw [AEMeasurable.map_map_of_aemeasurable hfM_m.aemeasurable hae_qU]
    have hcongr : (p₁.ordinaryLaw k).map (fM ∘ fun c => c.map qU.chart) = (p₁.ordinaryLaw k).map revEx := by
      refine Measure.map_congr ?_
      filter_upwards [hmid₁] with c ⟨hch, hcs, -⟩
      have hmap_s : (c.map qU.chart).Simple := (map_ends_and_openTrace hK hch.2.2 hqU_pc hqU_pi hcs).1
      have hpb : pocketPullback s U (c.map qU.chart) = c := by
        unfold pocketPullback
        cases s with
        | left => exact readRight_eq hU_spec hmap_s ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
        | right => exact N3_2.readLeft_eq hU_spec hmap_s ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
      simp only [Function.comp_apply, fM, hpb]
    rw [hcongr, map_revEx_eq_reverseLaw]
    exact reverseLaw_ordinaryLaw_eq_turned hp₁_end hp₁_t_end (h72 p₁ hp₁_v) (h72 p₁.turned (Profile.valid_turned hp₁_v))
  -- For `K_U U`-a.e. `M = c.map qU.chart`, `M' := fM M = revEx c` is `Simple ∧ halfChord M' ∧ Disjoint M'.realTrace s.opp.ray` AND `pocketTransport s U (revEx M') = M`!
  have hM_good_KU : ∀ᵐ M ∂κ_M U,
      pocketTransport s U (revEx (fM M)) = M ∧
      (fM M).Simple ∧ halfChord (fM M) ∧ Disjoint (fM M).realTrace s.opp.ray := by
    rw [hκU, inChart]
    have hch_eq : ∀ z : N42_1ChartRead.K, wallChart s.opp U z = qU.chart z := fun z => by
      have := N3_2.wallChart_spec hU_spec z.2; rwa [N3_2.fill_at _ z.2] at this
    have hae_qU : AEMeasurable (fun c : Curve => c.map qU.chart) (p₁.ordinaryLaw k) :=
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart s.opp U) |>.prodMk measurable_id)).aemeasurable.congr
        (hmid₁.mono fun c hc => N42_1RecordOperations.mapCurve_eq hqU_pc hch_eq hc.1.2.2)
    have hm_set : MeasurableSet {M : Curve |
        pocketTransport s U (revEx (fM M)) = M ∧
        (fM M).Simple ∧ halfChord (fM M) ∧ Disjoint (fM M).realTrace s.opp.ray} := by
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace s.opp.ray} := by
        have he : {c : Curve | Disjoint c.realTrace s.opp.ray} = {c | Disjoint c.trace s.opp.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
        rw [he]; exact measurableSet_disjoint_ray s.opp
      exact (measurableSet_eq_fun ((measurable_pocketTransport s).comp (measurable_const.prodMk (measurable_revEx.comp hfM_m)))
          measurable_id).inter
        (hfM_m (N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disj)))
    rw [Measure.ae_map_iff hae_qU hm_set]
    filter_upwards [hmid₁] with c ⟨hch, hcs, hav⟩
    have hmap_s : (c.map qU.chart).Simple := (map_ends_and_openTrace hK hch.2.2 hqU_pc hqU_pi hcs).1
    have hpb : pocketPullback s U (c.map qU.chart) = c := by
      unfold pocketPullback
      cases s with
      | left => exact readRight_eq hU_spec hmap_s ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
      | right => exact N3_2.readLeft_eq hU_spec hmap_s ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
    have hfM_c : fM (c.map qU.chart) = revEx c := by simp [fM, hpb]
    have hrev_invol : revEx (revEx c) = c := by
      unfold revEx
      have htr_r := N3_2.trace_rev_subset isClosed_closure hch.2.2
      rw [N3_2.rev_map hK htr_r N17_2Rev.continuous_exchange.continuousOn, rev_rev_curve,
        N17_2Chart.map_map hK hK hch.2.2 N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
          N17_2Rev.continuous_exchange.continuousOn]
      have he : exchange ∘ exchange = id := funext N3_2.exchange_exchange
      rw [he, N61_1.map_id_curve]
    have hpt_c : pocketTransport s U c = c.map qU.chart := by
      unfold pocketTransport
      cases s with
      | left => exact N3_2.joinRight_eq hU_spec hch
      | right => exact joinLeft_eq hU_spec hch.2.2
    have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
      have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    have hcr_tr := N3_2.trace_rev_subset isClosed_closure hch.2.2
    obtain ⟨hM's, hM'st, hM'fn, hM'op⟩ := map_ends_and_openTrace hK hcr_tr
      N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hcs)
    have hM'h : halfChord (revEx c) :=
      ⟨by rw [hM'st, start_rev_curve, hch.2.1, exchange_pole],
       by rw [hM'fn, finish_rev_curve, hch.1, exchange_pt_zero], by
        rw [revEx, N17_2Chart.map_eq hK hcr_tr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hcr_tr (N17_2Chart.rep_mem_trace _ t))⟩
    have hM'free : Disjoint (revEx c).realTrace s.opp.ray := by
      refine disjoint_left.2 fun x hx hxr => ?_
      change realPt x ∈ (revEx c).trace at hx
      have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
        have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0); rw [this] at hxr; simp [Side.ray] at hxr
      have hx_op : realPt x ∈ (revEx c).openTrace := by
        rw [trace_eq_ends_union_openTrace, hM'h.1, hM'h.2.1] at hx
        rcases hx with (h0 | h1) | ho
        · exact absurd h0 hx_ne0
        · exact absurd h1 (OnePoint.coe_ne_infty _)
        · exact ho
      rw [hM'op, openTrace_rev_curve hcs] at hx_op
      obtain ⟨w, hwc, hwx⟩ := hx_op
      have hw_eq : w = exchange (realPt x) := by rw [← hwx, N3_2.exchange_exchange]
      have hsopp : s.opp.opp = s := by cases s <;> rfl
      have hw_s : w ∈ s.physicalRay := by
        rw [hw_eq]; have : exchange '' s.opp.physicalRay = s.physicalRay := by rw [exchange_physicalRay s.opp, hsopp]
        rw [← this]; exact mem_image_of_mem _ ⟨x, hxr, rfl⟩
      exact disjoint_left.1 (hav.2 s (Or.inr hp₁_one)) (openTrace_subset_trace c hwc) hw_s
    rw [hfM_c, hrev_invol]
    exact ⟨hpt_c, hM's, hM'h, hM'free⟩
  -- For every `M` satisfying `hM_good_KU`, pushing `K₂ (M, U) = downWalkCode u M U` through `fV` gives `upWalk_opp(u_rem.flip, fM M)`!
  have hrc_U : remCode s (u, U) = u_rem := remCode_eq_physRemaining hUs hUh hUfree hdesc
  have hK2_push : ∀ M : Curve, (fM M).Simple → halfChord (fM M) → Disjoint (fM M).realTrace s.opp.ray →
      (K₂ (M, U)).map fV = (bufferedWalks k s.opp u_rem.flip (fM M)).map Prod.fst ∧
      ∀ᵐ V ∂K₂ (M, U), downTransport s U (fV V) = V ∧
        V.Simple ∧ halfChord V.rev ∧ Disjoint V.rev.realTrace s.opp.ray := fun M hM's hM'h hM'f => by
    have hup_eq : upWalkCode k hk.1 s.opp (flipCode (remCode s (u, U)), fM M) =
        (bufferedWalks k s.opp u_rem.flip (fM M)).map Prod.fst := by
      rw [hrc_U, flipCode_eq hurem_v]
      exact upWalkCode_eq hk (Wall.valid_flip hurem_v) h73 hM's hM'h hM'f
    have hK2_eq : K₂ (M, U) = ((bufferedWalks k s.opp u_rem.flip (fM M)).map Prod.fst).map (downTransport s U) := by
      change downWalkCode k hk.1 s u M U = _
      unfold downWalkCode; rw [← hup_eq]; rfl
    have hV'_good : ∀ᵐ V' ∂(bufferedWalks k s.opp u_rem.flip (fM M)).map Prod.fst,
        V'.Simple ∧ halfChord V' ∧ Disjoint V'.realTrace s.ray := by
      have hsopp : s.opp.opp = s := by cases s <;> rfl
      have hch := (bufferedWalks_characterization hk (Wall.valid_flip hurem_v) h73 hM's hM'h hM'f).2.2.1
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := by
        have he : {c : Curve | Disjoint c.realTrace s.ray} = {c | Disjoint c.trace s.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
        rw [he]; exact measurableSet_disjoint_ray s
      rw [Measure.ae_map_iff measurable_fst.aemeasurable (N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disj))]
      filter_upwards [hch] with W ⟨h1, h2, h3, -⟩
      rw [hsopp] at h3; exact ⟨h1, h2, h3⟩
    have hdt_m : Measurable (downTransport s U) := (measurable_downTransport s).comp (measurable_const.prodMk measurable_id)
    have hpt_good : ∀ V' : Curve, V'.Simple → halfChord V' → Disjoint V'.realTrace s.ray →
        fV (downTransport s U V') = V' ∧
        (downTransport s U V').Simple ∧ halfChord (downTransport s U V').rev ∧
          Disjoint (downTransport s U V').rev.realTrace s.opp.ray := fun V' hV's hV'h hV'f => by
      have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
        have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
      have hV'r_tr := N3_2.trace_rev_subset isClosed_closure hV'h.2.2
      obtain ⟨hre_s, hre_st, hre_fn, hre_op⟩ := map_ends_and_openTrace hK hV'r_tr
        N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hV's)
      have hre_h : halfChord (revEx V') :=
        ⟨by rw [hre_st, start_rev_curve, hV'h.2.1, exchange_pole],
         by rw [hre_fn, finish_rev_curve, hV'h.1, exchange_pt_zero], by
          rw [revEx, N17_2Chart.map_eq hK hV'r_tr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hV'r_tr (N17_2Chart.rep_mem_trace _ t))⟩
      have hpt : pocketTransport s U (revEx V') = (revEx V').map qU.chart := by
        unfold pocketTransport
        cases s with
        | left => exact N3_2.joinRight_eq hU_spec hre_h
        | right => exact joinLeft_eq hU_spec hre_h.2.2
      obtain ⟨hVs', hVst', hVfn', hVop'⟩ := map_ends_and_openTrace hK hre_h.2.2 hqU_pc hqU_pi hre_s
      have hVr_eq : (downTransport s U V').rev = (revEx V').map qU.chart := by
        simp only [downTransport, rev_rev_curve, hpt]
      have hpb : pocketPullback s U (downTransport s U V').rev = revEx V' := by
        rw [hVr_eq]; unfold pocketPullback
        cases s with
        | left => exact readRight_eq hU_spec hVs' ⟨hre_h.1, hre_h.2.1, hre_h.2.2, rfl⟩
        | right => exact N3_2.readLeft_eq hU_spec hVs' ⟨hre_h.1, hre_h.2.1, hre_h.2.2, rfl⟩
      have hrev_invol : revEx (revEx V') = V' := by
        unfold revEx
        rw [N3_2.rev_map hK hV'r_tr N17_2Rev.continuous_exchange.continuousOn, rev_rev_curve,
          N17_2Chart.map_map hK hK hV'h.2.2 N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
            N17_2Rev.continuous_exchange.continuousOn]
        have he : exchange ∘ exchange = id := funext N3_2.exchange_exchange
        rw [he, N61_1.map_id_curve]
      have hfV_inv : fV (downTransport s U V') = V' := by simp [fV, downPullbackEx, hpb, hrev_invol]
      have hVr_h : halfChord (downTransport s U V').rev := by
        rw [hVr_eq]
        exact ⟨by rw [hVst', hre_h.1, hqU_sc.1.2.1], by rw [hVfn', hre_h.2.1, hqU_sc.1.2.2], by
          rw [N17_2Chart.map_eq hK hre_h.2.2 hqU_pc, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact hqU_maps (hre_h.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
      have hVr_free : Disjoint (downTransport s U V').rev.realTrace s.opp.ray := by
        rw [hVr_eq]; refine disjoint_left.2 fun x hx hxr => ?_
        change realPt x ∈ ((revEx V').map qU.chart).trace at hx
        have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
          have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0); rw [this] at hxr; simp [Side.ray] at hxr
        have hx_op : realPt x ∈ ((revEx V').map qU.chart).openTrace := by
          rw [trace_eq_ends_union_openTrace, hVst', hre_h.1, hqU_sc.1.2.1, hVfn', hre_h.2.1, hqU_sc.1.2.2] at hx
          rcases hx with (h0 | h1) | ho
          · exact absurd h0 hx_ne0
          · exact absurd h1 (OnePoint.coe_ne_infty _)
          · exact ho
        rw [hVop'] at hx_op
        obtain ⟨w, hwre, hwx⟩ := hx_op
        obtain ⟨y, hy_ray, hyx⟩ : realPt x ∈ qU.chart '' s.opp.physicalRay := hqU_base.symm ▸ ⟨x, hxr, rfl⟩
        have hy_cl : y ∈ closure half := by obtain ⟨r, -, rfl⟩ := hy_ray; exact N9_8.realPt_mem_closure_half r
        have hwy : w = y := hqU_pi (hre_h.2.2 (openTrace_subset_trace _ hwre)) hy_cl (hwx.trans hyx.symm)
        rw [hre_op, openTrace_rev_curve hV's] at hwre
        obtain ⟨z, hzV', hzw⟩ := hwre
        have hz_eq : z = exchange y := by rw [← hwy, ← hzw, N3_2.exchange_exchange]
        have hsopp : s.opp.opp = s := by cases s <;> rfl
        have hz_ray : z ∈ s.physicalRay := by
          rw [hz_eq]; have : exchange '' s.opp.physicalRay = s.physicalRay := by rw [exchange_physicalRay s.opp, hsopp]
          rw [← this]; exact mem_image_of_mem _ hy_ray
        obtain ⟨r, hr, hzr⟩ := hz_ray
        exact disjoint_left.1 hV'f (hzr ▸ openTrace_subset_trace V' hzV') hr
      exact ⟨hfV_inv, by rw [← rev_rev_curve (downTransport s U V')]; exact simple_rev_curve (hVr_eq ▸ hVs'), hVr_h, hVr_free⟩
    constructor
    · rw [hK2_eq, Measure.map_map hfV_m hdt_m]
      have hcongr : ∀ᵐ V' ∂(bufferedWalks k s.opp u_rem.flip (fM M)).map Prod.fst, (fV ∘ downTransport s U) V' = V' :=
        hV'_good.mono fun V' h => (hpt_good V' h.1 h.2.1 h.2.2).1
      rw [Measure.map_congr hcongr, Measure.map_id]
    · rw [hK2_eq]
      have hm_set : MeasurableSet {V : Curve | downTransport s U (fV V) = V ∧
          V.Simple ∧ halfChord V.rev ∧ Disjoint V.rev.realTrace s.opp.ray} := by
        have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
          (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
            ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
              (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
        have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace s.opp.ray} := by
          have he : {c : Curve | Disjoint c.realTrace s.opp.ray} = {c | Disjoint c.trace s.opp.physicalRay} := by
            ext c; simp only [mem_setOf_eq, Set.disjoint_left]
            exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
          rw [he]; exact measurableSet_disjoint_ray s.opp
        exact (measurableSet_eq_fun (hdt_m.comp hfV_m) measurable_id).inter
          (N4_5I.measurableSet_simple.inter ((hm_hc.inter hm_disj).preimage N17_2Rev.continuous_rev.measurable))
      rw [Measure.ae_map_iff hdt_m.aemeasurable hm_set]
      filter_upwards [hV'_good] with V' ⟨h1, h2, h3⟩
      obtain ⟨hinv, hVs, hVrh, hVrf⟩ := hpt_good V' h1 h2 h3
      exact ⟨by rw [hinv], hVs, hVrh, hVrf⟩
  -- Property 2: `Given K' Prod.fst Prod.snd (fun M' => (bufferedWalks k s.opp u_rem.flip M').map Prod.fst)`!
  have hK'_given : Given K' Prod.fst Prod.snd (fun M' => (bufferedWalks k s.opp u_rem.flip M').map Prod.fst) := by
    have hK_aem : AEMeasurable (fun M' => (bufferedWalks k s.opp u_rem.flip M').map Prod.fst) (K'.map Prod.fst) := by
      refine ((measurable_upWalkCode hk.1 s.opp hsamp).comp (measurable_const (a := u_rem.flip) |>.prodMk measurable_id)).aemeasurable.congr ?_
      rw [hK'_fst]
      obtain ⟨-, -, -, -, hmid_t⟩ := ordinaryLaw_of_n7_2 hp₁_t_end (h72 p₁.turned (Profile.valid_turned hp₁_v))
      filter_upwards [hmid_t] with M' ⟨hM'h, hM's, hav⟩
      have hreq_opp : p₁.turned.required s.opp := Or.inr (by simp [Profile.turned, hp₁_one])
      exact upWalkCode_eq hk (Wall.valid_flip hurem_v) h73 hM's hM'h
        (disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s.opp hreq_opp) hx ⟨x, hxr, rfl⟩)
    have hK_prob : ∀ᵐ M' ∂K'.map Prod.fst, IsProbabilityMeasure ((bufferedWalks k s.opp u_rem.flip M').map Prod.fst) := by
      rw [hK'_fst]
      obtain ⟨-, -, -, -, hmid_t⟩ := ordinaryLaw_of_n7_2 hp₁_t_end (h72 p₁.turned (Profile.valid_turned hp₁_v))
      filter_upwards [hmid_t] with M' ⟨hM'h, hM's, hav⟩
      have hreq_opp : p₁.turned.required s.opp := Or.inr (by simp [Profile.turned, hp₁_one])
      have hM'f : Disjoint M'.realTrace s.opp.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s.opp hreq_opp) hx ⟨x, hxr, rfl⟩
      haveI := (bufferedWalks_characterization hk (Wall.valid_flip hurem_v) h73 hM's hM'h hM'f).1
      exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hK_aem, hK_prob, fun S B hS hB => ?_⟩
    have hE_m : MeasurableSet {mv : Curve × Curve | fM mv.1 ∈ S ∧ fV mv.2 ∈ B} :=
      (hfM_m.comp measurable_fst) hS |>.inter ((hfV_m.comp measurable_snd) hB)
    have h1 : K' {q : Curve × Curve | q.1 ∈ S ∧ q.2 ∈ B} = K_U U {mv : Curve × Curve | fM mv.1 ∈ S ∧ fV mv.2 ∈ B} := by
      rw [Measure.map_apply ((hfM_m.comp measurable_fst).prodMk (hfV_m.comp measurable_snd))
        ((measurable_fst hS).inter (measurable_snd hB))]
      rfl
    rw [h1, Measure.compProd_apply hE_m]
    have h2 : ∫⁻ M, K₂ (M, U) (Prod.mk M ⁻¹' {mv | fM mv.1 ∈ S ∧ fV mv.2 ∈ B}) ∂κ_M U =
        ∫⁻ M in fM ⁻¹' S, (bufferedWalks k s.opp u_rem.flip (fM M)).map Prod.fst B ∂κ_M U := by
      rw [← lintegral_indicator (hfM_m hS)]
      refine lintegral_congr_ae ?_
      filter_upwards [hM_good_KU] with M ⟨-, hM's, hM'h, hM'f⟩
      by_cases hMS : fM M ∈ S
      · rw [indicator_of_mem hMS]
        have hsec : Prod.mk M ⁻¹' {mv : Curve × Curve | fM mv.1 ∈ S ∧ fV mv.2 ∈ B} = fV ⁻¹' B := by
          ext V; simp [hMS]
        rw [hsec, ← Measure.map_apply hfV_m hB, (hK2_push M hM's hM'h hM'f).1]
      · rw [indicator_of_notMem hMS]
        have hemp : Prod.mk M ⁻¹' {mv : Curve × Curve | fM mv.1 ∈ S ∧ fV mv.2 ∈ B} = ∅ := by
          ext V; simp [hMS]
        rw [hemp, measure_empty]
    rw [h2]
    have hK_aem_K : AEMeasurable (fun M' => (bufferedWalks k s.opp u_rem.flip M').map Prod.fst B) (K'.map Prod.fst) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK_aem
    have hK'_fst_eq : K'.map Prod.fst = (κ_M U).map fM := by
      rw [Measure.map_map measurable_fst ((hfM_m.comp measurable_fst).prodMk (hfV_m.comp measurable_snd))]
      change (K_U U).map (fM ∘ Prod.fst) = _
      rw [← Measure.map_map hfM_m measurable_fst, hKU_fst, hκU]
    rw [← setLIntegral_map_aem hS (hK'_fst_eq ▸ hK_aem_K) hfM_m.aemeasurable, ← hK'_fst_eq,
      setLIntegral_map_aem hS hK_aem_K measurable_fst.aemeasurable]
    rfl
  -- Property 3: `∀ᵐ mv ∂K_U U, inv + safe`!
  have hinv_ae : ∀ᵐ mv ∂K_U U,
      pocketTransport s U (revEx (fM mv.1)) = mv.1 ∧
      downTransport s U (fV mv.2) = mv.2 ∧
      mv.2.Simple ∧ halfChord mv.2.rev ∧ Disjoint mv.2.rev.realTrace s.opp.ray := by
    have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
      (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
        ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
    have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace s.opp.ray} := by
      have he : {c : Curve | Disjoint c.realTrace s.opp.ray} = {c | Disjoint c.trace s.opp.physicalRay} := by
        ext c; simp only [mem_setOf_eq, Set.disjoint_left]
        exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
      rw [he]; exact measurableSet_disjoint_ray s.opp
    have hdt_m : Measurable (downTransport s U) := (measurable_downTransport s).comp (measurable_const.prodMk measurable_id)
    let E_good : Set (Curve × Curve) :=
      {mv | pocketTransport s U (revEx (fM mv.1)) = mv.1 ∧
        downTransport s U (fV mv.2) = mv.2 ∧
        mv.2.Simple ∧ halfChord mv.2.rev ∧ Disjoint mv.2.rev.realTrace s.opp.ray}
    have hE_m : MeasurableSet E_good :=
      ((measurableSet_eq_fun ((measurable_pocketTransport s).comp (measurable_const.prodMk (measurable_revEx.comp hfM_m)))
          measurable_id).preimage measurable_fst).inter
        (((measurableSet_eq_fun (hdt_m.comp hfV_m) measurable_id).inter
          (N4_5I.measurableSet_simple.inter ((hm_hc.inter hm_disj).preimage N17_2Rev.continuous_rev.measurable))).preimage measurable_snd)
    rw [ae_iff, Measure.compProd_apply hE_m.compl]
    have h0 : ∀ᵐ M ∂κ_M U, K₂ (M, U) (Prod.mk M ⁻¹' E_goodᶜ) = 0 := by
      filter_upwards [hM_good_KU] with M ⟨hM_inv, hM's, hM'h, hM'f⟩
      rw [← ae_iff]
      filter_upwards [(hK2_push M hM's hM'h hM'f).2] with V ⟨hV_inv, hVs, hVrh, hVrf⟩
      exact ⟨hM_inv, hV_inv, hVs, hVrh, hVrf⟩
    have hm_sec : Measurable (fun M : Curve => K₂ (M, U) (Prod.mk M ⁻¹' E_goodᶜ)) := by
      have hB' : MeasurableSet {q : Curve × Curve | q ∈ E_goodᶜ} := hE_m.compl
      have heq' : (fun M : Curve => K₂ (M, U) (Prod.mk M ⁻¹' E_goodᶜ)) =
          fun M => ∫⁻ V, E_goodᶜ.indicator 1 (M, V) ∂(K₂.comap (fun M => (M, U)) (measurable_id.prodMk measurable_const)) M :=
        funext fun M => by
          have h1 : (fun V => E_goodᶜ.indicator (1 : Curve × Curve → ℝ≥0∞) (M, V)) = (Prod.mk M ⁻¹' E_goodᶜ).indicator 1 := by
            funext V; by_cases hm : (M, V) ∈ E_goodᶜ <;> simp [hm]
          rw [h1, lintegral_indicator_one (measurable_prodMk_left hE_m.compl)]; rfl
      rw [heq']
      exact (measurable_const.indicator hB').lintegral_kernel_prod_right
    exact (lintegral_eq_zero_iff' hm_sec.aemeasurable).2 h0
  exact ⟨hK'_prob, hK'_fst, hK'_given, hinv_ae⟩

end IGBlueprint.Lib.N7_4

