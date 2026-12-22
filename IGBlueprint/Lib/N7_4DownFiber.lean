import IGBlueprint.Lib.N7_4SideKernel
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# Node 7.4: exchange of the downward walk for a profile with one wall

From the exact statements `N7_2At k` and `N7_3At k`:

* free chords and their images under the charts of free pockets;
* `given_compProd_swap`: if `(U, V) | M` is `K₁ M ⊗ₘ K₂ (M, ·)` and `M | U` is `K_M U`, then
  `(M, V) | U` is `K_M U ⊗ₘ K₂ (·, U)`;
* `upWalk_push_stripChart_eq`: the upward walk law is carried by a strip chart that matches the
  incident pockets up to a dilation;
* `down_fiber_oneWall_of_n7_2_n7_3`: the downward fibre of the exchange interface for one wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Free chords under charts -/

theorem trace_map_subset {f : SphereMap} (hfc : ContinuousOn f (closure half))
    (hfm : MapsTo f (closure half) (closure half)) {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map f).trace ⊆ closure half := by
  rw [N4_1.trace_map_compact isClosed_closure.isCompact hc hfc]
  rintro _ ⟨x, hx, rfl⟩; exact hfm (hc hx)

theorem disjoint_map_of_bank {s s' : Side} {f : SphereMap} (hfc : ContinuousOn f (closure half))
    (hfi : InjOn f (closure half)) {c : Curve} (hct : c.trace ⊆ closure half)
    (hbank : f '' s.physicalRay = s'.physicalRay) (hfree : Disjoint c.realTrace s.ray) :
    Disjoint (c.map f).realTrace s'.ray := by
  refine disjoint_left.2 fun x hx hxr => ?_
  have hx' : realPt x ∈ (c.map f).trace := hx
  rw [N4_1.trace_map_compact isClosed_closure.isCompact hct hfc] at hx'
  obtain ⟨y, hy, hyx⟩ := hx'
  have hz : realPt x ∈ f '' s.physicalRay := by rw [hbank]; exact ⟨x, hxr, rfl⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, hrx⟩ := hz
  have hyr : y = realPt r := hfi (hct hy) (N9_8.realPt_mem_closure_half r) (hyx.trans hrx.symm)
  rw [hyr] at hy
  exact disjoint_left.1 hfree (show r ∈ c.realTrace from hy) hr

theorem freeChord_map {s s' : Side} {f : SphereMap} (hfc : ContinuousOn f (closure half))
    (hfi : InjOn f (closure half)) (hfm : MapsTo f (closure half) (closure half))
    (h0 : f (pt 0) = pt 0) (h1 : f pole = pole) (hbank : f '' s.physicalRay = s'.physicalRay)
    {c : Curve} (hc : FreeChord s c) : FreeChord s' (c.map f) := by
  obtain ⟨hcs, hch, hcf⟩ := hc
  obtain ⟨hs, hst, hfn, -⟩ :=
    map_ends_and_openTrace isClosed_closure.isCompact hch.2.2 hfc hfi hcs
  exact ⟨hs, ⟨hst.trans ((congrArg f hch.1).trans h0), hfn.trans ((congrArg f hch.2.1).trans h1),
    trace_map_subset hfc hfm hch.2.2⟩, disjoint_map_of_bank hfc hfi hch.2.2 hbank hcf⟩

theorem freeChord_revEx {s : Side} {c : Curve} (hc : FreeChord s c) :
    FreeChord s.opp (revEx c) := by
  obtain ⟨hcs, hch, hcf⟩ := hc
  have htr : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hch.2.2
  have hec : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  obtain ⟨hs, hst, hfn, -⟩ :=
    map_ends_and_openTrace isClosed_closure.isCompact htr hec exchange_injOn (simple_rev_curve hcs)
  refine ⟨hs, ⟨hst.trans ?_, hfn.trans ?_, trace_map_exchange htr⟩,
    disjoint_map_of_bank (s := s) hec exchange_injOn htr (exchange_physicalRay s) ?_⟩
  · rw [start_rev_curve, hch.2.1, exchange_pole]
  · rw [finish_rev_curve, hch.1, exchange_pt_zero]
  · refine disjoint_left.2 fun x hx hxr => disjoint_left.1 hcf ?_ hxr
    have hx' : realPt x ∈ c.rev.trace := hx
    rw [N14_1.trace_rev_eq] at hx'
    exact hx'

theorem freeChord_of_middle {p : Profile} {s : Side} {c : Curve} (h : p.isMiddle c)
    (hs : p.required s) : FreeChord s c :=
  ⟨h.2.1, h.1, disjoint_left.2 fun x hx hxr => disjoint_left.1 (h.2.2.2 s hs) hx ⟨x, hxr, rfl⟩⟩

section Pocket
variable {s : Side} {U : Curve}

theorem incident_dom_subset (hU : FreeChord s U) :
    onSphere (incident U s.sign).dom ⊆ half := by
  obtain ⟨-, hq, -⟩ := incident_side_of_free hU.1 hU.2.1 hU.2.2
  rintro _ ⟨w, hw, rfl⟩
  exact N17_2Chart.mem_half.2 (N9_8.dom_subset hq hw).1

theorem mapsTo_incident_free (hU : FreeChord s U) :
    MapsTo (incident U s.sign).chart (closure half) (closure half) := by
  obtain ⟨-, hq, -⟩ := incident_side_of_free hU.1 hU.2.1 hU.2.2
  intro z hz
  have h1 := mem_image_of_mem (incident U s.sign).chart hz
  rw [N6_6Branch.closed_image hq] at h1
  exact closure_mono (incident_dom_subset hU) h1

theorem freeChord_pocket (hU : FreeChord s U) {c : Curve} (hc : FreeChord s c) :
    FreeChord s (c.map (incident U s.sign).chart) :=
  freeChord_map (continuousOn_incident_free hU.1 hU.2.1 hU.2.2)
    (incident_stripChart_free hU.1 hU.2.1 hU.2.2).2 (mapsTo_incident_free hU)
    (incident_chart_zero hU.1 hU.2.1 hU.2.2) (incident_chart_pole hU.1 hU.2.1 hU.2.2)
    (incident_image_base hU.1 hU.2.1 hU.2.2) hc

/-- Reading a chord drawn in the pocket of `U` gives the chord back. -/
theorem pocketPullback_map (hU : FreeChord s.opp U) {c : Curve} (hcs : c.Simple)
    (hch : halfChord c) : pocketPullback s U (c.map (incident U s.opp.sign).chart) = c := by
  have hspec := (incident_side_of_free hU.1 hU.2.1 hU.2.2).1
  have hqc := continuousOn_incident_free hU.1 hU.2.1 hU.2.2
  have hs := (map_ends_and_openTrace isClosed_closure.isCompact hch.2.2 hqc
    (incident_stripChart_free hU.1 hU.2.1 hU.2.2).2 hcs).1
  have him : (incident U s.opp.sign).chart '' c.trace ⊆
      (c.map (incident U s.opp.sign).chart).trace := by
    rw [N4_1.trace_map_compact isClosed_closure.isCompact hch.2.2 hqc]
  unfold pocketPullback
  cases s with
  | left => exact readRight_eq hspec hs ⟨hcs, hch, him⟩
  | right => exact N3_2.readLeft_eq hspec hs ⟨hcs, hch, him⟩

/-- Transporting a free chord into the pocket of `U` from the far end, and reading it back. -/
theorem downTransport_good (hU : FreeChord s.opp U) {V' : Curve} (hV' : FreeChord s V') :
    downPullbackEx s U (downTransport s U V') = V' ∧ (downTransport s U V').Simple ∧
      FreeChord s.opp (downTransport s U V').rev := by
  have hY := freeChord_revEx hV'
  have he : (downTransport s U V').rev = (revEx V').map (incident U s.opp.sign).chart := by
    unfold downTransport
    rw [rev_rev_curve, pocketTransport_eq hU.1 hU.2.1 hU.2.2 hY.2.1]
  have hf : FreeChord s.opp (downTransport s U V').rev := by
    rw [he]; exact freeChord_pocket hU hY
  refine ⟨?_, ?_, hf⟩
  · unfold downPullbackEx
    rw [he, pocketPullback_map hU hY.1 hY.2.1, revEx_invol hV'.2.1.2.2]
  · have h := simple_rev_curve hf.1
    rwa [rev_rev_curve] at h

end Pocket

/-! ### 2. Conditional laws of composed kernels -/

theorem given_of_compProd {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {κ : Kernel X Y} [IsMarkovKernel κ] :
    Given (μ ⊗ₘ κ) Prod.fst Prod.snd (fun x => κ x) := by
  have hf : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, κ.measurable.aemeasurable,
    Filter.Eventually.of_forall fun x => inferInstance, fun A B hA hB => ?_⟩
  calc (μ ⊗ₘ κ) {ω | ω.1 ∈ A ∧ ω.2 ∈ B}
      = ∫⁻ a in A, κ a B ∂μ := Measure.compProd_apply_prod hA hB
    _ = ∫⁻ a in A, κ a B ∂((μ ⊗ₘ κ).map Prod.fst) := by rw [hf]
    _ = ∫⁻ ω in Prod.fst ⁻¹' A, κ ω.1 B ∂(μ ⊗ₘ κ) :=
      setLIntegral_map_aem hA (κ.measurable_coe hB).aemeasurable measurable_fst.aemeasurable

theorem measurable_compProd_sectL {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel β α) [IsMarkovKernel κ] (K₂ : Kernel (α × β) γ)
    [IsMarkovKernel K₂] : Measurable fun y => (κ y) ⊗ₘ (K₂.sectL y) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hB' : MeasurableSet {q : (β × α) × γ | (q.1.2, q.2) ∈ B} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hB
  have hin : Measurable fun yx : β × α => (K₂.comap Prod.swap measurable_swap) yx
      (Prod.mk yx ⁻¹' {q : (β × α) × γ | (q.1.2, q.2) ∈ B}) :=
    Kernel.measurable_kernel_prodMk_left hB'
  have heq : (fun y => ((κ y) ⊗ₘ (K₂.sectL y)) B) = fun y =>
      ∫⁻ x, (K₂.comap Prod.swap measurable_swap) (y, x)
        (Prod.mk (y, x) ⁻¹' {q : (β × α) × γ | (q.1.2, q.2) ∈ B}) ∂κ y :=
    funext fun y => Measure.compProd_apply hB
  rw [heq]
  exact hin.lintegral_kernel_prod_right'

/-- If `(U, V) | M` is `K₁ M ⊗ₘ K₂ (M, ·)` and `M | U` is `K_M U`, then `(M, V) | U` is
`κ_M U ⊗ₘ K₂ (·, U)` for a Markov version `κ_M` of `K_M`. -/
theorem given_compProd_swap {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Nonempty α] [Nonempty β] [Nonempty γ]
    {J : Measure (α × (β × γ))} [IsProbabilityMeasure J]
    {K₁ : Kernel α β} [IsMarkovKernel K₁] {K₂ : Kernel (α × β) γ} [IsMarkovKernel K₂]
    {K_M : β → Measure α}
    (hG_fwd : Given J Prod.fst Prod.snd (fun x => (K₁ x) ⊗ₘ (K₂.sectR x)))
    (hG_rev : Given J (Prod.fst ∘ Prod.snd) Prod.fst K_M) :
    ∃ κ_M : Kernel β α, IsMarkovKernel κ_M ∧
      (∀ᵐ y ∂J.map (Prod.fst ∘ Prod.snd), κ_M y = K_M y) ∧
      Given J (Prod.fst ∘ Prod.snd) (fun z => (z.1, z.2.2))
        (fun y => (κ_M y) ⊗ₘ (K₂.sectL y)) := by
  obtain ⟨κ_M, hκM, hκae, hpair_M⟩ := N1_1.map_pair_eq_compProd hG_rev
  haveI := hκM
  have hUm : Measurable (Prod.fst ∘ Prod.snd : α × (β × γ) → β) := measurable_fst.comp measurable_snd
  have hKm := measurable_compProd_sectL κ_M K₂
  haveI : IsProbabilityMeasure (J.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (J.map (Prod.fst ∘ Prod.snd)) :=
    (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).2 inferInstance
  -- the law of `(M, U)`, computed both ways
  have hMU : (J.map Prod.fst) ⊗ₘ K₁ =
      ((J.map (Prod.fst ∘ Prod.snd)) ⊗ₘ κ_M).map Prod.swap := by
    have h1 := given_transport hG_fwd (Ψ := fun q : α × (β × γ) => q.2.1)
      (measurable_fst.comp measurable_snd) (g := id) measurable_id (L := fun x => K₁ x)
      K₁.measurable (fun x => inferInstance)
      (Filter.Eventually.of_forall fun z => Measure.fst_compProd (K₁ z.1) (K₂.sectR z.1))
    obtain ⟨κ₁, hκ₁M, hκ₁, hpair₁⟩ := N1_1.map_pair_eq_compProd h1
    have h2 : J.map (fun z : α × (β × γ) => (z.1, z.2.1)) = (J.map Prod.fst) ⊗ₘ K₁ :=
      hpair₁.trans (Measure.compProd_congr hκ₁)
    rw [← h2, ← hpair_M, Measure.map_map measurable_swap (hUm.prodMk measurable_fst)]
    rfl
  refine ⟨κ_M, hκM, hκae, hUm.aemeasurable,
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable, hKm.aemeasurable,
    Filter.Eventually.of_forall fun y => inferInstance, fun A B hA hB => ?_⟩
  obtain ⟨κ_f, hκfM, hκfae, hpair_f⟩ := N1_1.map_pair_eq_compProd hG_fwd
  haveI := hκfM
  have hE : MeasurableSet {q : α × (β × γ) | q.2.1 ∈ A ∧ (q.1, q.2.2) ∈ B} :=
    ((measurable_fst.comp measurable_snd) hA).inter
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hB)
  have hE' : MeasurableSet {q : (α × β) × γ | q.1.2 ∈ A ∧ (q.1.1, q.2) ∈ B} :=
    ((measurable_snd.comp measurable_fst) hA).inter
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hB)
  let f : α × β → ℝ≥0∞ := fun xy =>
    K₂ xy (Prod.mk xy ⁻¹' {q : (α × β) × γ | q.1.2 ∈ A ∧ (q.1.1, q.2) ∈ B})
  have hf : Measurable f := Kernel.measurable_kernel_prodMk_left hE'
  have hid : J.map (fun z : α × (β × γ) => (z.1, z.2)) = J := Measure.map_id
  rw [hid] at hpair_f
  have hL : J {z : α × (β × γ) | z.2.1 ∈ A ∧ (z.1, z.2.2) ∈ B} =
      ∫⁻ x, ∫⁻ y, f (x, y) ∂K₁ x ∂J.map Prod.fst := by
    conv_lhs => rw [hpair_f]
    rw [Measure.compProd_apply hE]
    refine lintegral_congr_ae ?_
    filter_upwards [hκfae] with x hx
    rw [hx]
    exact Measure.compProd_apply (measurable_prodMk_left hE)
  have hR : ∫⁻ z in (Prod.fst ∘ Prod.snd) ⁻¹' A, ((κ_M (z.2.1)) ⊗ₘ (K₂.sectL z.2.1)) B ∂J =
      ∫⁻ y in A, ((κ_M y) ⊗ₘ (K₂.sectL y)) B ∂J.map (Prod.fst ∘ Prod.snd) :=
    (setLIntegral_map_aem hA ((Measure.measurable_coe hB).comp hKm).aemeasurable
      hUm.aemeasurable).symm
  show J {z : α × (β × γ) | z.2.1 ∈ A ∧ (z.1, z.2.2) ∈ B} =
    ∫⁻ z in (Prod.fst ∘ Prod.snd) ⁻¹' A, ((κ_M (z.2.1)) ⊗ₘ (K₂.sectL z.2.1)) B ∂J
  rw [hL, hR, ← Measure.lintegral_compProd hf, hMU, lintegral_map hf measurable_swap,
    Measure.lintegral_compProd (f := fun q : β × α => f q.swap) (hf.comp measurable_swap),
    ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy, Measure.compProd_apply hB]
    refine lintegral_congr fun x => ?_
    show K₂ (x, y) {z : γ | y ∈ A ∧ (x, z) ∈ B} = K₂ (x, y) {z : γ | (x, z) ∈ B}
    congr 1
    ext z
    exact and_iff_right hy
  · rw [indicator_of_notMem hy]
    have h0 : ∀ x : α, f (x, y) = 0 := fun x => by
      show K₂ (x, y) {z : γ | y ∈ A ∧ (x, z) ∈ B} = 0
      have : {z : γ | y ∈ A ∧ (x, z) ∈ B} = ∅ := by
        ext z; exact iff_of_false (fun h => hy h.1) (notMem_empty z)
      rw [this, measure_empty]
    show ∫⁻ x, f (x, y) ∂κ_M y = 0
    simp only [h0, lintegral_zero]

/-! ### 3. Strip charts that match incident pockets -/

/-- General version of `isBetween_push_pocket` for any `StripChart f D (pt 0) pole`. -/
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
  refine ⟨by rw [hL_st', hL_fn']; exact hcomp, hR_st'.trans hL_st'.symm,
    hR_fn'.trans hL_fn'.symm, ?_, ?_⟩
  · unfold bank; rw [Set.image_comp]
    change f '' bank g .left = (L'.map f).openTrace
    rw [hg.2.2.2.1, hL_op]
  · unfold bank; rw [Set.image_comp]
    change f '' bank g .right = (R'.map f).openTrace
    rw [hg.2.2.2.2, hR_op]

/-- A strip chart onto a subdomain of the half-plane that keeps the ray of side `s` carries the
`s`-incident pocket of `M₁` to that of `M₁.map f`, up to a dilation. -/
theorem stripChart_incident_push_dil {s : Side} {D : Region} {f : SphereMap} {M₁ : Curve}
    (hf_sc : StripChart f D (pt 0) pole) (hD_sub : D ⊆ half)
    (hbank_s : bank f s = s.physicalRay)
    (hM₁s : M₁.Simple) (hM₁h : halfChord M₁) (hM₁free : Disjoint M₁.realTrace s.ray) :
    let M := M₁.map f
    M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray ∧
    ∃ a : ℝ, 0 < a ∧
      EqOn (f ∘ (incident M₁ s.sign).chart) ((incident M s.sign).chart ∘ dilation a)
        (closure half) := by
  intro M
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfc := hf_sc.1.1.2
  have hfi := hf_sc.2
  have hfm : MapsTo f (closure half) (closure half) := fun z hz =>
    (closure_mono hD_sub) (ChartChoice.chart_mem_closure hf_sc hz)
  obtain ⟨hMs, hMh, hMfree⟩ : FreeChord s M :=
    freeChord_map hfc hfi hfm hf_sc.1.2.1 hf_sc.1.2.2 hbank_s ⟨hM₁s, hM₁h, hM₁free⟩
  refine ⟨hMs, hMh, hMfree, ?_⟩
  have hq1 := (incident_side_of_free hM₁s hM₁h hM₁free).2.1
  have hq1_bank : bank (incident M₁ s.sign).chart s.opp = M₁.openTrace :=
    (incident_side_of_free hM₁s hM₁h hM₁free).2.2.2.2.2.2.2.2
  have hq_bank : bank (incident M s.sign).chart s.opp = M.openTrace :=
    (incident_side_of_free hMs hMh hMfree).2.2.2.2.2.2.2.2
  have hq1_base : bank (incident M₁ s.sign).chart s = s.physicalRay :=
    incident_image_base hM₁s hM₁h hM₁free
  have hq_base : bank (incident M s.sign).chart s = s.physicalRay :=
    incident_image_base hMs hMh hMfree
  have hq1_sc := incident_stripChart_free hM₁s hM₁h hM₁free
  have hq_sc := incident_stripChart_free hMs hMh hMfree
  have hq1_sub : onSphere (incident M₁ s.sign).dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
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
  obtain ⟨-, hst, hfn, hop⟩ := map_ends_and_openTrace hK hal_h.2.2 hfc hfi hal_s
  have hmap_al_op : ((alongRay s).map f).openTrace = (alongRay s).openTrace := by
    rw [hop, alongRay_openTrace]; exact hbank_s
  have hmap_al_st : ((alongRay s).map f).start = pt 0 := by
    rw [hst, alongRay_start, hf_sc.1.2.1]
  have hmap_al_fn : ((alongRay s).map f).finish = pole := by
    rw [hfn, alongRay_finish, hf_sc.1.2.2]
  have hdom_eq : f '' onSphere (incident M₁ s.sign).dom = onSphere (incident M s.sign).dom := by
    cases s with
    | left =>
      have hB1 : IsBetween (alongRay .left) M₁ (onSphere (incident M₁ Side.left.sign).dom)
          (incident M₁ Side.left.sign).chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hq1_sc,
         hM₁h.1.trans (alongRay_start .left).symm, hM₁h.2.1.trans (alongRay_finish .left).symm,
         hq1_base.trans (alongRay_openTrace .left).symm, hq1_bank⟩
      have hB1_push := isBetween_push_stripChart hal_s hal_h hM₁s hM₁h hq1_sub hB1 hf_sc
      have hB1_fin : IsBetween (alongRay .left) M (f '' onSphere (incident M₁ Side.left.sign).dom)
          (f ∘ (incident M₁ Side.left.sign).chart) :=
        ⟨by
          have h := hB1_push.1
          rw [hmap_al_st, hmap_al_fn] at h
          rw [alongRay_start, alongRay_finish]; exact h,
         hMh.1.trans (alongRay_start .left).symm, hMh.2.1.trans (alongRay_finish .left).symm,
         hB1_push.2.2.2.1.trans hmap_al_op, hB1_push.2.2.2.2⟩
      have hB2 : IsBetween (alongRay .left) M (onSphere (incident M Side.left.sign).dom)
          (incident M Side.left.sign).chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hq_sc,
         hMh.1.trans (alongRay_start .left).symm, hMh.2.1.trans (alongRay_finish .left).symm,
         hq_base.trans (alongRay_openTrace .left).symm, hq_bank⟩
      exact isBetween_unique (alongRay_start .left) (alongRay_finish .left) hB2 hB1_fin
    | right =>
      have hB1 : IsBetween M₁ (alongRay .right) (onSphere (incident M₁ Side.right.sign).dom)
          (incident M₁ Side.right.sign).chart :=
        ⟨by rw [hM₁h.1, hM₁h.2.1]; exact hq1_sc,
         (alongRay_start .right).trans hM₁h.1.symm, (alongRay_finish .right).trans hM₁h.2.1.symm,
         hq1_bank, hq1_base.trans (alongRay_openTrace .right).symm⟩
      have hB1_push := isBetween_push_stripChart hM₁s hM₁h hal_s hal_h hq1_sub hB1 hf_sc
      have hB1_fin : IsBetween M (alongRay .right) (f '' onSphere (incident M₁ Side.right.sign).dom)
          (f ∘ (incident M₁ Side.right.sign).chart) :=
        ⟨hB1_push.1, (alongRay_start .right).trans hMh.1.symm,
         (alongRay_finish .right).trans hMh.2.1.symm, hB1_push.2.2.2.1,
         hB1_push.2.2.2.2.trans hmap_al_op⟩
      have hB2 : IsBetween M (alongRay .right) (onSphere (incident M Side.right.sign).dom)
          (incident M Side.right.sign).chart :=
        ⟨by rw [hMh.1, hMh.2.1]; exact hq_sc,
         (alongRay_start .right).trans hMh.1.symm, (alongRay_finish .right).trans hMh.2.1.symm,
         hq_bank, hq_base.trans (alongRay_openTrace .right).symm⟩
      exact isBetween_unique hMh.1 hMh.2.1 hB2 hB1_fin
  have hcomp_sc : StripChart (f ∘ (incident M₁ s.sign).chart) (onSphere (incident M s.sign).dom)
      (pt 0) pole := by
    rw [← hdom_eq]
    have h := N17_2Comp.stripChart_comp (ChartChoice.pole_not_mem hf_sc) hf_sc hq1_sc hq1_sub
    simpa [hf_sc.1.2.1, hf_sc.1.2.2] using h
  exact N17_2Chart.stripChart_unique (ChartChoice.pole_not_mem hq_sc) hcomp_sc hq_sc

set_option maxHeartbeats 1000000 in
/-- The law of the upward walk is carried by a strip chart `f` which matches the incident pockets
up to `dilation a` and the walls up to `dil a⁻¹`. -/
theorem upWalk_push_stripChart_eq {k a : ℝ} {s : Side} {u u₁ : Wall} {M₁ : Curve} {D : Region}
    {f : SphereMap}
    (hk : ordinary k) (hu : u.valid) (hu₁ : u₁.valid) (ha : 0 < a) (h73 : N7_3At k)
    (hf_sc : StripChart f D (pt 0) pole)
    (hM₁s : M₁.Simple) (hM₁h : halfChord M₁) (hM₁free : Disjoint M₁.realTrace s.ray)
    (hMs : (M₁.map f).Simple) (hMh : halfChord (M₁.map f))
    (hMfree : Disjoint (M₁.map f).realTrace s.ray)
    (hchart_eq : EqOn (f ∘ (incident M₁ s.sign).chart)
      ((incident (M₁.map f) s.sign).chart ∘ dilation a) (closure half))
    (hwall_eq : u₁.inSide (incident M₁ s.sign) =
      (u.inSide (incident (M₁.map f) s.sign)).dil a⁻¹) :
    ((bufferedWalks k s u₁ M₁).map Prod.fst).map (fun c => c.map f) =
      (bufferedWalks k s u (M₁.map f)).map Prod.fst := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hv := inSide_valid_of_free hu hMs hMh hMfree
  have hv₁ := inSide_valid_of_free hu₁ hM₁s hM₁h hM₁free
  obtain ⟨haem, hbuf⟩ := bufferedWalks_eq_map hk hu h73 hMs hMh hMfree
  obtain ⟨haem₁, hbuf₁⟩ := bufferedWalks_eq_map hk hu₁ h73 hM₁s hM₁h hM₁free
  obtain ⟨hsamp, -, hgood, hfresh, -, -⟩ := h73 s _ hv
  obtain ⟨-, -, hgood₁, -, -, -⟩ := h73 s _ hv₁
  obtain ⟨-, harc, -, -⟩ := passes_aemeasurable (s := s) hk hv h73
  obtain ⟨-, harc₁, -, -⟩ := passes_aemeasurable (s := s) hk hv₁ h73
  have hfc := hf_sc.1.1.2
  let fK : C(N42_1ChartRead.K, Sph) :=
    ⟨fun z => f z.1, hfc.comp_continuous continuous_subtype_val fun z => z.2⟩
  have hmf : Measurable fun c : Curve => N42_1RecordOperations.mapCurve fK c :=
    measurable_curry_comp (f := N42_1RecordOperations.mapCurve)
      N42_1RecordOperations.measurable_mapCurve measurable_const measurable_id
  have hF : Measurable fun c : Curve =>
      N42_1RecordOperations.mapCurve fK (N42_1RecordOperations.mapCurve (wallChart s M₁) c) :=
    hmf.comp (measurable_curry_comp (f := N42_1RecordOperations.mapCurve)
      N42_1RecordOperations.measurable_mapCurve measurable_const measurable_id)
  have hfK : ∀ {c : Curve}, c.trace ⊆ closure half →
      N42_1RecordOperations.mapCurve fK c = c.map f := fun hc =>
    N42_1RecordOperations.mapCurve_eq hfc (fun _ => rfl) hc
  have hdc : ContinuousOn (dilation a⁻¹) (closure half) :=
    (N61_1.continuous_dilation (inv_ne_zero ha.ne')).continuousOn
  have hdm : Measurable fun c : Curve => c.map (dilation a⁻¹) :=
    (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation (inv_ne_zero ha.ne'))).measurable
  have hq₁c := continuousOn_incident_free hM₁s hM₁h hM₁free
  have hq₁m := mapsTo_incident_free ⟨hM₁s, hM₁h, hM₁free⟩
  have harcq : AEMeasurable (fun h =>
      (upPass k s (u₁.inSide (incident M₁ s.sign)) h).arc.map (incident M₁ s.sign).chart)
      ((passWord k s (u₁.inSide (incident M₁ s.sign))).field k) :=
    measurable_fst.comp_aemeasurable haem₁
  have h1 : ((bufferedWalks k s u₁ M₁).map Prod.fst).map (fun c => c.map f) =
      (((passWord k s (u₁.inSide (incident M₁ s.sign))).field k).map
        (fun h => (upPass k s (u₁.inSide (incident M₁ s.sign)) h).arc)).map (fun c =>
          N42_1RecordOperations.mapCurve fK
            (N42_1RecordOperations.mapCurve (wallChart s M₁) c)) := by
    have h2 : (bufferedWalks k s u₁ M₁).map Prod.fst =
        ((passWord k s (u₁.inSide (incident M₁ s.sign))).field k).map (fun h =>
          (upPass k s (u₁.inSide (incident M₁ s.sign)) h).arc.map (incident M₁ s.sign).chart) := by
      rw [hbuf₁, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable haem₁]; rfl
    have h3 : ∀ᵐ c ∂(((passWord k s (u₁.inSide (incident M₁ s.sign))).field k).map (fun h =>
        (upPass k s (u₁.inSide (incident M₁ s.sign)) h).arc.map (incident M₁ s.sign).chart)),
        c.trace ⊆ closure half := by
      refine (ae_map_iff harcq (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
      exact hgood₁.mono fun h hg => trace_map_subset hq₁c hq₁m hg.1.2.1.2.2
    rw [h2, Measure.map_congr (h3.mono fun c hc => (hfK hc).symm),
      AEMeasurable.map_map_of_aemeasurable hmf.aemeasurable harcq,
      AEMeasurable.map_map_of_aemeasurable hF.aemeasurable harc₁]
    refine Measure.map_congr ?_
    filter_upwards [hgood₁] with h hg
    exact congrArg (N42_1RecordOperations.mapCurve fK)
      (mapCurve_free hM₁s hM₁h hM₁free hg.1.2.1.2.2).symm
  have hlaw : ((passWord k s (u₁.inSide (incident M₁ s.sign))).field k).map
      (fun h => (upPass k s (u₁.inSide (incident M₁ s.sign)) h).arc) =
      ((passWord k s (u.inSide (incident (M₁.map f) s.sign))).field k).map (fun h =>
        (upPass k s (u.inSide (incident (M₁.map f) s.sign)) h).arc.map (dilation a⁻¹)) := by
    rw [hwall_eq]
    exact upPass_arc_dil_law hk hv (inv_pos.2 ha) hsamp (hgood.mono fun _ h => h.1) hfresh
  have harcd : AEMeasurable (fun h =>
      (upPass k s (u.inSide (incident (M₁.map f) s.sign)) h).arc.map (dilation a⁻¹))
      ((passWord k s (u.inSide (incident (M₁.map f) s.sign))).field k) :=
    hdm.comp_aemeasurable harc
  rw [h1, hlaw, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable harcd,
    hbuf, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable haem]
  refine Measure.map_congr ?_
  filter_upwards [hgood] with h hg
  have hc : (upPass k s (u.inSide (incident (M₁.map f) s.sign)) h).arc.trace ⊆ closure half :=
    hg.1.2.1.2.2
  show N42_1RecordOperations.mapCurve fK (N42_1RecordOperations.mapCurve (wallChart s M₁)
      ((upPass k s (u.inSide (incident (M₁.map f) s.sign)) h).arc.map (dilation a⁻¹))) =
    (upPass k s (u.inSide (incident (M₁.map f) s.sign)) h).arc.map (incident (M₁.map f) s.sign).chart
  have hdil := mapsTo_dilation (inv_pos.2 ha)
  have htr := trace_map_subset hdc hdil hc
  rw [mapCurve_free hM₁s hM₁h hM₁free htr, hfK (trace_map_subset hq₁c hq₁m htr),
    N17_2Chart.map_map hK hK htr hq₁c hq₁m hfc,
    N17_2Chart.map_map hK hK hc hdc hdil (hfc.comp hq₁c hq₁m)]
  refine N17_2Chart.map_congr hc fun z hz => ?_
  refine (hchart_eq (hdil hz)).trans ?_
  have h5 := congrFun (N61_1.dil_inv_comp (inv_ne_zero ha.ne')) z
  rw [inv_inv] at h5
  exact congrArg (incident (M₁.map f) s.sign).chart h5

/-! ### 4. The downward fibre for one wall -/

theorem bufferedWalks_upProps {k : ℝ} {s : Side} {u : Wall} {M : Curve} (hk : ordinary k)
    (hu : u.valid) (h73 : N7_3At k) (hM : FreeChord s M) :
    ∀ᵐ W ∂bufferedWalks k s u M, UpProps s u W.1 :=
  (bufferedWalks_characterization hk hu h73 hM.1 hM.2.1 hM.2.2).2.2.1.mono
    fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2.2⟩

/-- The coded downward law, read back in the half-plane, is an upward walk on the other side. -/
theorem downWalk_push {k : ℝ} {s : Side} {u : Wall} {U M : Curve} (hk : ordinary k)
    (h73 : N7_3At k) (hUp : UpProps s u U)
    (hN : FreeChord s.opp (revEx (pocketPullback s U M))) :
    (downWalkCode k hk.1 s u M U).map (fun V => downPullbackEx s U V) =
      (bufferedWalks k s.opp (physRemaining s u U).flip
        (revEx (pocketPullback s U M))).map Prod.fst ∧
    ∀ᵐ V ∂downWalkCode k hk.1 s u M U,
      downTransport s U (downPullbackEx s U V) = V ∧ V.Simple ∧ FreeChord s.opp V.rev := by
  have hw : (physRemaining s u U).flip.valid := Wall.valid_flip hUp.2.1.1
  have hsopp : s.opp.opp = s := by cases s <;> rfl
  have hD : downWalkCode k hk.1 s u M U = ((bufferedWalks k s.opp (physRemaining s u U).flip
      (revEx (pocketPullback s U M))).map Prod.fst).map (fun V' => downTransport s U V') := by
    unfold downWalkCode
    rw [remCode_eq_physRemaining hUp.1.1 hUp.1.2.1 hUp.1.2.2 hUp.2.1, flipCode_eq hUp.2.1.1,
      upWalkCode_eq hk hw h73 hN.1 hN.2.1 hN.2.2]
  have hV' : ∀ᵐ V' ∂(bufferedWalks k s.opp (physRemaining s u U).flip
      (revEx (pocketPullback s U M))).map Prod.fst, FreeChord s V' := by
    refine (ae_map_iff measurable_fst.aemeasurable (measurableSet_freeChord s)).2 ?_
    filter_upwards [bufferedWalks_upProps hk hw h73 hN] with W hW
    have h := hW.1
    rwa [hsopp] at h
  have hdt : Measurable fun V' : Curve => downTransport s U V' :=
    measurable_curry_comp (f := downTransport s) (measurable_downTransport s)
      measurable_const measurable_id
  have hdp : Measurable fun V : Curve => downPullbackEx s U V :=
    measurable_curry_comp (f := downPullbackEx s) (measurable_downPullbackEx s)
      measurable_const measurable_id
  rw [hD]
  constructor
  · rw [Measure.map_map hdp hdt]
    exact (Measure.map_congr (hV'.mono fun V' h => (downTransport_good hUp.1 h).1)).trans
      Measure.map_id
  · have hset : MeasurableSet {V : Curve | downTransport s U (downPullbackEx s U V) = V ∧
        V.Simple ∧ FreeChord s.opp V.rev} :=
      (measurableSet_eq_fun (hdt.comp hdp) measurable_id).inter
        (N4_5I.measurableSet_simple.inter
          (N17_2Rev.continuous_rev.measurable (measurableSet_freeChord s.opp)))
    refine (ae_map_iff hdt.aemeasurable hset).2 (hV'.mono fun V' h => ?_)
    obtain ⟨h1, h2, h3⟩ := downTransport_good hUp.1 h
    exact ⟨congrArg (fun W => downTransport s U W) h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
/-- The downward fibre over one good upward walk `U`. -/
theorem down_fiber_at {k : ℝ} {p : Profile} {s : Side} {U : Curve}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = some s)
    (h72 : N7_2At k) (h73 : N7_3At k) (hUp : UpProps s (p.wall s) U)
    {κD : Kernel Curve Curve} [IsMarkovKernel κD]
    (hκD : ∀ M, κD M = downWalkCode k hk.1 s (p.wall s) M U) {ν : Measure Curve}
    (hν : ν = inChart (incident U s.opp.sign).chart
      ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).ordinaryLaw k)) :
    let p₁ := p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)
    let fM : Curve → Curve := fun M => revEx (pocketPullback s U M)
    let fV : Curve → Curve := fun V => downPullbackEx s U V
    let K' := (ν ⊗ₘ κD).map (fun mv => (fM mv.1, fV mv.2))
    IsProbabilityMeasure K' ∧
    K'.map Prod.fst = p₁.turned.ordinaryLaw k ∧
    Given K' Prod.fst Prod.snd
      (fun M' => (bufferedWalks k s.opp (physRemaining s (p.wall s) U).flip M').map Prod.fst) ∧
    ∀ᵐ mv ∂(ν ⊗ₘ κD), pocketTransport s U (revEx (fM mv.1)) = mv.1 ∧
      downTransport s U (fV mv.2) = mv.2 ∧ mv.2.Simple ∧ FreeChord s.opp mv.2.rev := by
  intro p₁ fM fV K'
  have hreq : p.required s := Or.inr hone
  have hue : (p.wall s).endsOK := he s hreq
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  have hU : FreeChord s.opp U := hUp.1
  have hw : (physRemaining s (p.wall s) U).valid := hUp.2.1.1
  have hwf := Wall.valid_flip hw
  obtain ⟨-, hq, hqside, -⟩ := incident_side_of_free hU.1 hU.2.1 hU.2.2
  have hp₁v : p₁.valid := Profile.afterUp_valid hp hw hU.1 hU.2.1 hU.2.2 hq hqside
  have hp₁e : p₁.endsOK := Profile.afterUp_endsOK hp he
    ⟨(hUp.2.2.1 hue).ge, (hUp.2.2.2.1 hue).ge⟩ hU.1 hU.2.1 hU.2.2 hq hqside
  have hp₁r : p₁.required s := hreq
  have hnp : ∀ s', p₁.required s' → ∀ x : ℝ, 0 ≤ x → (p₁.wall s').val x ≤ 0 := by
    intro s' hs' x hx
    have hss : s' = s := by
      rcases hs' with h | h
      · exact absurd (hone.symm.trans h) (Option.some_ne_none s)
      · exact Option.some.inj (h.symm.trans hone)
    rw [hss]
    show ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).wall s).val x ≤ 0
    rw [Profile.afterUp_wall_self]
    exact hUp.2.2.2.2.1 x hx
  have hp₁te : p₁.turned.endsOK := (Profile.turned_endsOK_of_nonpos hp₁v hp₁e hnp).1
  obtain ⟨-, -, -, hprob₁, hmid₁⟩ := ordinaryLaw_of_n7_2 hp₁e (h72 p₁ hp₁v)
  have hc₁ : ∀ᵐ c ∂p₁.ordinaryLaw k, FreeChord s c :=
    hmid₁.mono fun c hc => freeChord_of_middle hc hp₁r
  have hqm : AEMeasurable (fun c : Curve => c.map (incident U s.opp.sign).chart)
      (p₁.ordinaryLaw k) :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact
      (continuousOn_incident_free hU.1 hU.2.1 hU.2.2) (hc₁.mono fun _ hc => hc.2.1.2.2)
  have hν' : ν = (p₁.ordinaryLaw k).map (fun c : Curve => c.map (incident U s.opp.sign).chart) := hν
  haveI := hprob₁
  haveI : IsProbabilityMeasure ν := by
    rw [hν']; exact (Measure.isProbabilityMeasure_map_iff hqm).2 hprob₁
  have hfM : Measurable fM :=
    measurable_revEx.comp (measurable_curry_comp (f := pocketPullback s)
      (measurable_pocketPullback s) measurable_const measurable_id)
  have hfV : Measurable fV :=
    measurable_curry_comp (f := downPullbackEx s) (measurable_downPullbackEx s)
      measurable_const measurable_id
  have hpt : Measurable fun M : Curve => pocketTransport s U (revEx (fM M)) :=
    measurable_curry_comp (f := pocketTransport s) (measurable_pocketTransport s)
      measurable_const (measurable_revEx.comp hfM)
  have hdt : Measurable fun V : Curve => downTransport s U (fV V) :=
    measurable_curry_comp (f := downTransport s) (measurable_downTransport s)
      measurable_const hfV
  have hpair : Measurable fun mv : Curve × Curve => (fM mv.1, fV mv.2) :=
    (hfM.comp measurable_fst).prodMk (hfV.comp measurable_snd)
  have hpb : ∀ c, FreeChord s c → fM (c.map (incident U s.opp.sign).chart) = revEx c :=
    fun c hc => congrArg revEx (pocketPullback_map hU hc.1 hc.2.1)
  have hMgood : ∀ᵐ M ∂ν, FreeChord s.opp (fM M) ∧ pocketTransport s U (revEx (fM M)) = M := by
    have hset : MeasurableSet {M : Curve | FreeChord s.opp (fM M) ∧
        pocketTransport s U (revEx (fM M)) = M} :=
      (hfM (measurableSet_freeChord s.opp)).inter
        (measurableSet_eq_fun hpt measurable_id)
    rw [hν']
    refine (ae_map_iff hqm hset).2 (hc₁.mono fun c hc => ?_)
    rw [hpb c hc, revEx_invol hc.2.1.2.2, pocketTransport_eq hU.1 hU.2.1 hU.2.2 hc.2.1]
    exact ⟨freeChord_revEx hc, rfl⟩
  have hfst : (ν ⊗ₘ κD).map Prod.fst = ν := Measure.fst_compProd ν κD
  have hK'ν : K'.map Prod.fst = ν.map fM := by
    have h1 : K'.map Prod.fst = (ν ⊗ₘ κD).map (fM ∘ Prod.fst) :=
      Measure.map_map measurable_fst hpair
    rw [h1, ← Measure.map_map hfM measurable_fst, hfst]
  have hdown : ∀ᵐ M ∂ν, (κD M).map fV = (bufferedWalks k s.opp
        (physRemaining s (p.wall s) U).flip (fM M)).map Prod.fst ∧
      ∀ᵐ V ∂κD M, downTransport s U (fV V) = V ∧ V.Simple ∧ FreeChord s.opp V.rev := by
    filter_upwards [hMgood] with M hM
    rw [hκD M]
    exact downWalk_push hk h73 hUp hM.1
  have hLm : Measurable fun M' : Curve =>
      upWalkCode k hk.1 s.opp ((physRemaining s (p.wall s) U).flip, M') :=
    (measurable_upWalkCode hk.1 s.opp hsamp).comp measurable_prodMk_left
  refine ⟨(Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [hK'ν, hν', AEMeasurable.map_map_of_aemeasurable hfM.aemeasurable hqm]
    refine (Measure.map_congr (hc₁.mono fun c hc => hpb c hc)).trans ?_
    rw [map_revEx_eq_reverseLaw]
    exact reverseLaw_ordinaryLaw_eq_turned hp₁e hp₁te (h72 p₁ hp₁v)
      (h72 p₁.turned (Profile.turned_valid hp₁v))
  · have h1 : Given (ν ⊗ₘ κD) Prod.fst Prod.snd (fun M => κD M) := given_of_compProd
    have h3 : ∀ᵐ x ∂(ν ⊗ₘ κD), (κD x.1).map fV = upWalkCode k hk.1 s.opp
        ((physRemaining s (p.wall s) U).flip, fM x.1) := by
      refine ae_of_ae_map (p := fun M => (κD M).map fV = upWalkCode k hk.1 s.opp
        ((physRemaining s (p.wall s) U).flip, fM M)) measurable_fst.aemeasurable ?_
      rw [hfst]
      filter_upwards [hdown, hMgood] with M hM hM'
      rw [hM.1, upWalkCode_eq hk hwf h73 hM'.1.1 hM'.1.2.1 hM'.1.2.2]
    have h2 := given_transport h1 (Ψ := fun q : Curve × Curve => fV q.2)
      (hfV.comp measurable_snd) (g := fM) hfM hLm
      (fun M' => isProbabilityMeasure_upWalkCode hk.1 s.opp hsamp _) h3
    have h4 : Given K' Prod.fst Prod.snd (fun M' =>
        upWalkCode k hk.1 s.opp ((physRemaining s (p.wall s) U).flip, M')) :=
      given_map_aem hpair.aemeasurable measurable_fst measurable_snd hLm h2
    refine N20_0.given_kernel_congr h4 ?_
    rw [hK'ν]
    have h5 : ∀ᵐ M' ∂ν.map fM, FreeChord s.opp M' :=
      (ae_map_iff hfM.aemeasurable (measurableSet_freeChord s.opp)).2
        (hMgood.mono fun M hM => hM.1)
    filter_upwards [h5] with M' hM'
    exact upWalkCode_eq hk hwf h73 hM'.1 hM'.2.1 hM'.2.2
  · have hE : MeasurableSet {mv : Curve × Curve | pocketTransport s U (revEx (fM mv.1)) = mv.1 ∧
        downTransport s U (fV mv.2) = mv.2 ∧ mv.2.Simple ∧ FreeChord s.opp mv.2.rev} :=
      (measurable_fst (measurableSet_eq_fun hpt measurable_id)).inter
        (measurable_snd ((measurableSet_eq_fun hdt measurable_id).inter
          (N4_5I.measurableSet_simple.inter
            (N17_2Rev.continuous_rev.measurable (measurableSet_freeChord s.opp)))))
    refine (Measure.ae_compProd_iff hE).2 ?_
    filter_upwards [hMgood, hdown] with M h1 h2
    exact h2.2.mono fun V hV => ⟨h1.2, hV⟩

/-- **The downward fibre of the exchange interface for a profile with one wall**, with
`physRemaining` as the wall left by the upward walk. -/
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
  have hu : (p.wall s).valid := hp.1 s
  have hreq : p.required s := Or.inr hone
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) hu).1
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM_good : ∀ᵐ M ∂J₁.map Prod.fst, FreeChord s M := by
    rw [hJ₁fst]; exact hmid.mono fun M hM => freeChord_of_middle hM hreq
  let K₁ : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 s (p.wall s, M),
      (measurable_upWalkCode hk.1 s hsamp).comp measurable_prodMk_left⟩
  let K₂ : Kernel (Curve × Curve) Curve :=
    ⟨fun MU => downWalkCode k hk.1 s (p.wall s) MU.1 MU.2,
      measurable_downWalkCode_pair hk.1 s hsamp (p.wall s)⟩
  haveI : IsMarkovKernel K₁ := ⟨fun M => isProbabilityMeasure_upWalkCode hk.1 s hsamp _⟩
  haveI : IsMarkovKernel K₂ :=
    ⟨fun MU => isProbabilityMeasure_downWalkCode hk.1 s hsamp (p.wall s) MU.1 MU.2⟩
  have hG₁' : Given J₁ Prod.fst Prod.snd (fun M => (K₁ M) ⊗ₘ (K₂.sectR M)) := by
    refine N20_0.given_kernel_congr hG₁ ?_
    filter_upwards [hM_good] with M hM
    exact (bufferedWalks_characterization hk hu h73 hM.1 hM.2.1 hM.2.2).2.2.2.2
  obtain ⟨κ_M, hκM, hκae, hG_KU⟩ := given_compProd_swap (K₁ := K₁) (K₂ := K₂) hG₁' hG_U
  haveI := hκM
  have hU_good : ∀ᵐ U ∂J₁.map (Prod.fst ∘ Prod.snd), UpProps s (p.wall s) U := by
    have hE : MeasurableSet {q : Curve × WalkPair | UpProps s (p.wall s) q.2.1} :=
      (measurable_fst.comp measurable_snd) (measurableSet_upProps s (p.wall s))
    have h1 := N1_1.ae_of_given hG₁ hE
      (hM_good.mono fun M hM => bufferedWalks_upProps hk hu h73 hM)
    exact (ae_map_iff (measurable_fst.comp measurable_snd).aemeasurable
      (measurableSet_upProps s (p.wall s))).2 h1
  refine ⟨fun U => (κ_M U) ⊗ₘ (K₂.sectL U), hG_KU, ?_⟩
  filter_upwards [hκae, hU_good] with U hκU hUp
  have h := down_fiber_at hk hp he hone h72 h73 hUp (κD := K₂.sectL U) (fun _ => rfl) hκU
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

end IGBlueprint.Lib.N7_4
