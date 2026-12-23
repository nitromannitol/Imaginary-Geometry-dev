import IGBlueprint.Laws
import IGBlueprint.Lib.N36_3NullAnalytic

/-!
# Node 77.5: exchanging the two conditionings

The retained data of the clause "the first path has full support given the second" depend on the first path. So one
knows the law of the data and of the first path given the second path `Y`, and wants the law of `Y` given the data and
then the law of the first path given both. `swap_support` does this exchange. It needs the relation between data, second
path and admissible curve to be analytic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N77_5First

variable {α Y X Ω : Type} [MeasurableSpace α] [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Ω]

section Split

variable [StandardBorelSpace X] [Nonempty X] [MeasurableSpace.CountablyGenerated Y]

/-- The law of the first path given the data and the second path, read off the law given the data. -/
def split (K : Kernel α (X × Y)) [IsFiniteKernel K] : Kernel (α × Y) X :=
  (K.map Prod.swap).condKernel

instance (K : Kernel α (X × Y)) [IsFiniteKernel K] : IsMarkovKernel (split K) := by
  unfold split
  infer_instance

theorem split_apply (K : Kernel α (X × Y)) [IsFiniteKernel K] (a : α) {s : Set (Y × X)}
    (hs : MeasurableSet s) :
    ((K.map Prod.snd) ⊗ₖ split K) a s = K a (Prod.swap ⁻¹' s) := by
  have h : (K.map Prod.swap).fst = K.map Prod.snd := by
    rw [Kernel.fst_eq, ← Kernel.map_comp_right _ measurable_swap measurable_fst]
    rfl
  have h1 : (K.map Prod.snd) ⊗ₖ split K = K.map Prod.swap := by
    rw [← h]
    exact (K.map Prod.swap).disintegrate (K.map Prod.swap).condKernel
  rw [h1, Kernel.map_apply' _ measurable_swap _ hs]

theorem given_split (K : Kernel α (X × Y)) [IsMarkovKernel K] (a : α) :
    IGBlueprint.Given (K a) Prod.snd Prod.fst (fun y => split K (a, y)) := by
  refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable,
    ((split K).measurable.comp measurable_prodMk_left).aemeasurable,
    Eventually.of_forall fun y => inferInstance, fun A B hA hB => ?_⟩
  have h := split_apply K a (hA.prod hB)
  rw [Kernel.compProd_apply_prod hA hB, Kernel.map_apply _ measurable_snd,
    setLIntegral_map hA (show Measurable fun y => split K (a, y) B from
      ((split K).measurable_coe hB).comp measurable_prodMk_left) measurable_snd] at h
  exact h.symm

theorem law_split {R : Measure Ω} [IsFiniteMeasure R] {D : Ω → α} {T : Ω → X} {V : Ω → Y}
    (hD : Measurable D) (hT : Measurable T) (hV : Measurable V) (K : Kernel α (X × Y))
    [IsMarkovKernel K] (hK : (R.map D) ⊗ₘ K = R.map fun ω => (D ω, (T ω, V ω))) :
    (R.map fun ω => (D ω, V ω)) = (R.map D) ⊗ₘ (K.map Prod.snd) ∧
      (R.map fun ω => ((D ω, V ω), T ω)) = (R.map fun ω => (D ω, V ω)) ⊗ₘ split K := by
  haveI : IsMarkovKernel (K.map Prod.snd) := Kernel.IsMarkovKernel.map K measurable_snd
  have hm : Measurable fun ω => (D ω, (T ω, V ω)) := hD.prodMk (hT.prodMk hV)
  have h1 : (R.map fun ω => (D ω, V ω)) = (R.map D) ⊗ₘ (K.map Prod.snd) := by
    rw [Measure.compProd_map measurable_snd, hK,
      Measure.map_map (measurable_id.prodMap measurable_snd) hm]
    rfl
  refine ⟨h1, Measure.ext_prod fun {S B} hS hB => ?_⟩
  rw [Measure.compProd_apply_prod hS hB, h1]
  rw [Measure.map_apply (f := fun ω => ((D ω, V ω), T ω)) ((hD.prodMk hV).prodMk hT)
    (hS.prod hB)]
  set W : Set (α × (X × Y)) := {z | (z.1, z.2.2) ∈ S ∧ z.2.1 ∈ B} with hW
  have hWm : MeasurableSet W :=
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hS).inter
      ((measurable_fst.comp measurable_snd) hB)
  have h2 : R ((fun ω => ((D ω, V ω), T ω)) ⁻¹' S ×ˢ B) = ((R.map D) ⊗ₘ K) W := by
    rw [hK, Measure.map_apply hm hWm]
    rfl
  rw [h2, Measure.compProd_apply hWm, ← lintegral_indicator hS,
    Measure.lintegral_compProd ((split K).measurable_coe hB |>.indicator hS)]
  refine lintegral_congr fun a => ?_
  have hs : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
  have e : (fun y => S.indicator (fun z => split K z B) (a, y)) =
      (Prod.mk a ⁻¹' S).indicator fun y => split K (a, y) B := by
    funext y
    rfl
  rw [e, lintegral_indicator hs, ← Kernel.compProd_apply_prod hs hB, split_apply K a (hs.prod hB)]
  rfl

end Split

/-- A null measurable set whose sections are null in the other order of the two variables is null. -/
theorem null_of_sections {ν : Measure Y} [SFinite ν] {κ : Kernel Y α} [IsSFiniteKernel κ]
    {S : Set (Y × α)} (hS : NullMeasurableSet S (ν ⊗ₘ κ))
    (h : ∀ᵐ y ∂ν, ∀ᵐ a ∂κ y, (y, a) ∉ S) : (ν ⊗ₘ κ) S = 0 := by
  obtain ⟨G, hGS, hGm, hG⟩ := hS.exists_measurable_subset_ae_eq
  rw [← measure_congr hG, Measure.compProd_apply hGm]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h] with y hy
  refine measure_mono_null (fun a ha => ?_) (ae_iff.1 hy)
  exact fun hn => hn (hGS ha)

/-- **The exchange of the two conditionings.** `V` is the second path, `T` the first one and `D` the retained data. -/
theorem swap_support
    [TopologicalSpace α] [PolishSpace α] [BorelSpace α] [Nonempty α]
    [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y]
    [MetricSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X]
    {R : Measure Ω} [IsFiniteMeasure R] {D : Ω → α} {T : Ω → X} {V : Ω → Y}
    (hD : Measurable D) (hT : Measurable T) (hV : Measurable V) (K : Kernel α (X × Y))
    [IsMarkovKernel K] (hK : (R.map D) ⊗ₘ K = R.map fun ω => (D ω, (T ω, V ω)))
    (Adm : α → Y → X → Prop) (hAdm : AnalyticSet {z : α × Y × X | Adm z.1 z.2.1 z.2.2})
    (H : ∀ᵐ y ∂(R.map V), ∀ᵐ d ∂(condDistrib (fun ω => (D ω, T ω)) V R y).fst,
      ∀ x, Adm d y x → ∀ ε > 0,
        (condDistrib (fun ω => (D ω, T ω)) V R y).condKernel d (ball x ε) ≠ 0) :
    ∀ᵐ a ∂(R.map D), ∃ N : Y → Measure X, IGBlueprint.Given (K a) Prod.snd Prod.fst N ∧
      ∀ᵐ y ∂(K a).map Prod.snd, ∀ x, Adm a y x → ∀ ε > 0, N y (ball x ε) ≠ 0 := by
  set κ := condDistrib (fun ω => (D ω, T ω)) V R with hκ
  obtain ⟨hDV, hlaw⟩ := law_split hD hT hV K hK
  have hDT : Measurable fun ω => (D ω, T ω) := hD.prodMk hT
  -- the other disintegration
  have hVDT : (R.map V) ⊗ₘ κ = R.map fun ω => (V ω, (D ω, T ω)) :=
    compProd_map_condDistrib hV.aemeasurable hDT.aemeasurable
  have hVD : (R.map fun ω => (V ω, D ω)) = (R.map V) ⊗ₘ κ.fst := by
    rw [Kernel.fst_eq, Measure.compProd_map measurable_fst, hVDT,
      Measure.map_map (measurable_id.prodMap measurable_fst) (hV.prodMk hDT)]
    rfl
  -- the two conditional laws of the first path agree
  have hN1 : condDistrib T (fun ω => (V ω, D ω)) R =ᵐ[R.map fun ω => (V ω, D ω)]
      (split K).comap Prod.swap measurable_swap := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (hV.prodMk hD).aemeasurable hT.aemeasurable ?_
    have e1 : (R.map fun ω => ((V ω, D ω), T ω)) =
        (R.map fun ω => ((D ω, V ω), T ω)).map (Prod.map Prod.swap id) := by
      rw [Measure.map_map (measurable_swap.prodMap measurable_id) ((hD.prodMk hV).prodMk hT)]
      rfl
    have e2 : (R.map fun ω => (V ω, D ω)) = (R.map fun ω => (D ω, V ω)).map Prod.swap := by
      rw [Measure.map_map measurable_swap (hD.prodMk hV)]
      rfl
    rw [e1, hlaw, e2]
    refine Measure.ext_prod fun {S B} hS hB => ?_
    rw [Measure.map_apply (measurable_swap.prodMap measurable_id) (hS.prod hB),
      Measure.compProd_apply_prod hS hB,
      setLIntegral_map hS (((split K).comap Prod.swap measurable_swap).measurable_coe hB)
        measurable_swap]
    have : (Prod.map (Prod.swap : α × Y → Y × α) (id : X → X)) ⁻¹' S ×ˢ B =
        (Prod.swap ⁻¹' S) ×ˢ B := rfl
    rw [this, Measure.compProd_apply_prod (measurable_swap hS) hB]
    simp only [Kernel.comap_apply, Prod.swap_swap]
  have hN2 : condDistrib T (fun ω => (V ω, D ω)) R =ᵐ[R.map fun ω => (V ω, D ω)] κ.condKernel := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (hV.prodMk hD).aemeasurable hT.aemeasurable ?_
    have h3 : κ.fst ⊗ₖ κ.condKernel = κ := κ.disintegrate κ.condKernel
    have h4 : ((R.map V) ⊗ₘ κ.fst) ⊗ₘ κ.condKernel =
        ((R.map V) ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm := by
      conv_rhs => rw [← h3]
      exact Measure.compProd_assoc.symm
    rw [hVD, h4, hVDT, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hV.prodMk hDT)]
    rfl
  have hagree : ∀ᵐ z ∂(R.map V) ⊗ₘ κ.fst, split K (z.2, z.1) = κ.condKernel z := by
    rw [← hVD]
    filter_upwards [hN1, hN2] with z h1 h2
    rw [← h2, h1]
    rfl
  -- the bad sets are null
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  have hbad : ∀ U ∈ B, (R.map fun ω => (D ω, V ω))
      {z | split K z U = 0 ∧ ∃ x ∈ U, Adm z.1 z.2 x} = 0 := by
    intro U hU
    have hUo : IsOpen U := hB.isOpen hU
    set S : Set (α × Y) := {z | split K z U = 0 ∧ ∃ x ∈ U, Adm z.1 z.2 x} with hS
    have hA : AnalyticSet {z : α × Y | ∃ x ∈ U, Adm z.1 z.2 x} := by
      have h5 : AnalyticSet ({z : α × Y × X | Adm z.1 z.2.1 z.2.2} ∩ {z | z.2.2 ∈ U}) := by
        have h6 : AnalyticSet {z : α × Y × X | z.2.2 ∈ U} :=
          (hUo.preimage (continuous_snd.comp continuous_snd)).measurableSet.analyticSet
        rw [inter_eq_iInter]
        exact AnalyticSet.iInter fun b => by cases b <;> assumption
      have e : {z : α × Y | ∃ x ∈ U, Adm z.1 z.2 x} =
          (fun z : α × Y × X => (z.1, z.2.1)) ''
            ({z : α × Y × X | Adm z.1 z.2.1 z.2.2} ∩ {z | z.2.2 ∈ U}) := by
        ext z
        constructor
        · rintro ⟨x, hx, h⟩
          exact ⟨(z.1, z.2, x), ⟨h, hx⟩, rfl⟩
        · rintro ⟨w, ⟨h, hx⟩, rfl⟩
          exact ⟨w.2.2, hx, h⟩
      rw [e]
      exact h5.image_of_continuous (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hSn : NullMeasurableSet S (R.map fun ω => (D ω, V ω)) :=
      (((split K).measurable_coe hUo.measurableSet) (measurableSet_singleton 0)).nullMeasurableSet.inter
        (IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ hA)
    have hsw : (R.map fun ω => (D ω, V ω)) = ((R.map V) ⊗ₘ κ.fst).map Prod.swap := by
      rw [← hVD, Measure.map_map measurable_swap (hV.prodMk hD)]
      rfl
    rw [hsw] at hSn ⊢
    have hmp : MeasurePreserving (Prod.swap : Y × α → α × Y) ((R.map V) ⊗ₘ κ.fst)
        (((R.map V) ⊗ₘ κ.fst).map Prod.swap) := ⟨measurable_swap, rfl⟩
    rw [Measure.map_apply₀ measurable_swap.aemeasurable hSn]
    refine null_of_sections (hSn.preimage hmp.quasiMeasurePreserving) ?_
    filter_upwards [H, Measure.ae_ae_of_ae_compProd hagree] with y h1 h2
    have h3 : ∀ᵐ d ∂κ.fst y, κ.condKernel (y, d) = (κ y).condKernel d :=
      Kernel.condKernel_apply_eq_condKernel κ y
    rw [Kernel.fst_apply] at h2 h3
    filter_upwards [h1, h2, h3] with d hd hda hcc
    rintro ⟨h0, x, hxU, hx⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hUo x hxU
    have h0' : split K (d, y) U = 0 := h0
    exact hd x hx ε hε (measure_mono_null hsub (by rw [← hcc, ← hda]; exact h0'))
  have hall : ∀ᵐ z ∂(R.map (fun ω => (D ω, V ω))), ∀ U ∈ B,
      ¬(split K z U = 0 ∧ ∃ x ∈ U, Adm z.1 z.2 x) :=
    (ae_ball_iff hBc).2 fun U hU => ae_iff.2 (by simpa only [not_not] using hbad U hU)
  rw [hDV] at hall
  haveI : IsMarkovKernel (K.map Prod.snd) := Kernel.IsMarkovKernel.map K measurable_snd
  set N0 := toMeasurable ((R.map D) ⊗ₘ (K.map Prod.snd))
    {z : α × Y | ¬∀ U ∈ B, ¬(split K z U = 0 ∧ ∃ x ∈ U, Adm z.1 z.2 x)} with hN0
  have hN00 : ((R.map D) ⊗ₘ (K.map Prod.snd)) N0 = 0 := by
    rw [hN0, measure_toMeasurable]
    exact ae_iff.1 hall
  have hout : ∀ᵐ z ∂(R.map D) ⊗ₘ (K.map Prod.snd), z ∉ N0 := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using hN00
  filter_upwards [Measure.ae_ae_of_ae_compProd hout] with a ha
  refine ⟨_, given_split K a, ?_⟩
  rw [Kernel.map_apply _ measurable_snd] at ha
  filter_upwards [ha] with y hy x hx ε hε h0
  have hy' : ∀ U ∈ B, ¬(split K (a, y) U = 0 ∧ ∃ x ∈ U, Adm a y x) := by
    by_contra hc
    exact hy (subset_toMeasurable _ _ hc)
  obtain ⟨U, hUB, hxU, hUsub⟩ := hB.exists_subset_of_mem_open (mem_ball_self hε) isOpen_ball
  exact hy' U hUB ⟨measure_mono_null hUsub h0, x, hxU, hx⟩

end IGBlueprint.Lib.N77_5First
