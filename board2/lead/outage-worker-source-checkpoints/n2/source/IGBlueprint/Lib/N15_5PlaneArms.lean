import IGBlueprint.Arms
import IGBlueprint.Lib.N15_5LeftFree

/-!
# Node 15.5: existence, uniqueness, and incident geometry of `PlaneArms`

Constructs the Borel left-component transport `joinLeft` and reversed transport `joinLeftRev`,
establishes strict existence and uniqueness of `PlaneArms k r μ` for `narrow K` and
`r ∈ Ioc (-2) (-dual K / 2)`, proves the almost-sure incident-pocket base assertion, establishes
measurability and involution of `exchangeArms`, and expresses the conditional kernel after
applying adjacent-weight reversal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_5

open IGBlueprint IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-! ### Measurable left-component transport -/

def joinLeft (x : Curve × Curve) : Curve :=
  if x.2.trace ⊆ closure half then x.2.map (fillChart (wallChart .left x.1)) else default

theorem joinLeft_eq {c y : Curve} {p : Pocket} (hp : N9_8.ispec c (-1) p)
    (hy : y.trace ⊆ closure half) : joinLeft (c, y) = y.map p.chart := by
  simp only [joinLeft, if_pos hy, wall_eq (s := .left) hp]

theorem measurable_joinLeft : Measurable joinLeft := by
  let E := {x : Curve × Curve | x.2.trace ⊆ closure half}
  have hm : MeasurableSet E :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · let r := fun x : E => N17_2Chart.comp _ x.val.2.rep (fill_cont (wallChart .left x.val.1))
      (fun u => x.2 (N17_2Chart.rep_mem_trace x.val.2 u))
    have he : E.domRestrict joinLeft = Curve.ofRaw ∘ r := by
      funext x
      change joinLeft x.val = _
      rw [joinLeft, if_pos (show x.val.2.trace ⊆ closure half from x.2),
        N17_2Chart.map_eq isClosed_closure.isCompact x.2 (fill_cont _)]
      rfl
    rw [he]
    apply CurveBorel.continuous_ofRaw.measurable.comp
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    let z : E → BankDomain := fun x => ⟨x.val.2.rep t, x.2 (N17_2Chart.rep_mem_trace _ _)⟩
    have hz : Measurable z := Measurable.subtype_mk
      (((continuous_eval_const t).measurable.comp CurveRepMeasurable.measurable_rep).comp
        measurable_subtype_coe.snd)
    have h : (fun x : E => r x t) = (fun x : E => wallChart .left x.val.1 (z x)) :=
      funext fun x => fill_at _ (z x).2
    rw [h]
    exact (show Continuous (fun w : BankMap × BankDomain => w.1 w.2) by fun_prop).measurable.comp
      (((measurable_wallChart .left).comp measurable_subtype_coe.fst).prodMk hz)
  · have he : Eᶜ.domRestrict joinLeft = fun _ => default :=
      funext fun x => if_neg x.2
    rw [he]
    exact measurable_const

def joinLeftRev (x : Curve × Curve) : Curve :=
  (joinLeft (x.1, x.2.map exchange)).rev

theorem measurable_map_exchange : Measurable (fun c : Curve => c.map exchange) := by
  rw [N1_1.map_eq_cmap' N6_3.iso_exchange]
  exact N1_1.measurable_cmap N6_3.iso_exchange

theorem measurable_joinLeftRev : Measurable joinLeftRev :=
  N17_2Rev.continuous_rev.measurable.comp
    (measurable_joinLeft.comp (measurable_fst.prodMk (measurable_map_exchange.comp measurable_snd)))

theorem trace_map_exchange_subset {y : Curve} (hy : y.trace ⊆ closure half) :
    (y.map exchange).trace ⊆ closure half := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [N17_2Chart.map_eq hK hy N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
  rintro _ ⟨t, rfl⟩
  exact mapsTo_exchange (hy (N17_2Chart.rep_mem_trace y t))

theorem joinLeftRev_eq {c y : Curve} {p : Pocket} (hp : N9_8.ispec c (-1) p)
    (hy : y.trace ⊆ closure half) :
    joinLeftRev (c, y) = (y.map (p.chart ∘ exchange)).rev := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hpc := hp.1.2.2.2.2.1.1.1.2
  unfold joinLeftRev
  rw [joinLeft_eq hp (trace_map_exchange_subset hy),
    ← N17_2Chart.map_map hK hK hy N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange hpc]

/-! ### Generic construction of a joint pair law from a measurable transport -/

theorem measurable_map_section {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {η : Measure Y} [SFinite η] {g : X × Y → Z} (hg : Measurable g) :
    Measurable (fun x : X => η.map (fun y => g (x, y))) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hEq : (fun x : X => η.map (fun y => g (x, y)) B) =
      fun x : X => ∫⁻ y, (g ⁻¹' B).indicator 1 (x, y) ∂η := by
    funext x
    have hgx : Measurable (fun y => g (x, y)) := hg.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hgx hB, ← lintegral_indicator_one (hgx hB)]
    refine lintegral_congr fun y => ?_
    by_cases h : g (x, y) ∈ B <;> simp [Set.indicator, h]
  rw [hEq]
  exact (measurable_const.indicator (hg hB)).lintegral_prod_right'

theorem setLIntegral_map_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {g : X → Y} {f : Y → ℝ≥0∞} {s : Set Y}
    (hs : MeasurableSet s) (hf : AEMeasurable f (μ.map g)) (hg : Measurable g) :
    ∫⁻ y in s, f y ∂μ.map g = ∫⁻ x in g ⁻¹' s, f (g x) ∂μ := by
  rw [← lintegral_indicator hs, lintegral_map' (hf.indicator hs) hg.aemeasurable,
    ← lintegral_indicator (hg hs)]
  exact lintegral_congr fun x => by by_cases hx : g x ∈ s <;> simp [hx]

/-- Pushforward of `ν.prod η` by `(c, y) ↦ (g (c, y), c)` satisfies `HasLawOn` and `Given` for
any kernel `K` agreeing `ν`-a.e. with `c ↦ η.map (fun y => g (c, y))`. -/
theorem joint_given_of_transport {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {ν : Measure X} {η : Measure Y}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {g : X × Y → Z} (hg : Measurable g) {K : X → Measure Z}
    (hK : ∀ᵐ x ∂ν, K x = η.map (fun y => g (x, y))) :
    let μ : Measure (Z × X) := (ν.prod η).map (fun p => (g p, p.1))
    IsProbabilityMeasure μ ∧ HasLawOn μ Prod.snd ν ∧ Given μ Prod.snd Prod.fst K := by
  intro μ
  have hF : Measurable (fun p : X × Y => (g p, p.1)) := hg.prodMk measurable_fst
  have hμP : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (μ := ν.prod η) hF.aemeasurable).2 inferInstance
  have hsnd : μ.map Prod.snd = ν := by
    rw [Measure.map_map measurable_snd hF]
    change (ν.prod η).map Prod.fst = ν
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hKm : AEMeasurable K (μ.map Prod.snd) := by
    rw [hsnd]
    exact (measurable_map_section (η := η) hg).aemeasurable.congr (hK.mono fun _ h => h.symm)
  have hKP : ∀ᵐ x ∂μ.map Prod.snd, IsProbabilityMeasure (K x) := by
    rw [hsnd]
    filter_upwards [hK] with x hx
    rw [hx]
    have hgx : Measurable (fun y => g (x, y)) := hg.comp (measurable_const.prodMk measurable_id)
    exact (Measure.isProbabilityMeasure_map_iff (μ := η) hgx.aemeasurable).2 inferInstance
  refine ⟨hμP, ⟨measurable_snd.aemeasurable, hsnd⟩,
    measurable_snd.aemeasurable, measurable_fst.aemeasurable, hKm, hKP, ?_⟩
  intro A B hA hB
  have h1 : μ {ω | ω.2 ∈ A ∧ ω.1 ∈ B} = (ν.prod η) {p : X × Y | p.1 ∈ A ∧ g p ∈ B} := by
    have hset : MeasurableSet {ω : Z × X | ω.2 ∈ A ∧ ω.1 ∈ B} :=
      (measurable_snd hA).inter (measurable_fst hB)
    exact Measure.map_apply hF hset
  have h2 : (ν.prod η) {p : X × Y | p.1 ∈ A ∧ g p ∈ B} =
      ∫⁻ x in A, η.map (fun y => g (x, y)) B ∂ν := by
    have hset : MeasurableSet {p : X × Y | p.1 ∈ A ∧ g p ∈ B} :=
      (measurable_fst hA).inter (hg hB)
    rw [Measure.prod_apply hset, ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hgx : Measurable (fun y => g (x, y)) := hg.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hgx hB]
      congr 1
      ext y
      simp [hx]
    · rw [indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' {p : X × Y | p.1 ∈ A ∧ g p ∈ B} = ∅ := by
        ext y; simp [hx]
      rw [hemp, measure_empty]
  have h3 : ∫⁻ x in A, η.map (fun y => g (x, y)) B ∂ν = ∫⁻ x in A, K x B ∂ν := by
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hK] with x hx _
    rw [hx]
  have h4 : ∫⁻ x in A, K x B ∂ν = ∫⁻ ω in Prod.snd ⁻¹' A, K ω.2 B ∂μ := by
    rw [← hsnd]
    have hKB : AEMeasurable (fun x => K x B) (μ.map Prod.snd) :=
      (Measure.measurable_coe hB).comp_aemeasurable hKm
    exact setLIntegral_map_ae hA hKB measurable_snd
  rw [h1, h2, h3, h4]

/-! ### Existence, uniqueness, and incident base for `PlaneArms` -/

def planeArmsLaw (k r : ℝ) : Measure Arms :=
  ((adjLaw k (-2 - r) r).prod (adjLaw k (k - 4) r)).map (fun p => (joinLeftRev p, p.1))

theorem planeArms_planeArmsLaw {K r : ℝ} (hK : narrow K) (hr : r ∈ Ioc (-2) (-dual K / 2)) :
    PlaneArms (dual K) r (planeArmsLaw (dual K) r) := by
  set k := dual K
  have hk := ordinary_dual hK
  have : IsProbabilityMeasure (adjLaw k (-2 - r) r) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have : IsProbabilityMeasure (adjLaw k (k - 4) r) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have hKeq : ∀ᵐ c ∂adjLaw k (-2 - r) r,
      (inChart ((incident c (-1)).chart ∘ exchange) (adjLaw k (k - 4) r)).map Curve.rev =
      (adjLaw k (k - 4) r).map (fun y => joinLeftRev (c, y)) := by
    filter_upwards [ae_freeLeft_adj hk (avoid_le_neg_two_sub hr.2) hr.1] with c hc
    have hp := hc.spec
    have hpc := hp.1.2.2.2.2.1.1.1.2
    have htr := ae_trace hk.1 (ordered_adj (k - 4) r)
    have hf : ContinuousOn ((incident c (-1)).chart ∘ exchange) (closure half) :=
      hpc.comp N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange
    have hm1 : AEMeasurable (fun y : Curve => y.map ((incident c (-1)).chart ∘ exchange))
        (adjLaw k (k - 4) r) :=
      N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf htr
    unfold inChart
    rw [AEMeasurable.map_map_of_aemeasurable N17_2Rev.continuous_rev.measurable.aemeasurable hm1]
    refine Measure.map_congr ?_
    filter_upwards [htr] with y hy
    exact (joinLeftRev_eq hp hy).symm
  exact joint_given_of_transport measurable_joinLeftRev hKeq

theorem planeArms_unique {k r : ℝ} {μ₁ μ₂ : Measure Arms}
    (h₁ : PlaneArms k r μ₁) (h₂ : PlaneArms k r μ₂) : μ₁ = μ₂ := by
  have := h₁.1
  have := h₂.1
  refine Measure.ext_prod fun {A B} hA hB => ?_
  let K : Curve → Measure Curve := fun c =>
    (inChart ((incident c (-1)).chart ∘ exchange) (adjLaw k (k - 4) r)).map Curve.rev
  have hset : A ×ˢ B = {a : Arms | a.2 ∈ B ∧ a.1 ∈ A} := by
    ext ⟨a, b⟩; exact and_comm
  rw [hset, h₁.2.2.2.2.2.2 B A hB hA, h₂.2.2.2.2.2.2 B A hB hA]
  have hK1 : AEMeasurable (fun c => K c A) (μ₁.map Prod.snd) :=
    (Measure.measurable_coe hA).comp_aemeasurable h₁.2.2.2.2.1
  have hK2 : AEMeasurable (fun c => K c A) (μ₂.map Prod.snd) :=
    (Measure.measurable_coe hA).comp_aemeasurable h₂.2.2.2.2.1
  change ∫⁻ ω in Prod.snd ⁻¹' B, K ω.2 A ∂μ₁ = ∫⁻ ω in Prod.snd ⁻¹' B, K ω.2 A ∂μ₂
  rw [← setLIntegral_map_ae hB hK1 measurable_snd,
    ← setLIntegral_map_ae hB hK2 measurable_snd, h₁.2.1.2, h₂.2.1.2]

theorem n15_5_exists_unique {K r : ℝ} (hK : narrow K) (hr : r ∈ Ioc (-2) (-dual K / 2)) :
    ∃! μ, PlaneArms (dual K) r μ :=
  ⟨planeArmsLaw (dual K) r, planeArms_planeArmsLaw hK hr,
    fun _ hμ => planeArms_unique hμ (planeArms_planeArmsLaw hK hr)⟩

theorem n15_5_incident_base {K r : ℝ} (hK : narrow K) (hr : r ∈ Ioc (-2) (-dual K / 2))
    {μ : Measure Arms} (hμ : PlaneArms (dual K) r μ) :
    ∀ᵐ a ∂μ, let D₀ := incident a.2 (-1)
      D₀.ofChord a.2 ∧ D₀.base = Side.left.physicalRay := by
  have hfl := ae_freeLeft_adj (ordinary_dual hK) (avoid_le_neg_two_sub hr.2) hr.1
  rw [← hμ.2.1.2] at hfl
  filter_upwards [ae_of_ae_map hμ.2.1.1 hfl] with a ha
  exact ha.incident_base

/-! ### `exchangeArms` measurability, involution, and shore avoidance -/

theorem measurable_map_mirror : Measurable (fun c : Curve => c.map mirror) := by
  rw [N1_1.map_eq_cmap' N1_1.iso_mirror]
  exact N1_1.measurable_cmap N1_1.iso_mirror

theorem measurable_exchangeArms : Measurable exchangeArms :=
  (measurable_map_mirror.comp measurable_snd).prodMk (measurable_map_mirror.comp measurable_fst)

theorem exchangeArms_invol (z : Arms) : exchangeArms (exchangeArms z) = z := by
  rcases z with ⟨a, b⟩
  simp only [exchangeArms, mirror_invol_curve]

theorem map_exchangeArms_invol (μ : Measure Arms) :
    (μ.map exchangeArms).map exchangeArms = μ := by
  rw [Measure.map_map measurable_exchangeArms measurable_exchangeArms]
  have he : exchangeArms ∘ exchangeArms = id := funext exchangeArms_invol
  rw [he, Measure.map_id]

theorem ae_disjoint_right_of_planeArms_exchange {K r' : ℝ} (hK : narrow K)
    (hr' : r' ∈ Ioc (-2) (-dual K / 2)) {μ : Measure Arms}
    (hμ' : PlaneArms (dual K) r' (μ.map exchangeArms)) :
    ∀ᵐ a ∂μ, Disjoint a.1.realTrace Side.right.ray := by
  have hfl := ae_freeLeft_adj (ordinary_dual hK) (avoid_le_neg_two_sub hr'.2) hr'.1
  rw [← hμ'.2.1.2] at hfl
  have h1 : ∀ᵐ z ∂μ.map exchangeArms, Disjoint z.2.realTrace Side.left.ray :=
    (ae_of_ae_map hμ'.2.1.1 hfl).mono fun _ h => h.2.2
  have h2 := ae_of_ae_map measurable_exchangeArms.aemeasurable h1
  filter_upwards [h2] with a ha
  refine Set.disjoint_left.2 fun x hx hxr => Set.disjoint_left.1 ha ?_ (mirror_ray hxr)
  change realPt (-x) ∈ (a.1.map mirror).trace
  rw [← mirror_real x, mirror_trace_iff]
  exact hx

/-! ### Kernel rewrite via adjacent-weight reversal -/

theorem kernel_eq_of_reversal {k r : ℝ} (hk : 0 < k)
    (hrev : (adjLaw k (k - 4) r).map Curve.rev = inChart exchange (adjLaw k r (k - 4)))
    {c : Curve} (hc : FreeLeft c) :
    (inChart ((incident c (-1)).chart ∘ exchange) (adjLaw k (k - 4) r)).map Curve.rev =
      inChart (incident c (-1)).chart (adjLaw k r (k - 4)) := by
  have hpc := hc.spec.1.2.2.2.2.1.1.1.2
  have htr1 := ae_trace hk (ordered_adj (k - 4) r)
  have htr2 := ae_trace hk (ordered_adj r (k - 4))
  have hf : ContinuousOn ((incident c (-1)).chart ∘ exchange) (closure half) :=
    hpc.comp N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange
  unfold adjLaw at htr1 htr2 hrev ⊢
  rw [rev_inChart isClosed_closure htr1 hf, hrev,
    N17_2Comp.inChart_inChart htr2 hf N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange]
  have he : ((incident c (-1)).chart ∘ exchange) ∘ exchange = (incident c (-1)).chart :=
    funext fun x => congrArg (incident c (-1)).chart (exchange_exchange x)
  rw [he]

theorem planeArms_given_reversed {K r : ℝ} (hK : narrow K) (hr : r ∈ Ioc (-2) (-dual K / 2))
    (hrev : (adjLaw (dual K) (dual K - 4) r).map Curve.rev =
      inChart exchange (adjLaw (dual K) r (dual K - 4)))
    {μ : Measure Arms} (hμ : PlaneArms (dual K) r μ) :
    Given μ Prod.snd Prod.fst
      (fun c => inChart (incident c (-1)).chart (adjLaw (dual K) r (dual K - 4))) := by
  have hfl := ae_freeLeft_adj (ordinary_dual hK) (avoid_le_neg_two_sub hr.2) hr.1
  rw [← hμ.2.1.2] at hfl
  refine N20_0.given_kernel_congr hμ.2.2 ?_
  filter_upwards [hfl] with c hc
  exact kernel_eq_of_reversal (flowing_dual hK).1 hrev hc

end IGBlueprint.Lib.N15_5
