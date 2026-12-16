import IGBlueprint.Lib.N17_2Ends

/-!
# Node 17.2: the cut data over a general layout space

`Valid`, `Realized`, `Product` and `Cut` repeat the bodies of `Layout.valid`, `Layout.realized`,
`Layout.product` and `HasCut` over a general measurable space `Λ` of layouts, read through
`act`, `dsk` and `ear`. For the layouts of the refinement they are the same predicates.

`cut_versions` replaces the data of a cut by measurable versions with a measurable kernel, and
gives at almost every layout the validity of the chambers, the independence of the pieces and
their laws. `marg_couple` turns the induction hypothesis into the coupling of the pieces read
through `mapK` of a chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_2Cut

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CoupledOn IGBlueprint.Lib.N17_2Mix
  IGBlueprint.Lib.N17_2Layout

attribute [local instance] sphMetric sph_secondCountable

section Defs

variable {Λ : Type} (act : Λ → ℕ → Bool) (dsk : Λ → ℕ → Chamber) (ear : Λ → ℕ → ℕ → Bool)

def Valid (L : Λ) : Prop :=
  (∀ i ∈ {i | act L i = true}, (dsk L i).marked ∧ (dsk L i).U ⊆ half) ∧
    ∀ i ∈ {i | act L i = true}, ∀ j ∈ {i | act L i = true}, i ≠ j →
      Disjoint (dsk L i).U (dsk L j).U

def Realized (L : Λ) (t : ℝ) (c : Curve) (u v : ℕ → ℝ) : Prop :=
  Valid act dsk L ∧
  (∀ i ∈ {i | act L i = true},
    0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧ (v i ≤ t ∨ t ≤ u i) ∧
    c.run (u i) = (dsk L i).enter ∧ c.run (v i) = (dsk L i).leave ∧
    (c.part (u i) (v i)).trace ⊆ closure (dsk L i).U ∧
    frontier (dsk L i).U ⊆ (c.part (u i) (v i)).trace) ∧
  (∀ i ∈ {i | act L i = true}, ∀ j ∈ {i | act L i = true}, i ≠ j →
    (v i ≤ u j ∨ v j ≤ u i) ∧ (ear L i j = true ↔ v i ≤ u j)) ∧
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ i ∈ {i | act L i = true},
    (Ioo a b ∩ Ioo (u i) (v i)).Nonempty

def Product (L : Λ) (P μ : Measure Curve) (u v : Curve → ℕ → ℝ) : Prop :=
  let Y := fun i c => c.part (u c i) (v c i)
  (∀ i ∈ {i | act L i = true}, HasLawOn μ (Y i) (inChart (dsk L i).chart P)) ∧
    iIndepFun (fun i : {i | act L i = true} => Y i.val) μ

variable [MeasurableSpace Λ]

def Cut (P : Measure Curve) (z : Sph) (back : Bool) (ν : Measure Λ) : Prop :=
  ∃ (D₀ : Curve → Λ) (u v : Curve → ℕ → ℝ),
    HasLawOn P D₀ ν ∧ AEMeasurable u P ∧ AEMeasurable v P ∧
    (∀ᵐ c ∂P, Realized act dsk ear (D₀ c)
      (if back then sSup (c.times z) else c.firstTime {z}) c (u c) (v c)) ∧
    Conditional P D₀ id (fun L μ => Product act dsk L P μ u v)

end Defs

/-- The `i`-th piece of a curve. -/
def cutPiece (u v : Curve → ℕ → ℝ) (i : ℕ) (c : Curve) : Curve := c.part (u c i) (v c i)

theorem measurable_cutPiece {u v : Curve → ℕ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (i : ℕ) : Measurable (cutPiece u v i) :=
  N17_2Step.measurable_part ((measurable_pi_apply i).comp hu) ((measurable_pi_apply i).comp hv)

theorem realized_of_eq {Λ : Type} {act : Λ → ℕ → Bool} {dsk : Λ → ℕ → Chamber}
    {ear : Λ → ℕ → ℕ → Bool} {L L' : Λ} {t : ℝ} {c : Curve} {u v u' v' : ℕ → ℝ}
    (h : Realized act dsk ear L t c u v) (hL : L = L') (hu : u = u') (hv : v = v') :
    Realized act dsk ear L' t c u' v' := by
  subst hL hu hv
  exact h

theorem cutPiece_ae {μ : Measure Curve} {u₀ v₀ u v : Curve → ℕ → ℝ}
    (h2 : ∀ᵐ c ∂μ, u₀ c = u c ∧ v₀ c = v c) (i : ℕ) :
    cutPiece u₀ v₀ i =ᵐ[μ] cutPiece u v i := by
  filter_upwards [h2] with c hc
  unfold cutPiece
  rw [hc.1, hc.2]

theorem product_law {Λ : Type} {act : Λ → ℕ → Bool} {dsk : Λ → ℕ → Chamber} {L : Λ}
    {P μ : Measure Curve} {u v : Curve → ℕ → ℝ} (h : Product act dsk L P μ u v) (i : ℕ)
    (hi : act L i = true) : μ.map (cutPiece u v i) = inChart (dsk L i).chart P := by
  obtain ⟨h1, -⟩ := h
  exact (h1 i hi).2

theorem product_indep {Λ : Type} {act : Λ → ℕ → Bool} {dsk : Λ → ℕ → Chamber} {L : Λ}
    {P μ : Measure Curve} {u v : Curve → ℕ → ℝ} (h : Product act dsk L P μ u v) :
    iIndepFun (fun i : {i | act L i = true} => cutPiece u v i.val) μ := by
  obtain ⟨-, h3⟩ := h
  exact h3

theorem indep_congr {Λ : Type} {act : Λ → ℕ → Bool} {L : Λ} {μ : Measure Curve}
    {u₀ v₀ u v : Curve → ℕ → ℝ} (h2 : ∀ᵐ c ∂μ, u₀ c = u c ∧ v₀ c = v c)
    (h3 : iIndepFun (fun i : {i | act L i = true} => cutPiece u₀ v₀ i.val) μ) :
    iIndepFun (fun i : {i | act L i = true} => cutPiece u v i.val) μ :=
  (iIndepFun_congr (f := fun i : {i | act L i = true} => cutPiece u₀ v₀ i.val)
    (g := fun i : {i | act L i = true} => cutPiece u v i.val)
    fun i => cutPiece_ae h2 i.val).1 h3

theorem product_congr {Λ : Type} {act : Λ → ℕ → Bool} {dsk : Λ → ℕ → Chamber} {L : Λ}
    {P μ : Measure Curve} {u₀ v₀ u v : Curve → ℕ → ℝ} (h : Product act dsk L P μ u₀ v₀)
    (h2 : ∀ᵐ c ∂μ, u₀ c = u c ∧ v₀ c = v c) :
    iIndepFun (fun i : {i | act L i = true} => cutPiece u v i.val) μ ∧
      ∀ i, act L i = true → μ.map (cutPiece u v i) = inChart (dsk L i).chart P := by
  refine ⟨indep_congr h2 (product_indep h), fun i hi => ?_⟩
  rw [← Measure.map_congr (cutPiece_ae h2 i)]
  exact product_law h i hi

/-- **Measurable versions of a cut.** -/
theorem cut_versions {Λ : Type} [MeasurableSpace Λ] {act : Λ → ℕ → Bool}
    {dsk : Λ → ℕ → Chamber} {ear : Λ → ℕ → ℕ → Bool} (hact : ∀ i, Measurable fun L => act L i)
    (hdsk : ∀ i, Measurable fun L => dsk L i) {μ : Measure Curve} [IsProbabilityMeasure μ]
    {z : Sph} {back : Bool} {ν : Measure Λ} (h : Cut act dsk ear μ z back ν) :
    ∃ (D : Curve → Λ) (u v : Curve → ℕ → ℝ) (K : Λ → Measure Curve),
      Measurable D ∧ Measurable u ∧ Measurable v ∧ Measurable K ∧ μ.map D = ν ∧
      Given μ D id K ∧
      (∀ᵐ c ∂μ, Realized act dsk ear (D c)
        (if back then sSup (c.times z) else c.firstTime {z}) c (u c) (v c)) ∧
      ∀ᵐ L ∂ν, (∀ i, act L i = true → (dsk L i).marked ∧ (dsk L i).U ⊆ half) ∧
        iIndepFun (fun i : {i | act L i = true} => cutPiece u v i.val) (K L) ∧
        ∀ i, act L i = true → (K L).map (cutPiece u v i) = inChart (dsk L i).chart μ := by
  obtain ⟨D₀, u₀, v₀, hlaw, hu, hv, hreal, hcond⟩ := h
  obtain ⟨D, hDm, hDD⟩ : ∃ D : Curve → Λ, Measurable D ∧ D₀ =ᵐ[μ] D :=
    ⟨_, hlaw.1.measurable_mk, hlaw.1.ae_eq_mk⟩
  obtain ⟨u, hum, huu⟩ : ∃ u : Curve → ℕ → ℝ, Measurable u ∧ u₀ =ᵐ[μ] u :=
    ⟨_, hu.measurable_mk, hu.ae_eq_mk⟩
  obtain ⟨v, hvm, hvv⟩ : ∃ v : Curve → ℕ → ℝ, Measurable v ∧ v₀ =ᵐ[μ] v :=
    ⟨_, hv.measurable_mk, hv.ae_eq_mk⟩
  obtain ⟨K, hK, hG, hR⟩ := conditional_of_ae hcond hDm hDD
  have hmap : μ.map D = ν := (Measure.map_congr hDD).symm.trans hlaw.2
  have hreal' : ∀ᵐ c ∂μ, Realized act dsk ear (D c)
      (if back then sSup (c.times z) else c.firstTime {z}) c (u c) (v c) := by
    filter_upwards [hreal, hDD, huu, hvv] with c h1 h2 h3 h4
    exact realized_of_eq h1 h2 h3 h4
  refine ⟨D, u, v, K, hDm, hum, hvm, hK, hmap, hG, hreal', ?_⟩
  have hv' : ∀ᵐ c ∂μ, ∀ i, act (D c) i = true → (dsk (D c) i).marked ∧ (dsk (D c) i).U ⊆ half := by
    filter_upwards [hreal'] with c hc
    exact fun i hi => hc.1.1 i hi
  have hval := N17_2Cell.ae_valid hDm hK hG act hact dsk hdsk hv'
  have huv : ∀ᵐ c ∂μ, u₀ c = u c ∧ v₀ c = v c := by
    filter_upwards [huu, hvv] with c h1 h2
    exact ⟨h1, h2⟩
  have hker := ae_kernel hDm hK hG huv
  rw [← hmap]
  filter_upwards [hval, hker, hR] with L h1 h2 h3
  exact ⟨h1, product_congr h3 h2⟩

/-- The image of the chamber `D` in the chart of `C`. -/
def img (C D : Chamber) : Chamber := ⟨C.chart '' D.U, C.chart D.enter, C.chart D.leave⟩

/-- `N17_2Comp.inChart_comp` with the image chamber named. -/
theorem inChart_img {P : Measure Curve} (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) P = P)
    (htr : ∀ᵐ c ∂P, c.trace ⊆ closure half) {C D : Chamber} (hC : C.marked) (hCh : C.U ⊆ half)
    (hD : D.marked) (hDh : D.U ⊆ half) :
    (img C D).marked ∧ (img C D).U ⊆ half ∧
      inChart C.chart (inChart D.chart P) = inChart (img C D).chart P := by
  have hCc : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hC
  have hDc : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hD
  have hCp : pole ∉ C.U := fun h => N17_2Comp.pole_not_mem_half (hCh h)
  have hcomp := N17_2Comp.stripChart_comp hCp hCc hDc hDh
  have hsub : C.chart '' D.U ⊆ C.U :=
    (image_mono hDh).trans hCc.1.1.1.2.2.1.mapsTo.image_subset
  refine ⟨⟨_, hcomp⟩, hsub.trans hCh, ?_⟩
  rw [N17_2Comp.inChart_inChart htr hCc.1.1.2 hDc.1.1.2 (N17_2Comp.chart_mapsTo hDc hDh)]
  exact N17_2Chart.inChart_eq_of_stripChart hdil htr (fun h => hCp (hsub h)) hcomp
    (Classical.epsilon_spec
      (p := fun f => StripChart f (C.chart '' D.U) (C.chart D.enter) (C.chart D.leave))
      ⟨_, hcomp⟩)

/-- The law of a chart image is carried by `closure half`. -/
theorem ae_trace_inChart {D : Chamber} (hD : D.marked) (hDh : D.U ⊆ half) {μ : Measure Curve}
    (hμ : ∀ᵐ c ∂μ, c.trace ⊆ closure half) :
    ∀ᵐ c ∂inChart D.chart μ, c.trace ⊆ closure half := by
  have hDc : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hD
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hm := N17_2Chart.aemeasurable_map hK hDc.1.1.2 hμ
  show ∀ᵐ c ∂μ.map (fun c : Curve => c.map D.chart), c.trace ⊆ closure half
  rw [ae_map_iff hm (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet]
  filter_upwards [hμ] with c hc
  exact N17_2Comp.trace_map_subset hK hc hDc.1.1.2 (N17_2Comp.chart_mapsTo hDc hDh)
    isClosed_closure

/-- **The coupling of the pieces** from the induction hypothesis. -/
theorem marg_couple {μ₁ μ₂ : Measure Curve} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hdil₁ : ∀ a : ℝ, 0 < a → inChart (dilation a) μ₁ = μ₁)
    (hdil₂ : ∀ a : ℝ, 0 < a → inChart (dilation a) μ₂ = μ₂)
    (htr₁ : ∀ᵐ c ∂μ₁, c.trace ⊆ closure half) (htr₂ : ∀ᵐ c ∂μ₂, c.trace ⊆ closure half)
    {ε : ℝ} {m : ℕ}
    (ih : ∀ C : Chamber, C.marked → C.U ⊆ half →
      CoupledOn (N17_2Raw.E32 ε m) (inChart C.chart μ₁) (inChart C.chart μ₂))
    {C D : Chamber} (hC : C.marked) (hCh : C.U ⊆ half) (hD : D.marked) (hDh : D.U ⊆ half) :
    CoupledOn (pre (mapK C.chart) (N17_2Raw.E32 ε m)) (inChart D.chart μ₁)
      (inChart D.chart μ₂) := by
  have hCc : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hC
  have : IsProbabilityMeasure (inChart D.chart μ₁) := by
    unfold inChart
    infer_instance
  have : IsProbabilityMeasure (inChart D.chart μ₂) := by
    unfold inChart
    infer_instance
  obtain ⟨h1, h2, e₁⟩ := inChart_img hdil₁ htr₁ hC hCh hD hDh
  obtain ⟨-, -, e₂⟩ := inChart_img hdil₂ htr₂ hC hCh hD hDh
  refine lift (N17_2Raw.isClosed_E32 ε m).measurableSet (measurable_mapK hCc.1.1.2) ?_
  rw [← inChart_eq (ae_trace_inChart hD hDh htr₁), ← inChart_eq (ae_trace_inChart hD hDh htr₂),
    e₁, e₂]
  exact ih _ h1 h2

end IGBlueprint.Lib.N17_2Cut
