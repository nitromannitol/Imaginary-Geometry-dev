import IGBlueprint.Lib.N23_1HarmonicRestart
import IGBlueprint.Lib.N23_1ObserverChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The angular target of a chart for any earlier component has finite
exterior access fiber and avoids the old tip, almost everywhere.
The exceptional countable points are determined by the exterior chart,
and angular diffuseness applies in the observer's own chart. -/
theorem ae_observer_finite_access {f g : SphereMap} {C U V : Region}
    (hC : IsClosed C) (hU : IsComp Cᶜ U) (hV : IsComp Cᶜ V)
    (hf : Extended f disc U) (hg : Extended g disc V)
    {p q : Sph} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) (w : ℝ) :
    ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn),
      g (cpt θ) ∉ U ∧ (accesses f (g (cpt θ))).Finite ∧ g (cpt θ) ≠ f (cpt w) := by
  have hUV : U ⊆ Cᶜ := by obtain ⟨x,hx,rfl⟩ := hU; exact connectedComponentIn_subset _ _
  have hVV : V ⊆ Cᶜ := by obtain ⟨x,hx,rfl⟩ := hV; exact connectedComponentIn_subset _ _
  have hF := ArcNonconstancy.mapsTo_of_isComp hC hU hf
  have hG := ArcNonconstancy.mapsTo_of_isComp hC hV hg
  let A := insert (f (cpt w)) {y | 3 ≤ (accesses f y).encard}
  have hA : A.Countable := (N1_4.countable_three_of_not_interlaced f
    (SectorSeparation.not_interlaced hf)).insert _
  have hAC : A ⊆ C := by
    intro y hy
    rcases hy with rfl | hy
    · exact hF (SectorSeparation.cpt_mem_unitCircle w)
    · obtain ⟨z,hz⟩ : (accesses f y).Nonempty := encard_pos.1
        ((by decide : (0 : ℕ∞) < 3).trans_le hy)
      exact hz.2 ▸ hF hz.1
  have hn (y : Sph) (hy : y ∈ C) : y ∉ V := fun h => hVV h hy
  have hnull := volume_countable_boundary hg (hn p hp) (hn q hq) hpq hA
    (fun y hy => hn y (hAC hy))
  have hae : ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn), g (cpt θ) ∉ A := by
    apply measure_eq_zero_iff_ae_notMem.1
    change volume.restrict (Icc (0 : ℝ) fullTurn) {θ | g (cpt θ) ∈ A} = 0
    rw [Measure.restrict_apply' measurableSet_Icc]
    refine le_antisymm ?_ bot_le
    rw [← hnull]
    apply measure_mono
    intro θ hθ
    exact ⟨hθ.2,hθ.1⟩
  filter_upwards [hae] with θ hθ
  refine ⟨fun h => hUV h (hG (SectorSeparation.cpt_mem_unitCircle θ)),
    encard_lt_top_iff.1 ((lt_of_not_ge fun h => hθ (mem_insert_of_mem _ h)).trans
      (by decide : (3 : ℕ∞) < ⊤)),fun he => hθ (he ▸ mem_insert _ _)⟩

/-- Borel avoidance of angular targets in a possibly different observer
chart, while the continuation uses the actual exterior chart. -/
def observedAvoid (F G : CutRecord × ℂ → Sph) : Set (CutRecord × Angle) :=
  {b | ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn),
    observeTarget G (b,θ) ∉ futureTargetHit F}

theorem measurableSet_observedAvoid {F G : CutRecord × ℂ → Sph} (hF : Measurable F)
    (hG : Measurable G) : MeasurableSet (observedAvoid F G) := by
  have he : observedAvoid F G =
      {b | (volume.restrict (Icc (0 : ℝ) fullTurn)) ((fun θ => (b,θ)) ⁻¹'
        (observeTarget G ⁻¹' futureTargetHit F)) = 0} := by
    ext b
    exact measure_eq_zero_iff_ae_notMem.symm
  rw [he]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left
    (measurable_observeTarget hG (measurableSet_futureTargetHit hF))) measurable_const

theorem ae_observedAvoid_one {F G : CutRecord × ℂ → Sph} (hF : Measurable F)
    (hG : Measurable G) {a : PlaneRay} {ρ s q μ : ℝ} (hg : a.generated)
    (hread : ∀ z ∈ closure D, F (a.record ρ s,z) = a.inv s (pt z))
    (hn : a.η s ≠ 0) (hq : flowing q) (hρ : -2 < ρ) {x : ℝ}
    (hx : x ∈ Icc 0 (2*π)) {g : SphereMap} {V : Region}
    (hV : IsComp (pt '' a.trace s)ᶜ V) (hchart : Extended g disc V)
    (hobs : ∀ z ∈ closure D, G (a.record ρ s,z) = g (pt z)) :
    ∀ᵐ r ∂OneRadial q ρ μ (a.w s) x, (a.record ρ s,r.W) ∈ observedAvoid F G := by
  have hf : Extended (a.inv s) disc (a.domain s) := (N24_5Ray.atTip_of_generated hg s).1.1
  have hU : IsComp (pt '' a.trace s)ᶜ (a.domain s) :=
    ⟨pole,fun ⟨z,_,he⟩ => OnePoint.coe_ne_infty z he,rfl⟩
  have hC := (prefix_continuum hg s hn).1.isClosed
  have h0 : pt 0 ∈ pt '' a.trace s := mem_image_of_mem pt (mem_insert _ _)
  have ht : pt (a.η s) ∈ pt '' a.trace s := mem_image_of_mem pt
    (mem_insert_of_mem _ ⟨s,mem_Iic.2 le_rfl,rfl⟩)
  have hne : pt 0 ≠ pt (a.η s) := fun he => hn (OnePoint.coe_injective he).symm
  have hav := ae_observer_finite_access hC hU hV hf hchart h0 ht hne (a.w s)
  let ν := volume.restrict (Icc (0 : ℝ) fullTurn)
  let L := OneRadial q ρ μ (a.w s) x
  letI : IsProbabilityMeasure L := N20_1G.prob hρ hx
  have hcond : ∀ᵐ θ ∂ν, ∀ᵐ r ∂L, observeTarget G ((a.record ρ s,r.W),θ) ∉ futureTargetHit F := by
    filter_upwards [hav] with θ hθ
    have hθD : cis θ ∈ closure D := N20_2.mem_closure_D (by rw [cis,Complex.norm_exp_ofReal_mul_I])
    have hp0 : a.inv s (cpt (a.w s)) ≠ g (cpt θ) := Ne.symm hθ.2.2
    filter_upwards [ae_chart_avoids_finite_access hf hθ.1 hθ.2.1 hq hρ hx hp0,
      N20_1G.good (μ := μ) (w := a.w s) hq.1 hρ hx] with r hr hgood
    intro h
    change ((a.record ρ s,r.W),G (a.record ρ s,cis θ)) ∈ futureTargetHit F at h
    rw [hobs _ hθD] at h
    obtain ⟨t,ht⟩ := (futureTargetHit_iff hg hread hgood.2.2.1 hgood.2.1 hgood.1 _).1 h
    exact hr t ht
  have hp : MeasurableSet {b : ℝ × Radial |
      observeTarget G ((a.record ρ s,b.2.W),b.1) ∉ futureTargetHit F} :=
    ((measurable_observeTarget hG).comp
      ((measurable_const.prodMk (N20_1R.measurable_W.comp measurable_snd)).prodMk measurable_fst))
      (measurableSet_futureTargetHit hF).compl
  exact (Measure.ae_ae_comm hp).1 hcond

theorem ae_observedAvoid_recip {F G : CutRecord × ℂ → Sph} (hF : Measurable F)
    (hG : Measurable G) {a : PlaneRay} {ρ s q μ : ℝ} (hg : a.generated)
    (hread : ∀ z ∈ closure D, F (a.record ρ s,z) = a.inv s (pt z))
    (hn : a.η s ≠ 0) (hq : flowing q) (hρ : -2 < ρ)
    (hx : a.v s+2*π-a.w s ∈ Icc 0 (2*π)) {g : SphereMap} {V : Region}
    (hV : IsComp (pt '' a.trace s)ᶜ V) (hchart : Extended g disc V)
    (hobs : ∀ z ∈ closure D, G (a.record ρ s,z) = g (pt z)) :
    ∀ᵐ r ∂radial q μ (a.initial ρ s), (a.record ρ s,r.W) ∈ observedAvoid F G := by
  let A : Set Angle := (fun W => (a.record ρ s,W)) ⁻¹' observedAvoid F G
  have hAm : MeasurableSet A := measurable_prodMk_left (measurableSet_observedAvoid hF hG)
  have h1 : ∀ᵐ W ∂(OneRadial q ρ μ (a.w s) (a.v s+2*π-a.w s)).map Radial.W, W ∈ A :=
    (ae_map_iff N20_1R.measurable_W.aemeasurable hAm).2
      (ae_observedAvoid_one hF hG hg hread hn hq hρ hx hV hchart hobs)
  rw [← N20_1R.REC q ρ μ (a.w s) (a.v s) hρ hx] at h1
  exact ae_of_ae_map N20_1R.measurable_W.aemeasurable h1

/-- At each fixed observer and cut, the actual conditional continuation
misses angular-almost-every boundary value of some extended chart of
that observer's past component. -/
theorem ae_observer_harmonicAvoid {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    {P : Measure PlaneRay} (hP : PlaneLaw q ρ μ P)
    (hn : ∀ᵐ a ∂P, ∀ t : ℝ, a.η t ≠ 0) (o : ℂ) (s : ℝ) :
    ∀ᵐ a ∂P, o ∉ a.trace s →
      ∃ f : SphereMap, Extended f disc (connectedComponentIn (pt '' a.trace s)ᶜ (pt o)) ∧
        ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn),
          ∀ t : ℝ≥0, pt (a.η (s+t)) ≠ f (cpt θ) := by
  letI := hP.1
  obtain ⟨F,hF,hread⟩ := exists_record_chart s
  obtain ⟨G,hG,hobs⟩ := exists_observer_chart o s
  let E : Set (CutRecord × Radial) :=
    {b | b.1 ∈ offPast o s → (b.1,b.2.W) ∈ observedAvoid F G}
  have hE : MeasurableSet E := by
    have he : E = (Prod.fst ⁻¹' offPast o s)ᶜ ∪
        ((fun b : CutRecord × Radial => (b.1,b.2.W)) ⁻¹' observedAvoid F G) := by
      ext b
      simp [E,imp_iff_not_or]
    rw [he]
    exact (measurable_fst (measurableSet_offPast o s)).compl.union
      ((measurable_fst.prodMk (N20_1R.measurable_W.comp measurable_snd)) (measurableSet_observedAvoid hF hG))
  let R : PlaneRay → CutRecord := fun a => a.record ρ s
  let K : CutRecord → Measure Radial := fun b => radial q (-μ) b.2.2
  have hGiven : Given P R (fun a => a.inward s) K := (hP.2.2 s).2.2
  have hcond : ∀ᵐ a ∂P, ∀ᵐ r ∂K (R a), (R a,r) ∈ E := by
    filter_upwards [hP.2.1,hn] with a hg hna
    by_cases ho : o ∈ a.trace s
    · exact ae_of_all _ fun r he => False.elim (((mem_offPast_iff hg.1 o ρ s).1 he) ho)
    · obtain ⟨g,hchart,hchartRead⟩ := hobs a hg.1 (hna s) ho ρ
      have hV : IsComp (pt '' a.trace s)ᶜ (connectedComponentIn (pt '' a.trace s)ᶜ (pt o)) :=
        ⟨pt o,fun ⟨z,hz,he⟩ => ho (OnePoint.coe_injective he ▸ hz),rfl⟩
      have hX := ((hg.1 s).2.2.2 s le_rfl).1
      have hx : a.v s+2*π-a.w s ∈ Icc 0 (2*π) := by
        unfold PlaneRay.v
        unfold fullTurn at hX
        constructor <;> linarith [hX.1,hX.2]
      exact (ae_observedAvoid_recip hF hG hg.1 (hread a hg.1 ρ) (hna s) hq hρ hx hV
        hchart hchartRead).mono fun r hr _ => hr
  have hactual := ae_of_given_on_samples hGiven hE hcond
  filter_upwards [hactual,hP.2.1,hn] with a ha hg hna
  intro ho
  obtain ⟨g,hchart,hchartRead⟩ := hobs a hg.1 (hna s) ho ρ
  refine ⟨g,hchart,?_⟩
  obtain ⟨hc,hv,hl⟩ := N29_1.inward_good_at hg.1 s
  have hA : (a.record ρ s,(a.inward s).W) ∈ observedAvoid F G :=
    ha ((mem_offPast_iff hg.1 o ρ s).2 ho)
  filter_upwards [hA] with θ hθ
  have hθD : cis θ ∈ closure D := N20_2.mem_closure_D (by rw [cis,Complex.norm_exp_ofReal_mul_I])
  intro t ht
  have hstep := ((hg.1 (s+(t : ℝ))).2.2.2 s (by linarith [t.2])).2.2.2 t le_rfl
  apply hθ
  change ((a.record ρ s,(a.inward s).W),G (a.record ρ s,cis θ)) ∈ futureTargetHit F
  rw [hchartRead _ hθD]
  exact (futureTargetHit_iff hg.1 (hread a hg.1 ρ) hc hv hl _).2 ⟨t,hstep.2.1.trans ht⟩

end IGBlueprint.Lib.N23_1
