import IGBlueprint.Lib.N13_1FinXi

/-!
# Node 13.1: the weighted law of a pair of end segments

`U_eq`, `base_eq`: the two laws of the node, read in any pair of cut charts. `part_two`: the second part of the node,
up to the continuity of the density; there the weighted law is a constant times the reference law weighted by the
density.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_2Fin (Shp Vals turnV lamE upsE resB)
open IGBlueprint.Lib.N31_6 (start_part finish_part start_rev finish_rev start_join finish_join)
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Measure lemmas -/

theorem ac_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {L L' : Measure X} (h : L' ≪ L) {ξ : X → Y}
    (hξ : AEMeasurable ξ L) : L'.map ξ ≪ L.map ξ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply_of_aemeasurable hξ hA] at h0
  rw [Measure.map_apply_of_aemeasurable (hξ.mono_ac h) hA]
  exact h h0

/-- The image of a weighted law. -/
theorem map_weight {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {L : Measure X} {ξ : X → Y}
    (hξ : AEMeasurable ξ L) {q : X → ℝ≥0∞} (hq : AEMeasurable q L) {W d : Y → ℝ≥0∞} {b : ℝ≥0∞}
    (hW : AEMeasurable W (L.map ξ)) (hd : AEMeasurable d (L.map ξ)) (hL : ∀ᵐ x ∂L, q x * W (ξ x) = b * d (ξ x)) :
    ((L.withDensity q).map ξ).withDensity W = b • (L.map ξ).withDensity d := by
  have hac : L.withDensity q ≪ L := withDensity_absolutelyContinuous _ _
  have hξ' := hξ.mono_ac hac
  have hW' : AEMeasurable W ((L.withDensity q).map ξ) := hW.mono_ac (ac_map hac hξ)
  refine Measure.ext fun A hA => ?_
  rw [Measure.smul_apply, withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    ← lintegral_indicator hA, lintegral_map' (hW'.indicator hA) hξ', lintegral_map' (hd.indicator hA) hξ,
    smul_eq_mul, ← lintegral_const_mul'' (f := fun a => A.indicator d (ξ a)) _ ((hd.indicator hA).comp_aemeasurable hξ)]
  refine (lintegral_withDensity_eq_lintegral_mul₀ hq ((hW.indicator hA).comp_aemeasurable hξ)).trans ?_
  refine lintegral_congr_ae (hL.mono fun x hx => ?_)
  show q x * A.indicator W (ξ x) = b * A.indicator d (ξ x)
  by_cases h : ξ x ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, hx]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, mul_zero]

/-- A function continuous along sequences of a set of full measure is measurable. -/
theorem aem_of_seq {X : Type} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {f : X → ℝ}
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s) (hf : ∀ x ∈ s, ∀ y : ℕ → X, (∀ n, y n ∈ s) → Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => f (y n)) atTop (𝓝 (f x))) : AEMeasurable f μ := by
  set t := (toMeasurable μ sᶜ)ᶜ with ht
  have htm : MeasurableSet t := (measurableSet_toMeasurable _ _).compl
  have hts : t ⊆ s := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  have h0 : μ tᶜ = 0 := by rw [ht, compl_compl, measure_toMeasurable]; exact hs
  have hc : ContinuousOn f t := fun x hx => by
    refine tendsto_of_seq_tendsto fun y hy => ?_
    obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 hy
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    exact (tendsto_add_atTop_iff_nat (f := fun n => f (y n)) N).1 (hf x (hts hx) (fun n => y (n + N))
      (fun n => hts (hN _ (Nat.le_add_left _ _))) (h1.comp (tendsto_add_atTop_nat N)))
  have h1 := hc.aemeasurable (μ := μ) htm
  rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂μ, x ∈ t from h0)] at h1

/-! ### The laws in a pair of cut charts -/

theorem chart_scale {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {α : ℝ} (hα : 0 < α) {f g : SphereMap}
    (hf : ContinuousOn f (closure half)) (e : EqOn g (f ∘ aff α 0) (closure half)) :
    inChart g (chordal k (N61_1.wdil α⁻¹ w)) = inChart f (chordal k w) := by
  have hαi := inv_pos.2 hα
  have hd : ContinuousOn (dilation α⁻¹) (closure half) := by
    rw [N17_2Chart.dilation_eq]; exact (Emb.aff hαi 0).cont
  have hgc : ContinuousOn g (closure half) := (hf.comp (Emb.aff hα 0).cont (Emb.aff hα 0).maps).congr e
  have m1 := N14_1.aemeasurable_map_chordal hk hw hd
  have m2 := N14_1.aemeasurable_map_chordal hk (N61_1.ordered_wdil hαi hw) hgc
  unfold inChart
  rw [N61_1.chordal_wdil' hk hw hαi] at m2 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable m2 m1]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk hw] with x hx
  show (x.map (dilation α⁻¹)).map g = x.map f
  rw [N17_2Chart.dilation_eq, map_aff_map hx hαi hgc]
  refine N17_2Chart.map_congr hx fun p hp => ?_
  rw [Function.comp_apply, e ((Emb.aff hαi 0).maps hp), Function.comp_apply]
  exact congrArg f (congrFun (aff_inv' hα.ne') p)

theorem bare_wdil (α : ℝ) : N61_1.wdil α .bare = .bare := rfl

/-- The chord of the empty word is a middle curve. -/
theorem bare_mid {k : ℝ} (hk : ordinary k) : ∀ᵐ c ∂chordal k .bare, Middle c := by
  have hz : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  let S : Shp := ⟨fun _ => 0, fun _ => Fin.elim0, fun _ i => i.elim0, fun _ i => i.elim0⟩
  have h1 := ae_mid hk (S := S) (σ := fun _ _ => 0) fun _ _ => hz
  have h2 : chordal k (S.word fun _ _ => 0) = chordal k .bare := by
    rw [← tl_chordal hk.1 S (σ := fun _ _ => 0) fun _ => rfl]
    congr 1
  rwa [h2] at h1

theorem atBoth_scale {f g : SphereMap} {D : Word} {s : Side} (hO : Ok f s (lstB D s)) {a : ℝ} (ha : 0 < a)
    (hg : EqOn g (f ∘ aff a 0) (closure half)) :
    D.atBoth g s = (D.atBoth f s).map fun p => (a⁻¹ * p.1, p.2) := by
  rw [atBoth_eq, atBoth_eq, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
  exact ((hO i).1.scale ha hg).eq

namespace Two

variable {F A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}

theorem aem_xi (T : Two F e A B a b h₁ h₂ r₁ r₂) {L : Measure Curve} (hL : ∀ᵐ c ∂L, Middle c) :
    AEMeasurable (fun C : Curve => C.map B) L ∧ AEMeasurable e.attach (L.map fun C => C.map B) ∧
      AEMeasurable (fun C => e.attach (C.map B)) L := by
  have m1 : AEMeasurable (fun C : Curve => C.map B) L :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact T.fB.cont (hL.mono fun c hc => hc.1.2.2)
  have m2 : Measurable fun y : Curve => N1_1J.joinC (N1_1J.joinC (e.1, y.rev), e.2.rev) :=
    N1_1J.measurable_joinC.comp ((N1_1J.measurable_joinC.comp
      (measurable_const.prodMk N17_2Rev.continuous_rev.measurable)).prodMk measurable_const)
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  have hm : MeasurableSet {y : Curve | y.start = e.2.finish ∧ y.finish = e.1.finish} :=
    (N4_3Start.continuous_start.measurable (measurableSet_singleton _)).inter
      (N17_2Ends.continuous_finish.measurable (measurableSet_singleton _))
  have m3 : AEMeasurable e.attach (L.map fun C => C.map B) := by
    refine ⟨_, m2, ?_⟩
    have : ∀ᵐ y ∂L.map fun C => C.map B, y ∈ {y : Curve | y.start = e.2.finish ∧ y.finish = e.1.finish} := by
      refine (ae_map_iff m1 hm).2 (hL.mono fun C hC => ?_)
      obtain ⟨-, q2, q3, -, -⟩ := T.fB.path hC
      exact ⟨q2.trans T.B0, q3.trans T.B1⟩
    filter_upwards [this] with y hy
    have h1 : e.1.finish = y.rev.start := by rw [start_rev, hy.2]
    have h2 : (e.1.join y.rev).finish = e.2.rev.start := by rw [finish_join h1, finish_rev, start_rev, hy.1]
    rw [N1_1J.joinC_eq_join h1, N1_1J.joinC_eq_join h2]
    rfl
  exact ⟨m1, m3, m3.comp_aemeasurable m1⟩

/-- **The attached law in any pair of cut charts.** -/
theorem attach_eq {G : Channel} (hG : G.good) {n : ℝ} (he : e.inside G.region n) (hF : F '' half = G.region)
    (T : Two F e A B a b h₁ h₂ r₁ r₂) {k : ℝ} (hk : 0 < k) {w w' : Word} (hw : w.ordered)
    (hm : ∀ᵐ c ∂chordal k w, Middle c) (hs : ∀ β : ℝ, 0 < β → EqOn (G.chartB e) (B ∘ aff β 0) (closure half) →
      w' = N61_1.wdil β⁻¹ w) :
    G.attachLaw e k w' = (chordal k w).map fun C => e.attach (C.map B) := by
  obtain ⟨β, hβ, eB⟩ := (charts_rel hG he T hF).2
  unfold Channel.attachLaw chordIn
  rw [hs β hβ eB, chart_scale hk hw hβ T.fB.cont eB]
  obtain ⟨m1, m2, -⟩ := T.aem_xi hm
  exact AEMeasurable.map_map_of_aemeasurable m2 m1

theorem base_eq {G : Channel} (hG : G.good) {n : ℝ} (he : e.inside G.region n) (hF : F '' half = G.region)
    (T : Two F e A B a b h₁ h₂ r₁ r₂) {k : ℝ} (hk : ordinary k) :
    G.base k e = (chordal k .bare).map fun C => e.attach (C.map B) :=
  T.attach_eq hG he hF hk.1 N1_3.ordered_bare (bare_mid hk) fun _ _ _ => rfl

/-- The law of the middle piece. -/
def law (T : Two F e A B a b h₁ h₂ r₁ r₂) (k : ℝ) {S : Shp} (σ : Vals S) : Measure Curve :=
  chordal k (tl (T.S₂ S) (T.σ₂ σ))

theorem σ₂_ge {S : Shp} {σ : Vals S} (T : Two F e A B a b h₁ h₂ r₁ r₂) {k : ℝ} (hk : ordinary k)
    (hσ : ∀ s j, avoid k ≤ σ s j) : (∀ s j, avoid k ≤ T.σ₁ σ s j) ∧ ∀ s j, avoid k ≤ T.σ₂ σ s j := by
  have hz : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have h1 : ∀ s j, avoid k ≤ T.σ₁ σ s j := fun s j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hz
    · exact hσ s i
  refine ⟨h1, fun s j => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hz
  · exact h1 s.opp i.rev

theorem law_mid (T : Two F e A B a b h₁ h₂ r₁ r₂) {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S}
    (hσ : ∀ s j, avoid k ≤ σ s j) : ∀ᵐ c ∂T.law k σ, Middle c := by
  unfold law
  rw [tl_chordal hk.1 _ (T.σ₂_zero σ)]
  exact ae_mid hk (T.σ₂_ge hk hσ).2

theorem U_eq {G : Channel} (hG : G.good) {n : ℝ} (he : e.inside G.region n) (hF : F '' half = G.region)
    (T : Two F e A B a b h₁ h₂ r₁ r₂) {p : Profile} {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S}
    (hD : Dat F k (G.data p k) S σ) : G.U p k e = (T.law k σ).map fun C => e.attach (C.map B) := by
  refine T.attach_eq hG he hF hk.1 (tl_ordered _ _) (T.law_mid hk hD.ge) fun β hβ eB => ?_
  have h1 := T.fromB hD
  rw [← h1]
  exact congrArg₂ Word.mk (atBoth_scale (T.okB hD .left) hβ eB) (atBoth_scale (T.okB hD .right) hβ eB)

end Two

/-- A property of almost every point holds almost everywhere for the image law. -/
theorem ae_image {L : Measure Curve} [IsFiniteMeasure L] {ξ : Curve → Curve} (hξ : AEMeasurable ξ L) {q : Curve → Prop}
    (h : ∀ᵐ c ∂L, q (ξ c)) : ∀ᵐ x ∂L.map ξ, q x := by
  rw [Measure.map_congr hξ.ae_eq_mk]
  refine AeFactor.ae_map_of_ae hξ.measurable_mk ?_
  filter_upwards [h, hξ.ae_eq_mk] with c h1 h2
  rwa [← h2]

/-- A pair converges to itself. -/
theorem approaches_self (G : Channel) : G.approaches fun _ => G := by
  match G with
  | none => exact .of_forall fun _ => rfl
  | some s =>
    exact ⟨fun _ => s, .of_forall fun _ => rfl, (CurveMeas.directedLimit_iff _ _).2 tendsto_const_nhds,
      (CurveMeas.directedLimit_iff _ _).2 tendsto_const_nhds⟩

/-- **The second part of the node, for one pair of end segments.** -/
theorem part_two {G : Channel} (hG : G.good) {p : Profile} (hp : p.valid) (hw : p.one = none) {k : ℝ}
    (hk : ordinary k) {e : StubPair} {n : ℝ} (he : e.inside G.region n) :
    IsProbabilityMeasure (G.U p k e) ∧ IsProbabilityMeasure (G.base k e) ∧ (∀ᵐ x ∂G.base k e, G.admitted e n x) ∧
      0 < G.R p k e univ ∧ Equivalent (G.R p k e) (G.base k e) ∧
      proportional (G.R p k e) (weight (G.base k e) (G.density p k e)) ∧
      AEMeasurable (G.W p k e) (G.base k e) ∧ AEMeasurable (G.density p k e) (G.base k e) ∧
      G.U p k e ≪ G.base k e := by
  obtain ⟨a, b, h₁, h₂, r₁, r₂, T⟩ := exists_two hG he
  have hF := (fr_spec hG).img
  have hD := dat hp hw k hG
  set S := dS p hp G
  set σ := dV p hp k G
  have m0 := bare_mid hk
  have m3 := T.law_mid hk hD.ge
  have x0 := (T.aem_xi m0).2.2
  have x3 := (T.aem_xi m3).2.2
  have P0 : IsProbabilityMeasure (chordal k .bare) := StageLaw.isProbabilityMeasure_chordal hk.1 N1_3.ordered_bare
  have P3 : IsProbabilityMeasure (T.law k σ) := StageLaw.isProbabilityMeasure_chordal hk.1 (tl_ordered _ _)
  have hb := T.base_eq hG he hF hk
  have hu := T.U_eq hG he hF hk hD
  have PU : IsProbabilityMeasure (G.U p k e) := by rw [hu]; exact (Measure.isProbabilityMeasure_map_iff x3).2 P3
  have PB : IsProbabilityMeasure (G.base k e) := by rw [hb]; exact (Measure.isProbabilityMeasure_map_iff x0).2 P0
  have ha : ∀ᵐ x ∂G.base k e, G.admitted e n x := by
    rw [hb]
    exact ae_image (q := G.admitted e n) x0 (m0.mono fun C hC => (T.xi_adm hG he hF hC).1)
  have hself : ∀ x, G.admitted e n x → ∀ y : ℕ → Curve, (∀ i, G.admitted e n (y i)) → Tendsto y atTop (𝓝 x) →
      Tendsto (fun i => G.W p k e (y i)) atTop (𝓝 (G.W p k e x)) ∧
      Tendsto (fun i => G.density p k e (y i)) atTop (𝓝 (G.density p k e x)) := fun x hx y hy hl =>
    dens_lim hp hw k hx (U := fun _ => G) (f := fun _ => e) hy (approaches_self G) tendsto_const_nhds
      tendsto_const_nhds hl
  have aW : AEMeasurable (G.W p k e) (G.base k e) :=
    aem_of_seq (s := {x | G.admitted e n x}) ha fun x hx y hy hl => (hself x hx y hy hl).1
  have ad : AEMeasurable (G.density p k e) (G.base k e) :=
    aem_of_seq (s := {x | G.admitted e n x}) ha fun x hx y hy hl => (hself x hx y hy hl).2
  obtain ⟨c, hc, hm, hl⟩ := bare_law (S := T.S₂ S) (σ := T.σ₂ σ) hk (T.σ₂_ge hk hD.ge).2 (T.σ₂_zero σ) (T.σ₂_last σ)
  rw [← tl_chordal hk.1 _ (T.σ₂_zero σ)] at hl
  change T.law k σ = _ at hl
  have hac : G.U p k e ≪ G.base k e := by
    rw [hu, hb, hl]
    exact ac_map (withDensity_absolutelyContinuous _ _) x0
  have hR : G.R p k e = ENNReal.ofReal c • weight (G.base k e) (G.density p k e) := by
    unfold Channel.R weight
    rw [hu, hl, hb]
    refine map_weight x0 (hm.const_mul c).ennreal_ofReal (by rw [← hb]; exact aW.ennreal_ofReal)
      (by rw [← hb]; exact ad.ennreal_ofReal) (m0.mono fun C hC => ?_)
    rw [(T.weight_xi hG he hF hD hC).2, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hpos : ∀ᵐ x ∂G.base k e, 0 < G.density p k e x := ha.mono fun x hx => dens_pos hp hw k hx
  have hE : Equivalent (G.R p k e) (G.base k e) := by
    have h1 : weight (G.base k e) (G.density p k e) ≪ G.base k e := withDensity_absolutelyContinuous _ _
    have h2 : G.base k e ≪ weight (G.base k e) (G.density p k e) :=
      withDensity_absolutelyContinuous' ad.ennreal_ofReal
        (hpos.mono fun x hx => (ENNReal.ofReal_pos.2 hx).ne')
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    rw [hR]
    refine ⟨Measure.AbsolutelyContinuous.mk fun A _ hA => ?_, Measure.AbsolutelyContinuous.mk fun A _ hA => ?_⟩
    · rw [Measure.smul_apply, h1 hA, smul_zero]
    · rw [Measure.smul_apply, smul_eq_mul] at hA
      exact h2 ((mul_eq_zero.1 hA).resolve_left hc0)
  refine ⟨PU, PB, ha, ?_, hE, ⟨c.toNNReal, Real.toNNReal_pos.2 hc, hR⟩, aW, ad, hac⟩
  rw [pos_iff_ne_zero]
  intro h0
  have := hE.2 h0
  rw [PB.measure_univ] at this
  exact one_ne_zero this

end IGBlueprint.Lib.N13_1Fin
