import IGBlueprint.Lib.N47_2FinLawOut
import IGBlueprint.Lib.N47_2FinLawTwr
import IGBlueprint.Lib.N21_1PairRecordCode
import IGBlueprint.Lib.N43_3FinMeaA

/-!
# Node 47.2, step `LawStep`: the assembly

**`lawStep_of : FixStep → MeaStep → OutStep → LawStep`**. `tip_data`: the slit as one observation, with the law of the field at the tip.
`good_ae`: the good law at almost every tip, given the slit and the walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N42_1Fin (Skel Same Inv fib gfld gfld_live prob_law)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

variable {K : ℝ} {w : Word} {d : Candidate}

/-- The slit as a function of the field in which it runs. -/
abbrev run0 (d : Candidate) (K : ℝ) (w : Word) (h : HField) : Outward := Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h

/-- The law of the field in which the slit runs. -/
abbrev law0 (d : Candidate) (K : ℝ) (w : Word) : Measure HField := ((d.profile K w).moved d.x).law

/-- One observation of the slit, with what is read from it. -/
structure Data (K : ℝ) (w : Word) (d : Candidate) {C : Type} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] (e : HField → C)
    (Φ : C → Skel) (γ : WordLog → C) (y : HField → HField) (W : HField → Curve × Curve) (p : C → Word × ℝ)
    [IsFiniteMeasure (law0 d K w)] : Prop where
  me : Measurable e
  mγ : Measurable γ
  my : Measurable y
  mW : Measurable W
  mp : Measurable p
  ml : NullMeasurableSet {c | (Φ c).done = false} ((law0 d K w).map e)
  mt : NullMeasurableSet {h | (run0 d K w h).insideTip} (law0 d K w)
  same : ∀ᵐ h ∂law0 d K w, Same (run0 d K w h) ((Φ (e h)).out h) ∧ e h = γ (run0 d K w h).log ∧
    p (e h) = ((run0 d K w h).state.w, (run0 d K w h).state.last) ∧ ((run0 d K w h).state.done = false → y h = (run0 d K w h).state.h ∧
      W h = wks K ((run0 d K w h).stepMean (dual K)) (run0 d K w h).state.h ∧ ((run0 d K w h).stepMean (dual K)).permits (dual K) tipPlan)
  law : ∀ᵐ h ∂law0 d K w, (Φ (e h)).done = false → condDistrib y e (law0 d K w) (e h) = (tipB K (p (e h))).law

theorem tip_data [StandardBorelSpace HField] [IsProbabilityMeasure (law0 d K w)] (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (_ : Nonempty C) (e : HField → C) (Φ : C → Skel) (γ : WordLog → C)
      (y : HField → HField) (W : HField → Curve × Curve) (p : C → Word × ℝ), Data K w d e Φ γ y W p := by
  have hk := dual_flowing hK
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hne : Nonempty C := ⟨e 0⟩
  have hG := slit_permits hK hw hd
  have hside : ∀ s : Side, ∀ᵐ h ∂law0 d K w, (run0 d K w h).state.done = false →
      ((run0 d K w h).stepMean (dual K)).permits (dual K) [foreverTurn s.θ s] :=
    fun s => hG.mono fun h h1 h2 => permits_mono (h1 h2) (side_sub s)
  have hW := (aem_walk hk (side_valid .left) hI (hside .left)).prodMk (aem_walk hk (side_valid .right) hI (hside .right))
  have hE := inv_live hI
  have hy := hI.mo.fld
  have hpm := hI.mo.w.prodMk hI.mo.last
  -- the word at the tip
  obtain ⟨p, hp, -, hpe⟩ := AeFactor.ae_factor (P := law0 d K w) hI.md hpm.measurable_mk (ψ := fun c => ((Φ c).w, (Φ c).l)) (by
    filter_upwards [hI.same, hpm.ae_eq_mk] with h a1 a2
    rw [← a2]
    exact Prod.ext a1.w a1.l)
  -- the end of the program
  classical
  obtain ⟨q, hq, hqe, -⟩ := AeFactor.ae_factor (P := law0 d K w) hI.md hI.mo.done.measurable_mk (ψ := fun c => (Φ c).done) (by
    filter_upwards [hI.same, hI.mo.done.ae_eq_mk] with h a1 a2
    rw [← a2]
    exact a1.done)
  have hml : NullMeasurableSet {c | (Φ c).done = false} ((law0 d K w).map e) := by
    refine ((hq (measurableSet_singleton false)).nullMeasurableSet (μ := (law0 d K w).map e)).congr ?_
    filter_upwards [hqe] with c a1
    refine propext ?_
    show q c = false ↔ (Φ c).done = false
    rw [a1]
  have hmt : NullMeasurableSet {h | (run0 d K w h).insideTip} (law0 d K w) := by
    have h1 := (aemeasurable_const (b := ())).prodMk hI.mo.past
    have h2 : AEMeasurable (fun h => ((run0 d K w h).state.past.finish, (run0 d K w h).log)) (law0 d K w) :=
      (N43_3Fin.measurable_finish.comp_aemeasurable hI.mo.past).prodMk hI.mo.log
    exact h2.nullMeasurableSet_preimage meas_tipSet
  have hyh : ∀ᵐ h ∂law0 d K w, (run0 d K w h).state.done = false → hy.mk _ h = (run0 d K w h).state.h := by
    filter_upwards [hy.ae_eq_mk] with h a1 a2
    rw [← a1]; exact gfld_live a2
  refine ⟨C, m1, m2, hne, e, Φ, γ, hy.mk _, hW.mk _, p, hI.md, hI.mγ, hy.measurable_mk, hW.measurable_mk, hp, hml, hmt, ?_, ?_⟩
  · filter_upwards [hI.same, hI.read, hpe, hpm.ae_eq_mk, hyh, (ae_restrict_iff'₀ hE).1 hW.ae_eq_mk, hG] with h a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, by rw [← a3, ← a4], fun hl => ⟨a5 hl, (a6 hl).symm, a7 hl⟩⟩
  · have e1 := condDistrib_comp (μ := law0 d K w) hI.md.aemeasurable aemeasurable_id hy.measurable_mk
    have e1' := ae_of_ae_map hI.md.aemeasurable e1
    filter_upwards [e1', N21_1Pair.condDistrib_id_eq_condExpKernel (P := law0 d K w) hI.md, inv_fiber hk.1 hI, hI.same, hpe, hpm.ae_eq_mk,
      CondKernelAe.ae_ae_condExpKernel (m := observed e) hyh] with h a1 a2 a3 a4 a5 a6 a7 hl
    obtain ⟨b1, b2, b3, b4⟩ := a3 (a4.done.trans hl)
    simp only [Function.comp_id] at a1
    rw [a1, Kernel.map_apply _ hy.measurable_mk, a2, show tipB K (p (e h)) = (run0 d K w h).stepMean (dual K) by
      rw [← a5, ← a6]; rfl, ← b4]
    refine Measure.map_congr ?_
    filter_upwards [a7, b1] with h' c1 c2
    have c3 : (run0 d K w h').state.done = false := c2.done.trans hl
    rw [c1 c3, c2.h c3]; rfl

/-- An almost sure property passes to the law of the observation. -/
theorem ae_map_of_ae' {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω}
    [IsFiniteMeasure P] {q : Ω → C} (hq : AEMeasurable q P) {p : C → Prop} (h : ∀ᵐ ω ∂P, p (q ω)) : ∀ᵐ x ∂P.map q, p x := by
  rw [Measure.map_congr hq.ae_eq_mk]
  refine AeFactor.ae_map_of_ae hq.measurable_mk ?_
  filter_upwards [h, hq.ae_eq_mk] with ω a1 a2
  rw [← a2]; exact a1

variable {C : Type} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {e : HField → C} {Φ : C → Skel} {γ : WordLog → C}
  {y : HField → HField} {W : HField → Curve × Curve} {p : C → Word × ℝ}

/-- **The good law at almost every tip, given the slit and the walks.** -/
theorem good_ae [StandardBorelSpace HField] [IsProbabilityMeasure (law0 d K w)] (hF : FixStep) (hM : MeaStep) (hK : 4 < K)
    (hD : Data K w d e Φ γ y W p) :
    ∀ᵐ h ∂law0 d K w, (Φ (e h)).done = false →
      GoodAt K (p (e h)) (W h).1 (W h).2 (condDistrib y (fun h => (e h, W h)) (law0 d K w) (e h, W h)) := by
  have hV : Measurable fun h => (e h, W h) := hD.me.prodMk hD.mW
  have hlive : ∀ᵐ c ∂(law0 d K w).map e, (Φ c).done = false →
      condDistrib y e (law0 d K w) c = (tipB K (p c)).law ∧ (tipB K (p c)).permits (dual K) tipPlan := by
    refine AeFactor.ae_map_of_ae hD.me ?_
    filter_upwards [hD.law, hD.same] with h a1 a2 hl
    refine ⟨a1 hl, ?_⟩
    have a3 := (a2.2.2.2 (a2.1.done.trans hl)).2.2
    rw [show tipB K (p (e h)) = (run0 d K w h).stepMean (dual K) by rw [a2.2.2.1]; rfl]
    exact a3
  have hpair := pair_fibre (P := law0 d K w) hD.me hD.mW hD.my (live := fun c => (Φ c).done = false) (f := fun c => wks K (tipB K (p c))) (by
    filter_upwards [hD.same] with h a2 hl
    obtain ⟨a3, a4, -⟩ := a2.2.2.2 (a2.1.done.trans hl)
    rw [a4, a3, show tipB K (p (e h)) = (run0 d K w h).stepMean (dual K) by rw [a2.2.2.1]; rfl])
  refine tower (P := law0 d K w) (p := fun x => (Φ x.1).done = false → GoodAt K (p x.1) x.2.1 x.2.2
    (condDistrib y (fun h => (e h, W h)) (law0 d K w) x)) hD.me hD.mW hD.my ?_ ?_
  · have h1 := hM K hK (X := C × (Curve × Curve)) (fun x => p x.1) (fun x => x.2.1) (fun x => x.2.2) (hD.mp.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) (condDistrib y (fun h => (e h, W h)) (law0 d K w)) inferInstance
      ((law0 d K w).map fun h => (e h, W h)) inferInstance
    have h2 : NullMeasurableSet {x : C × (Curve × Curve) | (Φ x.1).done = false} ((law0 d K w).map fun h => (e h, W h)) := by
      refine hD.ml.preimage ⟨measurable_fst, ?_⟩
      rw [Measure.map_map measurable_fst hV]; exact Measure.AbsolutelyContinuous.rfl
    refine (h2.compl.union h1).congr (Eventually.of_forall fun x => propext ?_)
    exact ⟨fun h h3 => h.resolve_left fun h4 => h4 h3, fun h => (em _).elim (fun h3 => Or.inr (h h3)) Or.inl⟩
  · filter_upwards [hlive, hpair] with c a1 a2 θ hθ hθe hpr
    by_cases hl : (Φ c).done = false
    · obtain ⟨b1, b2⟩ := a1 hl
      have hvb : (tipB K (p c)).valid := tipSteps_valid _ _
      have b3 := aem_wks hK hvb b2
      rw [← b1] at b3
      obtain ⟨b4, b5⟩ := a2 hl b3
      rw [b4, b5, b1] at hpr
      have hPb : IsProbabilityMeasure (tipB K (p c)).law := prob_law (dual_flowing hK) hvb
      have b6 := hF K (p c) hK b2 θ hθ hpr
      rw [b5, b1]
      rw [b1] at b3
      refine (ae_map_of_ae' (p := fun g : Curve × Curve => GoodAt K (p c) g.1 g.2 (θ g)) b3 b6).mono fun g h1 _ => ?_
      rw [hθe] at h1; exact h1
    · exact Eventually.of_forall fun g h => absurd h hl

theorem seen_sub {f : SphereMap} {q : Curve} : N42_1Fin.Seen f q ⊆ closure half := by
  rintro r (h | rfl | rfl | ⟨s, x, -, rfl, -⟩)
  · exact subset_closure h
  · exact N1_1.pole_mem_closure_half
  · exact N7_3Fin.realPt_mem 0
  · exact N7_3Fin.realPt_mem x

/-- Under the conditional law of the sample given `V`, the observation is fixed and almost sure properties hold. -/
theorem fix_ae {Ω S : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → S} (hV : Measurable V) {r : Ω → Prop} (hr : ∀ᵐ ω ∂P, r ω) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condDistrib id V P (V ω₀), r ω ∧ V ω = V ω₀ := by
  let _ := upgradeStandardBorel S
  filter_upwards [N21_1Pair.condDistrib_id_eq_condExpKernel (P := P) hV, CondKernelAe.ae_ae_condExpKernel (m := observed V) hr,
    InteractingSLE.Sec7.Aux122Disint.ae_ae_condExpKernel_eq (P := P) (measurable_iff_comap_le.1 hV) (comap_measurable V)] with ω₀ a1 a2 a3
  rw [a1]
  exact a2.and a3

/-- **The step from its pieces.** -/
theorem lawStep_of (hF : FixStep) (hM : MeaStep) (hO : OutStep) : LawStep := by
  intro h42 K w u d hK hw hu hd
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have hP0 : IsProbabilityMeasure (law0 d K w) := prob_law hk hb
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨C, m1, m2, m3, e, Φ, γ, y, W, p, hD⟩ := tip_data (w := w) hK hw hd
  obtain ⟨hs, hsm⟩ := slit_law (K := K) (by linarith) hw.1.1 d hd.1 hd.2.1
  have hsm' : (w.field K).map (slitField d K) = law0 d K w := hsm
  have hV0 : Measurable fun h => (e h, W h) := hD.me.prodMk hD.mW
  set V : HField → C × (Curve × Curve) := fun g => (e (slitField d K g), W (slitField d K g)) with hVd
  have hV : Measurable V := hV0.comp hs
  have hY : Measurable fun g => y (slitField d K g) := hD.my.comp hs
  have hsame := slit_ae hK hw hd hD.same
  have hst := slit_ae hK hw hd (slit_state hK hw hd)
  obtain ⟨q, hq, hOut⟩ := hO h42 K w u d hK hw hu hd
  have hav : NullMeasurableSet {g | d.available K w g} (w.field K) :=
    hD.mt.preimage (f := slitField d K) ⟨hs, by rw [hsm']⟩
  -- the good law, for the sample itself
  have hgood : ∀ᵐ g ∂w.field K, (Φ (V g).1).done = false →
      GoodAt K (p (V g).1) (V g).2.1 (V g).2.2 ((condDistrib id V (w.field K) (V g)).map fun g => y (slitField d K g)) := by
    have e1 := condDistrib_map (ν := w.field K) (f := slitField d K) (X := fun h => (e h, W h)) (Y := y) hV0.aemeasurable hD.my.aemeasurable
      hs.aemeasurable
    simp only [hsm'] at e1
    have e2 := condDistrib_comp (μ := w.field K) hV.aemeasurable aemeasurable_id hY
    filter_upwards [slit_ae hK hw hd (good_ae hF hM hK hD), ae_of_ae_map hV.aemeasurable e1, ae_of_ae_map hV.aemeasurable e2] with g a1 a2 a3 hl
    have a4 := a1 hl
    simp only [Function.comp_id] at a3
    rw [Kernel.map_apply _ hY] at a3
    have a5 : condDistrib y (fun h => (e h, W h)) (law0 d K w) (V g) =
        (condDistrib id V (w.field K) (V g)).map fun g => y (slitField d K g) := by
      rw [← a3]; exact a2
    rw [← a5]; exact a4
  -- the graph laws
  have hgraph : ∀ᵐ g₀ ∂w.field K, d.available K w g₀ →
      N47_2Fin.componentGraphs K w u (d.banks K w u g₀) (N47_2Fin.cut d K w u) (condDistrib id V (w.field K) (V g₀)) := by
    have hall : ∀ᵐ g ∂w.field K, q g ∧ (d.available K w g → (d.slit K w g).state.done = false) ∧
        (Same (d.slit K w g) ((Φ (V g).1).out (slitField d K g)) ∧ (V g).1 = γ (d.slit K w g).log ∧
          p (V g).1 = ((d.slit K w g).state.w, (d.slit K w g).state.last) ∧ ((d.slit K w g).state.done = false →
            y (slitField d K g) = (d.slit K w g).state.h ∧ (V g).2 = (d.walks K w g .left, d.walks K w g .right))) := by
      filter_upwards [hq, hsame, hst] with g a1 a2 a3
      exact ⟨a1, fun h => live_of_available (K := K) (w := w) a3 h, a2.1, a2.2.1, a2.2.2.1, fun hl => ⟨(a2.2.2.2 hl).1, (a2.2.2.2 hl).2.1⟩⟩
    filter_upwards [hall, fix_ae hV hall, hgood] with g₀ ⟨a1, a2, a3, a4, a5, a6⟩ b1 b2 ha
    have hl := a2 ha
    obtain ⟨-, c2⟩ := a6 hl
    have hnear : ∀ᵐ g ∂condDistrib id V (w.field K) (V g₀), q g ∧ Near d K w g₀ g ∧ y (slitField d K g) = (d.slit K w g).state.h := by
      filter_upwards [b1] with g ⟨⟨f1, f2, f3, f4, f5, f6⟩, f7⟩
      rw [f7] at f3 f5 f6
      have hl' : (d.slit K w g).state.done = false := f3.done.trans (a3.done.symm.trans hl)
      obtain ⟨f8, f9⟩ := f6 hl'
      rw [c2] at f9
      refine ⟨f1, ⟨?_, f3.f.trans a3.f.symm, f3.q.trans a3.q.symm, f3.w.trans a3.w.symm, f3.l.trans a3.l.symm, funext fun s => ?_⟩, f8⟩
      · show (d.slit K w g).insideTip
        rw [← mem_tipSet, f3.q.trans a3.q.symm, f3.log.trans a3.log.symm]
        exact mem_tipSet.2 ha
      · cases s
        · exact (congrArg Prod.fst f9).symm
        · exact (congrArg Prod.snd f9).symm
    refine hOut g₀ ha a1 _ inferInstance (hnear.mono fun g h => ⟨h.1, h.2.1⟩) (hY.aemeasurable.congr (hnear.mono fun g h => h.2.2)) ?_
    have b3 := b2 (a3.done.symm.trans hl)
    rw [a5, c2] at b3
    rwa [Measure.map_congr (show (fun g => y (slitField d K g)) =ᵐ[condDistrib id V (w.field K) (V g₀)] fun g => (d.slit K w g).state.h from
      hnear.mono fun g h => h.2.2)] at b3
  -- the observed data
  have hu' : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  obtain ⟨-, -, h2⟩ := h42 K w disc _ _ d.e (roundIn Complex.I) d.x d.plan hK hw.1 (strip_roundIn hu') hd.1 hd.2.1
    (fun _ => hw) hd.2.2.1 hd.2.2.2
  have hI : AEMeasurable (fun g => (d.slit K w g).info) ((w.field K).restrict {g | d.available K w g}) := measurable_fst.comp_aemeasurable h2.1
  have hplace := placeStep d u hu hd.1 hd.2.1
  have hall : ∀ᵐ g ∂w.field K, d.available K w g → N42_1Fin.Geo (d.slit K w g).state.chart (d.slit K w g).state.past ∧
      (∀ s, (d.walks K w g s).trace ⊆ N42_1Fin.Seen (d.slit K w g).state.chart (d.slit K w g).state.past) ∧
      Same (d.slit K w g) ((Φ (V g).1).out (slitField d K g)) ∧ (V g).1 = γ (d.slit K w g).log ∧
        (V g).2 = (d.walks K w g .left, d.walks K w g .right) := by
    filter_upwards [hsame, hst, slitStep K w d hK hw hd, walkStep h42 K w d hK hw hd] with g a2 a3 a4 a5 ha
    have hl := live_of_available (K := K) (w := w) a3 ha
    have h3 := band_seen (a5 ha).2.2 (a4 ha).off
    refine ⟨(a4 ha).geo, fun s => ?_, a2.1, a2.2.1, (a2.2.2.2 hl).2.1⟩
    cases s
    · exact subset_union_left.trans (subset_union_right.trans h3)
    · exact subset_union_right.trans (subset_union_right.trans h3)
  have hallA := (ae_restrict_iff'₀ hav).2 hall
  have hB : AEMeasurable (fun g => d.banks K w u g) ((w.field K).restrict {g | d.available K w g}) := by
    refine aemeasurable_pi_iff.2 fun s => ?_
    have hwk : AEMeasurable (fun g => d.walks K w g s) ((w.field K).restrict {g | d.available K w g}) := by
      cases s
      · exact (hV.snd.fst.aemeasurable).congr (hallA.mono fun g h => congrArg Prod.fst h.2.2.2.2)
      · exact (hV.snd.snd.aemeasurable).congr (hallA.mono fun g h => congrArg Prod.snd h.2.2.2.2)
    refine N42_1Fin.aemeasurable_mapCurve (F := fun g => d.chart K w u g) ?_ (fun r hr => ?_) hwk ?_
    · filter_upwards [hallA] with g h
      exact hplace.1.comp h.1.cont fun r hr => h.1.maps hr
    · have h3 : AEMeasurable (fun g => (d.slit K w g).state.chart r) ((w.field K).restrict {g | d.available K w g}) := by
        have h4 := (measurable_pi_apply r).comp_aemeasurable (hI.snd.snd.snd.snd.snd.snd)
        refine h4.congr (Eventually.of_forall fun g => ?_)
        exact ite_eq_left hr
      exact N42_1Fin.aemeasurable_at (F := fun _ => d.place u) isClosed_closure.measurableSet (Eventually.of_forall fun _ => hplace.1)
        (fun _ _ => aemeasurable_const) h3 (hallA.mono fun g h => h.1.maps hr)
    · filter_upwards [hallA] with g h
      exact (h.2.1 s).trans seen_sub
  -- the walks, read back from the banks
  let j : C → SphereMap := fun c => InverseOn (d.place u ∘ (Φ c).f) (N42_1Fin.Seen (Φ c).f (Φ c).q)
  have key := conditional_fac (P := w.field K) (S' := C × (Curve × Curve)) hV hav (hI.prodMk hB) (a := fun x => ((Φ x.1).out 0).insideTip)
    (φ := fun x => (((Φ x.1).out 0).info, fun s => (s.select x.2.1 x.2.2).map (d.place u ∘ (Φ x.1).f))) ?_
    (ρ := fun x => (γ x.1.1, (x.2 .left, x.2 .right))) ?_ (ψ := fun x => (x.1, (x.2.1.map (j x.1), x.2.2.map (j x.1)))) ?_
    (R := fun s ν => N47_2Fin.componentGraphs K w u (fun σ => σ.select s.2.1 s.2.2) (N47_2Fin.cut d K w u) ν) ?_
  · have e : ∀ Z : BankPair, (fun σ : Side => σ.select (Z .left) (Z .right)) = Z := fun Z => funext fun σ => by cases σ <;> rfl
    show Conditional _ _ _ _
    simp only [e] at key
    exact key
  · filter_upwards [hall, hsame] with g a1 a2
    refine ⟨?_, fun ha => ?_⟩
    · show (d.slit K w g).insideTip ↔ _
      rw [← mem_tipSet, ← mem_tipSet]
      have h3 : (d.slit K w g).state.past = (Φ (V g).1).q := a2.1.q
      have h4 : (d.slit K w g).log = (Φ (V g).1).log := a2.1.log
      rw [h3, h4]; rfl
    · obtain ⟨-, -, c3, -, c5⟩ := a1 ha
      refine Prod.ext ?_ (funext fun s => ?_)
      · show ((d.slit K w g).log, (d.slit K w g).index, (d.slit K w g).state.last, ((d.slit K w g).state.past, (d.slit K w g).state.w,
          (d.slit K w g).state.done, fun z => if z ∈ closure half then (d.slit K w g).state.chart z else pole)) = _
        rw [c3.log, c3.idx, c3.l, c3.q, c3.w, c3.done, c3.f]; rfl
      · show (d.walks K w g s).map (d.place u ∘ (d.slit K w g).state.chart) = _
        rw [c3.f, c5]; cases s <;> rfl
  · exact ((hD.mγ.comp (measurable_fst.comp measurable_fst))).prodMk
      (((measurable_pi_apply Side.left).comp measurable_snd).prodMk ((measurable_pi_apply Side.right).comp measurable_snd))
  · filter_upwards [hall] with g a1 ha
    obtain ⟨c1, c2, c3, c4, c5⟩ := a1 ha
    have h3 : (d.slit K w g).state.chart = (Φ (γ (d.slit K w g).log)).f := c4 ▸ c3.f
    have h4 : (d.slit K w g).state.past = (Φ (γ (d.slit K w g).log)).q := c4 ▸ c3.q
    have h5 : ∀ s, (d.banks K w u g s).map (j (γ (d.slit K w g).log)) = d.walks K w g s := fun s => by
      show ((d.walks K w g s).map (d.place u ∘ (d.slit K w g).state.chart)).map (InverseOn _ _) = _
      rw [← h3, ← h4]
      refine map_back ((hplace.1.comp c1.cont fun r hr => c1.maps hr).mono ((c2 s).trans seen_sub)) ?_ (c2 s)
      exact hplace.2.1.comp c1.inj_seen fun r hr => c1.maps (seen_sub hr)
    refine Prod.ext c4 ?_
    rw [c5]
    exact Prod.ext (h5 .left).symm (h5 .right).symm
  · filter_upwards [hgraph] with g a1 ha
    have e : (fun σ : Side => σ.select (d.banks K w u g .left) (d.banks K w u g .right)) = d.banks K w u g :=
      funext fun σ => by cases σ <;> rfl
    show N47_2Fin.componentGraphs K w u (fun σ : Side => σ.select (d.banks K w u g .left) (d.banks K w u g .right)) _ _
    rw [e]; exact a1 ha

end IGBlueprint.Lib.N47_2FinLaw
