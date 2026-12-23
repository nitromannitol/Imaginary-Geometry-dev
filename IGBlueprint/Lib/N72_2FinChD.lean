import IGBlueprint.Lib.N72_2FinChC

/-!
# Node 72.2, `ChordStep`: the law of the pieces

`lawStep`: the law of the pieces in the disks, given the slit and the two walks (`N47_2FinLawDis`), for legal words at the target `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Ch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N42_1Fin (Skel Same Inv fib gfld gfld_live prob_law)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

variable {K : ℝ} {w : Word} {d : Candidate} {u : ℂ}

theorem tip_data [StandardBorelSpace HField] [IsProbabilityMeasure (law0 d K w)] (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) :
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
  obtain ⟨-, -, h2⟩ := use42 h42 K w disc _ _ d.e (roundIn Complex.I) d.x d.plan hK hw.1 (strip_roundIn hu') hd.1 hd.2.1
    hw.2 hd.2.2.1 hd.2.2.2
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

/-- **The law of the pieces**, for legal words at the target `∞`. -/
theorem lawStep : LawStep := lawStep_of fixStep (meaStep_of chtStep wrdStep restStep) outStep

end IGBlueprint.Lib.N72_2Fin.Ch
