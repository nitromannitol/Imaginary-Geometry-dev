import IGBlueprint.Lib.N78_MxpCGeo
import IGBlueprint.Lib.N78_MxpCSta

/-!
# Node 78.1, `chambers_exist`: the last chamber, and independence

Taken over from the other group, `proposals/w1-decorlaw-root/DL78/PiecesChambers.lean`, commit 949428d3, proofs unchanged, under another name space.
`last_law` and `indep_last` are two parts of the proof of `chamber_laws`, made into lemmas so that no larger heartbeat limit is needed.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 AnnularCut

attribute [-instance] IGBlueprint.curveTopology

/-- The last chamber: the law of its piece, read in the chart. -/
theorem last_law (I : AnnularCut) {q : ℝ} (hq : 0 < q) (D0 : Chamber) (hm : D0.marked) (hpole : pole ∉ closure D0.U) (w0 : Word) (w0o : w0.ordered) :
    let F := (inChart D0.chart (chordal q w0)).map (fun B => B.through I.oneEdge)
    let T := IGBlueprint.Lib.N14_4.mapOnTrace (D0.chart '' closure half) (InverseOn D0.chart (closure half))
    Measurable T ∧ (∀ᵐ c ∂F, c.trace ⊆ D0.chart '' closure half) ∧ IsClosed (D0.chart '' closure half) ∧
      F.map T = (chordal q w0).map (fun c => c.through (cellStop I D0)) := by
  intro F T
  -- the chart of the last chamber
  set f0 := D0.chart with hf0
  have h0 : StripChart f0 D0.U D0.enter D0.leave := Classical.epsilon_spec hm
  set K : Set Sph := closure half with hK
  set L : Set Sph := f0 '' K with hL
  set g0 := InverseOn f0 K with hg0
  have hKc : IsCompact K := isClosed_closure.isCompact
  have hLc : IsCompact L := hKc.image_of_continuousOn h0.1.1.2
  have hLU : L = closure D0.U := chart_image hm
  have mT1 : Measurable (IGBlueprint.Lib.N14_4.mapOnTrace K f0) :=
    IGBlueprint.Lib.N14_4.measurable_mapOnTrace hKc h0.1.1.2
  have mT0 : Measurable (IGBlueprint.Lib.N14_4.mapOnTrace L g0) :=
    IGBlueprint.Lib.N14_4.measurable_mapOnTrace hLc (IGBlueprint.Lib.N14_1.continuousOn_inverseOn hKc h0.1.1.2 h0.2)
  set V : Set Sph := L ∩ (I.oneEdge ∪ {pole}) with hV
  have closedOne : IsClosed (I.oneEdge ∪ {pole}) := by
    have e : I.oneEdge ∪ {pole} =
        ((↑) '' {z : ℂ | z.re = I.modulus} : Set Sph) ∪ {OnePoint.infty} := rfl
    refine (OnePoint.isClosed_iff_of_mem (Or.inr rfl)).2 ?_
    have e : ((↑) : ℂ → Sph) ⁻¹' (I.oneEdge ∪ {pole}) = {z : ℂ | z.re = I.modulus} := by
      ext z
      constructor
      · rintro (⟨w, hw, e⟩ | e)
        · rw [mem_setOf_eq, ← OnePoint.coe_injective e]; exact hw
        · exact absurd e (OnePoint.coe_ne_infty z)
      · exact fun h => Or.inl ⟨z, h, rfl⟩
    rw [e]
    exact isClosed_eq Complex.continuous_re continuous_const
  have Vc : IsClosed V := hLc.isClosed.inter closedOne
  have hstop : cellStop I D0 = g0 '' (L ∩ I.oneEdge) := by
    unfold cellStop; rw [← hf0, ← hK, ← hg0, hLU]
  have poleL : pole ∉ L := hLU ▸ hpole
  have hVL : V = L ∩ I.oneEdge := by
    ext x
    refine ⟨fun hx => ⟨hx.1, hx.2.resolve_right fun k => ?_⟩, fun hx => ⟨hx.1, Or.inl hx.2⟩⟩
    exact poleL (mem_singleton_iff.1 k ▸ hx.1)
  have Sc : IsClosed (cellStop I D0) := by
    rw [hstop, ← hVL]
    exact ((hLc.inter_right closedOne).image_of_continuousOn
      ((IGBlueprint.Lib.N14_1.continuousOn_inverseOn hKc h0.1.1.2 h0.2).mono inter_subset_left)).isClosed
  have hF : F = (inChart D0.chart (chordal q w0)).map (fun B => B.through I.oneEdge) := rfl
  have hch : ∀ᵐ c ∂chordal q w0, c.trace ⊆ K := IGBlueprint.Lib.N3_2.ae_trace hq w0o
  have mthV : Measurable (fun c : Curve => c.through V) := IGBlueprint.Lib.N2_9.measurable_through Vc
  have mthS : Measurable (fun c : Curve => c.through (cellStop I D0)) :=
    IGBlueprint.Lib.N2_9.measurable_through Sc
  -- the law of the part after the last entrance
  have e1 : inChart D0.chart (chordal q w0) = (chordal q w0).map (IGBlueprint.Lib.N14_4.mapOnTrace K f0) := by
    refine Measure.map_congr ?_
    filter_upwards [hch] with c hc
    exact (IGBlueprint.Lib.N14_4.mapOnTrace_apply hc).symm
  have trL : ∀ c : Curve, c.trace ⊆ K → (IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).trace ⊆ L := by
    intro c hc
    rw [IGBlueprint.Lib.N14_4.mapOnTrace_apply hc,
      IGBlueprint.Lib.N78_MxpB.ThroughMap.map_trace (h0.1.1.2.mono hc)]
    exact image_mono hc
  have thsub : ∀ (c : Curve) (E : Set Sph), (c.through E).trace ⊆ c.trace := fun c E =>
    (IGBlueprint.Lib.N15_3G1Cut.trace_through_subset c E).trans
      (image_mono (Icc_subset_Icc le_rfl (IGBlueprint.Lib.N15_3G1Cut.firstTime_mem c E).2))
  have thr : ∀ c' : Curve, c'.trace ⊆ L → c'.through I.oneEdge = c'.through V := by
    intro c' hc'
    have : c'.firstTime I.oneEdge = c'.firstTime V := by
      unfold Curve.firstTime
      congr 1
      ext t
      simp only [mem_insert_iff, mem_setOf_eq]
      refine or_congr_right (and_congr_right fun ht => ?_)
      rw [hVL]
      exact ⟨fun k => ⟨hc' ⟨t, ht, rfl⟩, k⟩, fun k => k.2⟩
    unfold Curve.through; rw [this]
  have hF2 : F = (chordal q w0).map (fun c => (IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V) := by
    rw [hF, e1]
    have e2 : (fun B : Curve => B.through I.oneEdge) =ᵐ[(chordal q w0).map (IGBlueprint.Lib.N14_4.mapOnTrace K f0)]
        fun B => B.through V := by
      have m : MeasurableSet {c : Curve | c.trace ⊆ L} :=
        (IGBlueprint.Lib.N17_2Chart.isClosed_traceIn hLc.isClosed).measurableSet
      have : ∀ᵐ c' ∂(chordal q w0).map (IGBlueprint.Lib.N14_4.mapOnTrace K f0), c'.trace ⊆ L :=
        (ae_map_iff mT1.aemeasurable m).2 (hch.mono trL)
      exact this.mono fun c' hc' => thr c' hc'
    rw [Measure.map_congr e2, Measure.map_map mthV mT1]
    rfl
  refine ⟨mT0, ?_, hLc.isClosed, ?_⟩
  · have m : MeasurableSet {c : Curve | c.trace ⊆ L} :=
      (IGBlueprint.Lib.N17_2Chart.isClosed_traceIn hLc.isClosed).measurableSet
    have mm : AEMeasurable (fun c : Curve => (IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V)
        (chordal q w0) := (mthV.comp mT1).aemeasurable
    rw [hF2, ae_map_iff mm m]
    filter_upwards [hch] with c hc
    exact (thsub _ _).trans (trL c hc)
  · change F.map (IGBlueprint.Lib.N14_4.mapOnTrace L g0) = _
    rw [hF2, Measure.map_map mT0 (show Measurable (fun c : Curve => (IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V) from mthV.comp mT1)]
    refine Measure.map_congr ?_
    filter_upwards [hch] with c hc
    have tl := trL c hc
    have tv : ((IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V).trace ⊆ L := (thsub _ _).trans tl
    show IGBlueprint.Lib.N14_4.mapOnTrace L g0 ((IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V)
      = c.through (cellStop I D0)
    rw [IGBlueprint.Lib.N14_4.mapOnTrace_apply tv]
    rw [IGBlueprint.Lib.N14_4.mapOnTrace_apply hc] at tv tl ⊢
    have inv : (c.map f0).map g0 = c := by
      have := (IGBlueprint.Lib.N14_4.mapOnTrace_inverse h0).1 c hc
      rwa [IGBlueprint.Lib.N14_4.mapOnTrace_apply hc, IGBlueprint.Lib.N14_4.mapOnTrace_apply tl] at this
    have right : ∀ y ∈ L, f0 (g0 y) = y := fun y hy => (Classical.epsilon_spec (p := fun x => x ∈ K ∧ f0 x = y) hy).2
    have hm : ∀ x ∈ L, x ∈ V ↔ g0 x ∈ cellStop I D0 := by
      intro x hx
      rw [hstop, ← hVL]
      refine ⟨mem_image_of_mem g0, ?_⟩
      rintro ⟨y, hy, e⟩
      have : y = x := by rw [← right y hy.1, e, right x hx]
      exact this ▸ hy
    have gc : ContinuousOn g0 L := IGBlueprint.Lib.N14_1.continuousOn_inverseOn hKc h0.1.1.2 h0.2
    have := IGBlueprint.Lib.N78_MxpB.ThroughMap.through_map (F := g0) (c := c.map f0) (V := V)
      (V' := cellStop I D0) (E := L) (K := L) gc tl Vc Sc hm tv
    rw [← this, inv]

/-- Independence of a family of which one member `i0` reads the future and the others, already independent, read the past. -/
theorem indep_last {ι : Type} {ν : Measure Curve} [IsProbabilityMeasure ν] {X : ι → Curve → Curve} {Q : ι → Prop} {i0 : ι} {past after : Curve → Curve}
    {T0 : Curve → Curve} {H : ι → Curve → Curve} (mT0 : Measurable T0) (mH : ∀ i, Measurable (H i))
    (intH : ∀ i, Q i → X i =ᵐ[ν] H i ∘ past) (last : X i0 =ᵐ[ν] T0 ∘ after) (other : ∀ i, i ≠ i0 → Q i)
    (ipa : ∀ a b : Set Curve, MeasurableSet a → MeasurableSet b → ν (past ⁻¹' a ∩ after ⁻¹' b) = ν (past ⁻¹' a) * ν (after ⁻¹' b))
    (hI : iIndepFun (fun i : {i // Q i} => X i.1) ν) : iIndepFun X ν := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hs
  have hint := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hI
  have onlyint : ∀ T : Finset ι, (∀ i ∈ T, Q i) →
      (∀ i ∈ T, MeasurableSet (sets i)) → ν (⋂ i ∈ T, X i ⁻¹' sets i) = ∏ i ∈ T, ν (X i ⁻¹' sets i) := by
    intro T hT hm
    have h2 := hint (T.subtype Q) (sets := fun i => sets i.1) (fun i hi => hm i.1 (Finset.mem_subtype.1 hi))
    have e1 : (⋂ i ∈ T.subtype Q, X i.1 ⁻¹' sets i.1) = ⋂ i ∈ T, X i ⁻¹' sets i := by
      ext B
      simp only [mem_iInter, Finset.mem_subtype]
      exact ⟨fun h i hi => h ⟨i, hT i hi⟩ hi, fun h i hi => h i.1 hi⟩
    have e2 : ∏ i ∈ T.subtype Q, ν (X i.1 ⁻¹' sets i.1) = ∏ i ∈ T, ν (X i ⁻¹' sets i) := by
      rw [Finset.prod_subtype_eq_prod_filter (fun i => ν (X i ⁻¹' sets i)), Finset.filter_true_of_mem hT]
    rw [e1, e2] at h2
    exact h2
  by_cases h0 : i0 ∈ T
  · have rest : ∀ i ∈ T.erase i0, Q i := fun i hi => other i (Finset.mem_erase.1 hi).1
    rw [← Finset.insert_erase h0, Finset.prod_insert (Finset.notMem_erase _ _), Finset.set_biInter_insert,
      ← onlyint (T.erase i0) rest (fun i hi => hs i (Finset.mem_of_mem_erase hi))]
    have a1 : (X i0 ⁻¹' sets i0 : Set Curve) =ᵐ[ν]
        (after ⁻¹' (T0 ⁻¹' sets i0) : Set Curve) := by
      refine last.mono fun B hB => ?_
      change (X i0 B ∈ sets i0) = (T0 (after B) ∈ sets i0)
      rw [hB]; rfl
    have a2 : (⋂ i ∈ T.erase i0, X i ⁻¹' sets i : Set Curve) =ᵐ[ν]
        (past ⁻¹' (⋂ i ∈ T.erase i0, H i ⁻¹' sets i) : Set Curve) := by
      have := (Filter.eventually_all_finset (T.erase i0)).2 (fun i hi => intH i (rest i hi))
      refine this.mono fun B hB => ?_
      change (B ∈ ⋂ i ∈ T.erase i0, X i ⁻¹' sets i) = (past B ∈ ⋂ i ∈ T.erase i0, H i ⁻¹' sets i)
      apply propext
      simp only [mem_iInter, mem_preimage]
      exact forall₂_congr fun i hi => by rw [hB i hi]; rfl
    rw [measure_congr (a1.inter a2), measure_congr a1, measure_congr a2, inter_comm,
      ipa _ _ (Finset.measurableSet_biInter _ fun i hi => mH i (hs i (Finset.mem_of_mem_erase hi)))
        (mT0 (hs i0 h0)), mul_comm]
  · exact onlyint T (fun i hi => other i fun e => h0 (e ▸ hi)) hs

end IGBlueprint.Lib.N78_MxpB
