import IGBlueprint.Lib.N77_3FinWay

/-!
# Node 77.3: the null events of the two retained paths and the middle path

`tie`: with a measurable choice of the chart of the retained paths, the triple of the two retained paths and the middle
path, on the event that the middle path stays in the open half-plane, has the null events of a chord without weights drawn
in this chart independently of the retained paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

namespace Sup

variable {k : ℝ} {w : Word} {S T : PrefixStop}

theorem ev_meas (hT : T.Valid) : MeasurableSet {z : Curve × Curve | z.1.finish ∈ half ∧ Ev T z.1 z.2} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have hh : MeasurableSet (half : Set Sph) := N17_2Far.isOpen_half.measurableSet
  have r1 : Measurable fun z : Curve × Curve => z.2.rev := N17_2Rev.continuous_rev.measurable.comp measurable_snd
  have f1 : Measurable fun z : Curve × Curve => z.1.finish := (N1_1.measurable_run 1).comp measurable_fst
  have f2 : Measurable fun z : Curve × Curve => (T.cut z.2.rev).finish := (N1_1.measurable_run 1).comp (hT.2.1.comp r1)
  exact (f1 hh).inter ((r1 hT.1).inter ((f2 hh).inter (measurableSet_eq_fun f2 f1).compl))

/-- The rest of the path after the first stop. -/
theorem rest_ae (hk : ordinary k) (hw : w.legal) (hS : S.Valid) (h0 : c0 ∉ S.hits) :
    ∀ᵐ X ∂chordal k w, X ∈ S.live → (S.tail X).Simple ∧ (S.tail X).trace ∩ (S.cut X).trace ⊆ {(S.cut X).finish} := by
  filter_upwards [N5_3Fin.legal_good hk hw] with X hX hl
  obtain ⟨t, ht, e1, e2⟩ := live_cut hS h0 hX hl
  have ht' : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hne : (X.part 0 t).finish ≠ X.finish := by
    rw [N1_1J.part_finish]
    exact fun e => ht.2.ne (hX.1 ht' ⟨zero_le_one, le_rfl⟩ e)
  obtain ⟨p1, p2, -, -⟩ := parts_facts hX.1 ht' hne
  rw [e1, e2]
  exact ⟨p1, p2⟩

/-- **The null events of the pieces.** -/
theorem tie (hk4 : flowing k) (hw : w.legal) (h1 : ∀ b, Cut w b → b.finish ∈ half → (segWord w b).atMostOne)
    (hS : S.Valid) (hT : T.Valid) (h0 : c0 ∉ S.hits) :
    ∃ G : Curve × Curve → Maps, Measurable G ∧
      (∀ᵐ X ∂chordal k w, X ∈ S.live → (S.cut X).finish ∈ half ∧ Ev T (S.cut X) (S.tail X) →
        ((S.cut X, T.cut (S.tail X).rev), G (S.cut X, T.cut (S.tail X).rev)) ∈ Charts) ∧
      ∀ N : Set ((Curve × Curve) × Curve), MeasurableSet N →
        ((∀ᵐ X ∂chordal k w, X ∈ S.live → (S.cut X).finish ∈ half ∧ Ev T (S.cut X) (S.tail X) →
            (mid T (S.tail X)).openTrace ⊆ half → ((S.cut X, T.cut (S.tail X).rev), mid T (S.tail X)) ∈ N) ↔
          ∀ᵐ X ∂chordal k w, X ∈ S.live → (S.cut X).finish ∈ half ∧ Ev T (S.cut X) (S.tail X) →
            ∀ᵐ m ∂chordal k .bare,
              ((S.cut X, T.cut (S.tail X).rev), m.map (ext (G (S.cut X, T.cut (S.tail X).rev)))) ∈ N) := by
  have hk : ordinary k := ⟨hk4.1, hk4.2.le⟩
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hPb : IsProbabilityMeasure (chordal k .bare) := StageLaw.isProbabilityMeasure_chordal hk.1 bare_ok.1
  have hl := measurableSet_live hS
  obtain ⟨κ, hκ, -⟩ := restart_core hk hw hS h0
  have mrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hF : AEMeasurable (fun X => (S.cut X, T.cut (S.tail X).rev)) ((chordal k w).restrict S.live) :=
    hκ.1.prodMk ((hT.2.1.comp mrev).comp_aemeasurable hκ.2.1)
  obtain ⟨G, hG, hsel⟩ := exists_charts (((chordal k w).restrict S.live).map fun X => (S.cut X, T.cut (S.tail X).rev))
  have hsel' := (ae_restrict_iff' hl).1 (ae_of_ae_map hF hsel)
  have hsf := restart_fwd hk hw hS h0 (Q := fun b t => (∃ g, ((b, T.cut t.rev), g) ∈ Charts) →
    ((b, T.cut t.rev), G (b, T.cut t.rev)) ∈ Charts) hsel'
  have hrf := restart_fwd hk hw hS h0 (Q := fun b t => t.Simple ∧ t.trace ∩ b.trace ⊆ {b.finish}) (rest_ae hk hw hS h0)
  have mp : Measurable fun z : Curve × Curve => ((z.1, T.cut z.2.rev) : Curve × Curve) :=
    measurable_fst.prodMk (hT.2.1.comp (mrev.comp measurable_snd))
  have hE := ev_meas hT
  -- the chosen chart is a chart
  have hch : MeasurableSet {z : Curve × Curve | (z.1.finish ∈ half ∧ Ev T z.1 z.2) →
      ((z.1, T.cut z.2.rev), G (z.1, T.cut z.2.rev)) ∈ Charts} :=
    hE.imp ((mp.prodMk (hG.comp mp)) charts_meas)
  have hchart : ∀ᵐ X ∂chordal k w, X ∈ S.live → Cut w (S.cut X) ∧ ∀ᵐ Z ∂chordal k (segWord w (S.cut X)),
      ((S.cut X).finish ∈ half ∧ Ev T (S.cut X) (Z.map (segChart (S.cut X)))) →
        ((S.cut X, T.cut (Z.map (segChart (S.cut X))).rev), G (S.cut X, T.cut (Z.map (segChart (S.cut X))).rev)) ∈ Charts := by
    filter_upwards [hsf, hrf] with X a1 a2 hX
    refine ⟨(a1 hX).1, ?_⟩
    by_cases hb : (S.cut X).finish ∈ half
    swap
    · exact .of_forall fun Z h => absurd h.1 hb
    have h3 := (fibre hk4 (a1 hX).1 hb (h1 _ (a1 hX).1 hb) hT (a2 hX).2 (N := univ) .univ).1
      (.of_forall fun _ _ _ => mem_univ _)
    filter_upwards [h3, (a1 hX).2] with Z b1 b2 b3
    obtain ⟨-, ψ, hψ, -⟩ := b1 b3.2
    exact b2 ⟨_, dom_charts hψ b3.1 b3.2.2.1⟩
  refine ⟨G, hG, ?_, fun N hN => ?_⟩
  · exact (restart_ae hk hw hS h0 hch).2 (hchart.mono fun X h hX => (h hX).2)
  -- the first event
  have m1 : Measurable fun z : Curve × Curve => midM T z.2 := (midM_meas hT).comp measurable_snd
  have hQ1 : MeasurableSet {z : Curve × Curve | (z.1.finish ∈ half ∧ Ev T z.1 z.2) → (midM T z.2).openTrace ⊆ half →
      ((z.1, T.cut z.2.rev), midM T z.2) ∈ N} :=
    hE.imp ((m1 (meas_open N17_2Far.isOpen_half)).imp ((mp.prodMk m1) hN))
  have hR : MeasurableSet {z : Curve × Curve | ∀ᵐ m ∂chordal k .bare, (z, m.map (ext (G z))) ∈ N} := by
    have e : {z : Curve × Curve | ∀ᵐ m ∂chordal k .bare, (z, m.map (ext (G z))) ∈ N} =
        {z | drawn (chordal k .bare) hG z (Prod.mk z ⁻¹' Nᶜ) = 0} := by
      ext z
      exact (drawn_ae hG (N := {m | (z, m) ∈ N}) (measurable_prodMk_left hN) z).symm
    rw [e]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hN.compl) measurable_const
  have hQ2 : MeasurableSet {z : Curve × Curve | (z.1.finish ∈ half ∧ Ev T z.1 z.2) →
      ∀ᵐ m ∂chordal k .bare, ((z.1, T.cut z.2.rev), m.map (ext (G (z.1, T.cut z.2.rev)))) ∈ N} := hE.imp (mp hR)
  have s1 : (∀ᵐ X ∂chordal k w, X ∈ S.live → (S.cut X).finish ∈ half ∧ Ev T (S.cut X) (S.tail X) →
        (mid T (S.tail X)).openTrace ⊆ half → ((S.cut X, T.cut (S.tail X).rev), mid T (S.tail X)) ∈ N) ↔
      ∀ᵐ X ∂chordal k w, X ∈ S.live → (S.cut X, S.tail X) ∈ {z : Curve × Curve | (z.1.finish ∈ half ∧ Ev T z.1 z.2) →
        (midM T z.2).openTrace ⊆ half → ((z.1, T.cut z.2.rev), midM T z.2) ∈ N} := by
    refine eventually_congr ?_
    filter_upwards [rest_ae hk hw hS h0] with X a
    refine forall_congr' fun hX => ?_
    show _ ↔ (_ → _)
    refine forall_congr' fun hEv => ?_
    show _ ↔ ((midM T (S.tail X)).openTrace ⊆ half → ((S.cut X, T.cut (S.tail X).rev), midM T (S.tail X)) ∈ N)
    rw [midM_eq hT (a hX).1 hEv.2.1]
  rw [s1, restart_ae hk hw hS h0 hQ1]
  refine Iff.trans ?_ (restart_ae hk hw hS h0 hQ2).symm
  refine eventually_congr ?_
  filter_upwards [hchart, hrf] with X a1 a2
  refine forall_congr' fun hX => ?_
  obtain ⟨hcut, a1⟩ := a1 hX
  obtain ⟨-, a2⟩ := a2 hX
  set b := S.cut X
  by_cases hb : b.finish ∈ half
  swap
  · exact ⟨fun _ => .of_forall fun Z h => absurd h.1 hb, fun _ => .of_forall fun Z h => absurd h.1 hb⟩
  have key := fibre hk4 hcut hb (h1 _ hcut hb) hT a2 (N := {y : Curve × Curve | ((b, y.1), y.2) ∈ N})
    (((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hN)
  refine Iff.trans (eventually_congr ?_) (key.trans (eventually_congr ?_))
  · filter_upwards [a2] with Z c
    show ((b.finish ∈ half ∧ Ev T b (Z.map (segChart b))) → (midM T (Z.map (segChart b))).openTrace ⊆ half →
      ((b, T.cut (Z.map (segChart b)).rev), midM T (Z.map (segChart b))) ∈ N) ↔ _
    constructor
    · intro h h2
      rw [← midM_eq hT c.1 h2.1]
      exact h ⟨hb, h2⟩
    · intro h h2
      rw [midM_eq hT c.1 h2.2.1]
      exact h h2.2
  · have h3 := (fibre hk4 hcut hb (h1 _ hcut hb) hT a2 (N := univ) .univ).1 (.of_forall fun _ _ _ => mem_univ _)
    filter_upwards [h3, a1] with Z b1 b2
    have hsec : ∀ d : Curve, MeasurableSet {m : Curve | ((b, d), m) ∈ N} := fun d => measurable_prodMk_left hN
    constructor
    · intro h h2
      obtain ⟨t1, ψ, d1, d2⟩ := h h2.2
      exact (d1.ae hk.1 t1 (charts_dom (b2 h2)) (hsec _)).1 d2
    · intro h h2
      exact ⟨(b1 h2).1, _, charts_dom (b2 ⟨hb, h2⟩), h ⟨hb, h2⟩⟩

end Sup

end IGBlueprint.Lib.N77_3Fin
