import IGBlueprint.Lib.N14_1FinTrcTrfDefs
import IGBlueprint.Lib.N11_3FinMkvB
import IGBlueprint.Lib.N1_1Cond

/-!
# The chord after its first visit of the line `w`

`rest`: the law of the pair (lower part, upper part) of a chord is a measure of lower parts followed by a kernel, and the kernel
is the law of the chord of the data `d.after a t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N11_1FinFin
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {k : ℝ} {d : ChordData} {E : EndBox}

theorem through_seg (c : Curve) {Z : Set Sph} (hZ : IsClosed Z) : ∃ x ∈ I, (∀ y ∈ I, y < x → c.run y ∉ Z) ∧ (x < 1 → c.run x ∈ Z) ∧
    c.through Z = seg c.run 0 x ∧ c.after (c.through Z) = seg c.run x 1 := by
  have hz := run_cont c
  obtain ⟨x, hx, a1, a2, a3⟩ := seg_through hz I0 I1 hZ
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have e : c.through Z = seg c.run 0 x := by conv_lhs => rw [seg_run c]
                                             exact a3
  refine ⟨x, hx, a1, a2, e, ?_⟩
  have h := seg_after hz I0 I1 hx
  simp only [sub_zero, one_mul, zero_add] at h
  rw [e]
  exact (congrArg (fun z : Curve => z.after (seg c.run 0 x)) (seg_run c)).trans h

theorem through_finish {c : Curve} {Z : Set Sph} (hZ : IsClosed Z) {p : Sph} (hp : p ∈ c.trace) (h : p ∈ Z) :
    (c.through Z).finish ∈ Z := by
  obtain ⟨x, hx, a1, a2, e, -⟩ := through_seg c hZ
  rw [e, (seg_ends (run_cont c) I0 hx).2]
  rcases hx.2.eq_or_lt with h1 | h1
  · obtain ⟨s, hs, rfl⟩ := hp
    rcases hs.2.eq_or_lt with h2 | h2
    · rwa [h1, ← h2]
    · exact absurd h (a1 s hs (h1 ▸ h2))
  · exact a2 h1

theorem after_sub (c : Curve) {Z : Set Sph} (hZ : IsClosed Z) : (c.after (c.through Z)).trace ⊆ c.trace := by
  obtain ⟨x, hx, -, -, -, e⟩ := through_seg c hZ
  rw [e, seg_trace (run_cont c) hx I1]
  exact image_mono ((convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset hx I1)

theorem through_twice {c : Curve} {Z : Set Sph} (hZ : IsClosed Z) (h : (c.through Z).finish ∈ Z) :
    (c.through Z).through Z = c.through Z := by
  have hz := run_cont c
  obtain ⟨x, hx, a1, -, e, -⟩ := through_seg c hZ
  rw [e] at h ⊢
  rw [(seg_ends hz I0 hx).2] at h
  rcases hx.1.eq_or_lt with h0 | h0
  · subst h0
    obtain ⟨y, -, -, -, b⟩ := seg_through hz I0 I0 hZ
    simpa using b
  · have := seg_through_eq hz I0 hx hZ I1 (fun y hy hy1 => ?_) (by simpa using h)
    · simpa using this
    · rw [zero_add, sub_zero]
      exact a1 _ ⟨mul_nonneg hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.2]⟩ (by nlinarith)

/-- **The restart at the first visit of `w`.** -/
theorem rest (hk : ordinary k) (hd : d.good) (hl : d.w.legal) (hE : E.valid) (h0 : d.launch ∉ E.w) (hg : d.goal ∉ E.w) :
    ∃ (η : Measure Curve) (Ψ : Curve → Curve) (κ : Kernel Curve Curve), IsFiniteMeasure η ∧ Measurable Ψ ∧ IsFiniteKernel κ ∧
      (∀ D : Set (Curve × Curve), MeasurableSet D → d.law k {c | (E.toW c).finish ∈ E.w ∧ (E.toW c, E.fromW c) ∈ D} =
        ∫⁻ y, κ y {u | (Ψ y, u) ∈ D} ∂η) ∧
      ∀ᵐ y ∂η, ∃ a t, Aft d E a t (Ψ y) ∧ κ y = (d.after a t).law k := by
  have hZ : IsClosed E.w := w_closed hE
  set Z := E.w with hZd
  set K := closure half ∩ d.f ⁻¹' Z with hK
  set S := setStop K with hSd
  have hKc : IsClosed K := hd.2.1.2.preimage_isClosed_of_isClosed isClosed_closure hZ
  have hS : S.Valid := setStop_valid hKc
  have hus : ∀ᵐ a ∂stageLaw k d.w, Usable d.w a ∧ Rat d.w a := (ae_usable hk hl hd.1).and (ae_rat hk hl hd.1)
  have hc0 : c0 ∉ S.hits := by
    rintro ⟨t, ht⟩
    have h1 : c0.rep t = pt 0 := by
      rw [← N1_2.run_eq_rep]; exact c0_run t.2
    rw [h1] at ht
    exact h0 ht.2
  have hpr : IsProbabilityMeasure (chordal k d.w) := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  obtain ⟨K₀, hG, hR⟩ := restart_live hk.1 hd.1.1 hS (hus.mono fun a h => h.1.good) hc0
    (Λ := fun y => chordal k (segWord d.w y))
    (by
      filter_upwards [hus] with a ⟨ha, hr⟩ hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha.good) (hitE_lt_top hS ha.good hp).ne
      show chordal k (a.reword d.w (hitE S a).toNNReal) = chordal k (segWord d.w (S.cut a.path))
      rw [reword_eq_segWord d.w ha.good ha.word hpos, segment_hitE hS ha.good hp])
    (R := fun c f ν' => ∃ a : Stage, ∃ t : ℝ≥0, (Usable d.w a ∧ Rat d.w a) ∧ 0 < t ∧ a.segment t = c ∧ EqOn f (a.zipChart t) (closure half) ∧
      ν' = chordal k (a.reword d.w t))
    (by
      filter_upwards [hus] with a ⟨ha, hr⟩ hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha.good) (hitE_lt_top hS ha.good hp).ne
      have hseg := segment_hitE hS ha.good hp
      refine ⟨a, _, ⟨ha, hr⟩, hpos, hseg, ?_, ?_⟩
      · rw [← hseg]; exact segChart_spec ha.good hpos
      · rw [reword_eq_segWord d.w ha.good ha.word hpos, hseg])
  set μ := (chordal k d.w).restrict S.live with hμ
  obtain ⟨κ₀, hκm, hκK, hj⟩ := N1_1.map_pair_eq_compProd hG
  set Ψ := mapOnTrace (closure half) d.f with hΨ
  have hΨm : Measurable Ψ := measurable_mapOnTrace half_compact hd.2.1.2
  have hcut : Measurable S.cut := hS.2.1
  have hlive := measurableSet_live hS
  have hae := ae_trace_half hk hd.1
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map half_compact hd.2.1.2 hae
  have hfin : ∀ᵐ c ∂chordal k d.w, (c.map d.f).start = d.launch ∧ (c.map d.f).finish = d.goal :=
    ae_of_ae_map hfm (ae_ends hk hd hl)
  have hcs : ∀ c : Curve, c.trace ⊆ closure half → (S.cut c).trace ⊆ closure half := fun c hc =>
    (N11_1Rep.prefix_sub (through_pre c K)).trans hc
  have hcutΨ : ∀ c : Curve, c.trace ⊆ closure half → Ψ (S.cut c) = E.toW (c.map d.f) := fun c hc => by
    rw [hΨ, mapOnTrace_apply (hcs c hc)]
    exact (through_map hc hd.2.1.2 hZ).1.symm
  -- the live paths
  have hlv : ∀ᵐ c ∂chordal k d.w, c ∈ S.live ↔ (E.toW (c.map d.f)).finish ∈ Z := by
    filter_upwards [hae, hfin] with c hc hc'
    constructor
    · rintro ⟨⟨t, ht⟩, -⟩
      refine through_finish hZ (p := d.f (c.rep t)) ?_ ht.2
      have h1 : ContinuousOn (d.f ∘ c.run) I := hd.2.1.2.comp (run_cont c) fun s hs => hc ⟨s, hs, rfl⟩
      have h2 : (c.map d.f).trace = (d.f ∘ c.run) '' I := N5_2.trace_ofFun h1
      rw [h2]
      exact ⟨t, t.2, congrArg d.f (N1_2.run_eq_rep c t)⟩
    · intro g2
      refine ⟨(through_map hc hd.2.1.2 hZ).2.2 g2, fun e => ?_⟩
      rw [← hcutΨ c hc, e, hΨ, mapOnTrace_apply hc, hc'.2] at g2
      exact hg g2
  refine ⟨μ.map S.cut, Ψ, κ₀.map Ψ, inferInstance, hΨm, inferInstance, fun D hD => ?_, ?_⟩
  · have hm : MeasurableSet {c : Curve | (E.toW c).finish ∈ Z ∧ (E.toW c, E.fromW c) ∈ D} :=
      ((meas_finish hZ).preimage (meas_toW hE)).inter (((meas_toW hE).prodMk (meas_fromW hE)) hD)
    have hD' : MeasurableSet ((fun p : Curve × Curve => (Ψ p.1, Ψ p.2)) ⁻¹' D) :=
      ((hΨm.comp measurable_fst).prodMk (hΨm.comp measurable_snd)) hD
    have e1 : d.law k {c : Curve | (E.toW c).finish ∈ Z ∧ (E.toW c, E.fromW c) ∈ D} =
        μ.map (fun ω => (S.cut ω, S.tail ω)) ((fun p : Curve × Curve => (Ψ p.1, Ψ p.2)) ⁻¹' D) := by
      show (chordal k d.w).map (fun c => c.map d.f) _ = _
      rw [Measure.map_apply_of_aemeasurable hfm hm, Measure.map_apply_of_aemeasurable (hG.1.prodMk hG.2.1) hD', hμ,
        Measure.restrict_apply' hlive]
      refine measure_congr ?_
      filter_upwards [hae, hlv] with c hc hv
      have e2 : (E.toW (c.map d.f), E.fromW (c.map d.f)) = (Ψ (S.cut c), Ψ (S.tail c)) := by
        refine Prod.ext (hcutΨ c hc).symm ?_
        have h3 : Ψ (S.tail c) = (S.tail c).map d.f := mapOnTrace_apply ((after_sub c hKc).trans hc)
        rw [h3]
        exact (through_map hc hd.2.1.2 hZ).2.1
      refine propext ⟨fun h => ⟨?_, hv.2 h.1⟩, fun h => ⟨hv.1 h.2, ?_⟩⟩
      · show (Ψ (S.cut c), Ψ (S.tail c)) ∈ D
        rw [← e2]; exact h.2
      · show (E.toW (c.map d.f), E.fromW (c.map d.f)) ∈ D
        rw [e2]; exact h.1
    rw [e1, hj, Measure.compProd_apply hD']
    refine lintegral_congr fun y => ?_
    rw [Kernel.map_apply _ hΨm]
    exact (Measure.map_apply hΨm (measurable_prodMk_left (x := Ψ y) hD)).symm
  · have h1 : ∀ᵐ y ∂(μ.map S.cut), (Ψ y).finish ∈ Z ∧ (Ψ y).through Z = Ψ y ∧ y.trace ⊆ closure half := by
      have hm : MeasurableSet {y : Curve | (Ψ y).finish ∈ Z ∧ (Ψ y).through Z = Ψ y ∧ y.trace ⊆ closure half} :=
        ((meas_finish hZ).preimage hΨm).inter ((measurableSet_eq_fun ((N37_3.measurable_through hZ).comp hΨm) hΨm).inter
          (N11_1Rep.meas_sub (isClosed_closure (s := half))))
      refine (ae_map_iff hcut.aemeasurable hm).2 ?_
      rw [hμ, ae_restrict_iff' hlive]
      filter_upwards [hae, hlv] with c hc hv hcl
      have h2 := hv.1 hcl
      rw [hcutΨ c hc]
      exact ⟨h2, through_twice hZ h2, hcs c hc⟩
    filter_upwards [hR, hκK, h1] with y hy hκy hy1
    obtain ⟨U, f, ν', -, -, ⟨a, t, ⟨hu, hra⟩, ht, hseg, hf, hν⟩, h4, h5⟩ := hy
    have hw : (d.after a t).w = a.reword d.w t := after_word hd.1.1 hu.good hu.word t
    have hlg : (d.after a t).w.legal := hw ▸ hu.legal t
    have hrd : (a.reword d.w t).ready := N5_2.ready_of_legal (hu.legal t)
    have hgd : (d.after a t).good := after_good hd hu.good ht (hw ▸ hrd)
    obtain ⟨m1, m2⟩ := zip_maps hu.good ht
    refine ⟨a, t, ⟨hu, hra, ht, ?_, ⟨hu.good.1, by rw [hu.good.2.1]; exact ENNReal.coe_lt_top, ht,
      segment_simple hu.good.1 hu.good.2.1 hu.inj ht⟩, hgd, hlg, hy1.1, hy1.2.1⟩, ?_⟩
    · rw [hseg, hΨ, mapOnTrace_apply hy1.2.2]
    · rw [Kernel.map_apply _ hΨm, hκy, ← h5, hν, AEMeasurable.map_map_of_aemeasurable hΨm.aemeasurable (hν ▸ h4)]
      show _ = (chordal k (d.after a t).w).map (fun c => c.map (d.after a t).f)
      rw [hw]
      refine Measure.map_congr ?_
      filter_upwards [ae_trace_half hk hrd] with c hc
      have e1 : c.map f = c.map (a.zipChart t) := N17_2Chart.map_congr hc hf
      show Ψ (c.map f) = _
      rw [e1, hΨ, mapOnTrace_apply (N17_2Comp.trace_map_subset half_compact hc m2 m1 isClosed_closure),
        N17_2Chart.map_map half_compact half_compact hc m2 m1 hd.2.1.2]
      rfl

end IGBlueprint.Lib.N14_1FinTrc
