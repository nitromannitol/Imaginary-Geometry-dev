import IGBlueprint.Lib.N14_1FinTrcRomDefs
import IGBlueprint.Lib.N11_3FinMkvB

/-!
# Node 14.1, room at a tip: node 11.3 for the stages which occur

`markovU` is `N11_3Fin.markov` with `beyondU` in place of `Tube.beyond`. The proof is the same: the hypothesis is used only for
stages with `Usable`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N14_1FinTrcRom

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N11_1FinFin IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

variable {k δ p B : ℝ} {N : ℕ} {T : Tube} {r : Side → ℝ} {Z : Set Sph} {d : ChordData} {a : Stage} {t : ℝ≥0}

/-- **The lower bound for the rest after a fixed arc.** -/
theorem follow_lowU (hk : ordinary k) (hd : d.good) (hl : d.w.legal) (hu : Usable d.w a) (ht : 0 < t)
    (h2 : (d.after a t).good → T.room (d.after a t) r δ → p ≤ (T.complete (d.after a t) k).real univ)
    (hb : beyondU T d r δ ((a.segment t).map d.f)) :
    ENNReal.ofReal p ≤ chordal k (a.reword d.w t) {e | e.trace ⊆ closure half ∧
      T.follows ((e.map (segChart (a.segment t))).map d.f)} := by
  have ha := hu.good
  have hw : (d.after a t).w = a.reword d.w t := after_word hd.1.1 ha hu.word t
  have hrd : (a.reword d.w t).ready := N5_2.ready_of_legal (hu.legal t)
  have hg : (d.after a t).good := after_good hd ha ht (hw ▸ hrd)
  have hroom := hb a t hu ⟨ha.1, by rw [ha.2.1]; exact ENNReal.coe_lt_top, ht, segment_simple ha.1 ha.2.1 hu.inj ht⟩ rfl
  have h3 := h2 hg hroom
  obtain ⟨m1, m2⟩ := zip_maps ha ht
  have := N11_3Fin.law_prob hk hg
  refine (ENNReal.ofReal_le_ofReal h3).trans (ENNReal.ofReal_toReal_le.trans ?_)
  have hae := ae_trace_half hk hrd
  unfold Tube.complete inChart
  rw [hw, Measure.map_apply_of_aemeasurable (N17_2Chart.aemeasurable_map half_compact hg.2.1.2
    (ae_restrict_of_ae hae)) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  refine measure_mono_ae ?_
  filter_upwards [hae] with e he
  rintro ⟨-, h4⟩
  refine ⟨he, ?_⟩
  rw [N17_2Chart.map_congr he (segChart_spec ha ht), N17_2Chart.map_map half_compact half_compact he m2 m1 hd.2.1.2]
  exact h4

/-- **The restart at the first hit in the half-plane.** -/
theorem restartU (hk : ordinary k) (hd : d.good) (hl : d.w.legal) (hT : T.valid) (hZ : IsClosed Z) (h0 : d.launch ∉ Z)
    (h2 : ∀ (a : Stage) (t : ℝ≥0), a ∈ GoodSt → a ∈ wordM d.w → (d.after a t).good → T.room (d.after a t) r δ →
      p ≤ (T.complete (d.after a t) k).real univ) :
    let S := setStop (closure half ∩ d.f ⁻¹' Z)
    ∃ κ : Curve → ℝ≥0∞, Measurable κ ∧
      (∀ G, MeasurableSet G → ∫⁻ y in G, κ y ∂(((chordal k d.w).restrict S.live).map S.cut) =
        (chordal k d.w).restrict S.live {c | S.cut c ∈ G ∧ S.tail c ∈ Foll d T}) ∧
      ∀ᵐ y ∂(((chordal k d.w).restrict S.live).map S.cut), beyondU T d r δ (y.map d.f) → ENNReal.ofReal p ≤ κ y := by
  intro S
  have hS : S.Valid := setStop_valid (hd.2.1.2.preimage_isClosed_of_isClosed isClosed_closure hZ)
  have hus := ae_usable hk hl hd.1
  have hc0 : c0 ∉ S.hits := by
    rintro ⟨t, ht⟩
    have h1 : c0.rep t = pt 0 := by
      rw [← N1_2.run_eq_rep]; exact c0_run t.2
    rw [h1] at ht
    exact h0 ht.2
  obtain ⟨κ, ⟨hF', -, hκm, -, hrect⟩, hκ⟩ := restart_live hk.1 hd.1.1 hS (hus.mono fun a h => h.good) hc0
    (Λ := fun y => chordal k (segWord d.w y))
    (by
      filter_upwards [hus] with a ha hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha.good) (hitE_lt_top hS ha.good hp).ne
      show chordal k (a.reword d.w (hitE S a).toNNReal) = chordal k (segWord d.w (S.cut a.path))
      rw [reword_eq_segWord d.w ha.good ha.word hpos, segment_hitE hS ha.good hp])
    (R := fun c f ν' => MapsTo f (closure half) (closure half) ∧ ContinuousOn f (closure half) ∧
      (beyondU T d r δ (c.map d.f) → ENNReal.ofReal p ≤ ν' {e | e.trace ⊆ closure half ∧ T.follows ((e.map f).map d.f)}))
    (by
      filter_upwards [hus] with a ha hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha.good) (hitE_lt_top hS ha.good hp).ne
      have hseg := segment_hitE hS ha.good hp
      obtain ⟨m1, m2⟩ := zip_maps ha.good hpos
      have hsp := segChart_spec ha.good hpos
      have hlow := follow_lowU (T := T) (r := r) (δ := δ) (p := p) hk hd hl ha hpos (h2 a _ ha.good ha.word)
      rw [reword_eq_segWord d.w ha.good ha.word hpos] at hlow
      rw [hseg] at hsp hlow
      exact ⟨m1.congr hsp.symm, m2.congr hsp, hlow⟩)
  set μ := (chordal k d.w).restrict S.live with hμ
  have hFm := foll_meas hd hT
  have hκB : AEMeasurable (fun y => κ y (Foll d T)) (μ.map S.cut) := (Measure.measurable_coe hFm).comp_aemeasurable hκm
  refine ⟨hκB.mk _, hκB.measurable_mk, fun G hG => ?_, ?_⟩
  · rw [hrect G _ hG hFm, setLIntegral_map hG hκB.measurable_mk hS.2.1]
    exact lintegral_congr_ae (ae_restrict_of_ae (ae_of_ae_map hF' hκB.ae_eq_mk.symm))
  · filter_upwards [hκ, hκB.ae_eq_mk] with y hy e hb
    obtain ⟨U, f, ν', -, -, ⟨m1, m2, h3⟩, h4, h5⟩ := hy
    rw [← e, ← h5]
    refine (h3 hb).trans (le_trans (measure_mono fun e he => ?_) (Measure.le_map_apply h4 _))
    exact ⟨N17_2Comp.trace_map_subset half_compact he.1 m2 m1 isClosed_closure, he.2⟩

/-- **Node 11.3, the first fact, with `beyondU`.** -/
theorem markovU : ∀ (k δ B : ℝ), ordinary k → 0 < δ → 0 < B → ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) →
    ∃ p, 0 < p ∧ ∀ (d : ChordData) (T : Tube) (Z : Set Sph), d.good → d.bounded N B → d.w.legal → T.valid → T.n ≤ N →
      IsClosed Z → d.goal ∉ Z → ∃ q : Curve → ℝ≥0∞, Measurable q ∧
        (∀ S, MeasurableSet S → ∫⁻ y in S, q y ∂((d.law k).map fun c => c.through Z) ≤
          d.law k {z | z.through Z ∈ S ∧ T.follows (z.after (z.through Z))}) ∧
        ∀ᵐ y ∂((d.law k).map fun c => c.through Z), y.finish ∈ Z → y.start ∉ Z → beyondU T d r δ y →
          ENNReal.ofReal p ≤ q y := by
  intro k δ B hk hδ hB N r hr
  obtain ⟨p, hp, h11⟩ := N11_2Fin.n11_2 k δ B hk hδ hB N r hr
  refine ⟨p, hp, fun d T Z hd hb hl hT hN hZ hg => ?_⟩
  have hends := ae_ends hk hd hl
  have hthr : Measurable fun c : Curve => c.through Z := N37_3.measurable_through hZ
  by_cases h0 : d.launch ∈ Z
  · refine ⟨0, measurable_const, fun S _ => by simp, ?_⟩
    have h1 : ∀ᵐ y ∂((d.law k).map fun c => c.through Z), y.start ∈ Z := by
      refine (ae_map_iff (p := fun y : Curve => y.start ∈ Z) hthr.aemeasurable (meas_start hZ)).2 ?_
      filter_upwards [hends] with z hz
      rw [through_start z hZ, hz.1]; exact h0
    filter_upwards [h1] with y hy _ h2
    exact absurd hy h2
  have := law_prob hk hd
  have hw := hd.1
  have hpr : IsProbabilityMeasure (chordal k d.w) := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  set K := closure half ∩ d.f ⁻¹' Z with hK
  obtain ⟨κ, k1, k2, k3⟩ := restartU (T := T) (r := r) (δ := δ) (p := p) hk hd hl hT hZ h0 fun a t ha hm hg' hroom =>
    h11 (d.after a t) T hg' (after_lengths hw.1 hb ha hm t) hT hN hroom
  set S := setStop K with hSd
  have hS : S.Valid := setStop_valid (hd.2.1.2.preimage_isClosed_of_isClosed isClosed_closure hZ)
  set μ := (chordal k d.w).restrict S.live with hμ
  set ν := μ.map S.cut with hν
  set Ψ := mapOnTrace (closure half) d.f with hΨ
  have hΨm : Measurable Ψ := measurable_mapOnTrace half_compact hd.2.1.2
  have hcut : Measurable S.cut := hS.2.1
  have hae := ae_trace_half hk hw
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map half_compact hd.2.1.2 hae
  have hfin : ∀ᵐ c ∂chordal k d.w, (c.map d.f).start = d.launch ∧ (c.map d.f).finish = d.goal :=
    ae_of_ae_map hfm hends
  have hle : ∀ G, MeasurableSet G → ∫⁻ y in G, κ y ∂ν ≤ ν G := fun G hG => by
    rw [k2 G hG, hν, Measure.map_apply hcut hG]
    exact measure_mono fun c hc => hc.1
  -- the density on the physical arcs
  set θ := (ν.withDensity κ).map Ψ with hθ
  have hθle : θ ≤ ν.map Ψ := by
    refine Measure.le_iff.2 fun G hG => ?_
    rw [hθ, Measure.map_apply hΨm hG, Measure.map_apply hΨm hG, withDensity_apply _ (hΨm hG)]
    exact hle _ (hΨm hG)
  have hθf : IsFiniteMeasure θ := isFiniteMeasure_of_le _ hθle
  set m := θ.rnDeriv (ν.map Ψ) with hm
  have hmm : Measurable m := Measure.measurable_rnDeriv _ _
  have hmi : ∀ G, MeasurableSet G → ∫⁻ y in G, m y ∂(ν.map Ψ) = ∫⁻ y in Ψ ⁻¹' G, κ y ∂ν := fun G hG => by
    rw [← withDensity_apply _ hG, hm, Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hθle), hθ,
      Measure.map_apply hΨm hG, withDensity_apply _ (hΨm hG)]
  set A : Set Curve := {y | y.finish ∈ Z ∧ y.start ∉ Z} with hA
  have hAm : MeasurableSet A := (meas_finish hZ).inter (meas_start hZ).compl
  -- the arcs in `A` are the images of the live cuts
  have hcs : ∀ c : Curve, c.trace ⊆ closure half → (S.cut c).trace ⊆ closure half := fun c hc =>
    (N11_1Rep.prefix_sub (through_pre c K)).trans hc
  have hcutΨ : ∀ c : Curve, c.trace ⊆ closure half → Ψ (S.cut c) = (c.map d.f).through Z := fun c hc => by
    rw [hΨ, mapOnTrace_apply (hcs c hc)]
    exact (through_map hc hd.2.1.2 hZ).1.symm
  have hthf : AEMeasurable (fun c : Curve => (c.map d.f).through Z) (chordal k d.w) := hthr.comp_aemeasurable hfm
  have hlaw : (d.law k).map (fun c => c.through Z) = (chordal k d.w).map fun c => (c.map d.f).through Z := by
    show ((chordal k d.w).map fun c => c.map d.f).map _ = _
    rw [AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable hfm]; rfl
  have hA1 : ((d.law k).map fun c => c.through Z).restrict A ≤ ν.map Ψ := by
    refine Measure.le_iff.2 fun G hG => ?_
    rw [Measure.restrict_apply hG, hlaw, Measure.map_apply_of_aemeasurable hthf (hG.inter hAm), Measure.map_apply hΨm hG, hν,
      Measure.map_apply hcut (hΨm hG), hμ, Measure.restrict_apply (hcut (hΨm hG))]
    refine measure_mono_ae ?_
    filter_upwards [hae, hfin] with c hc hc'
    rintro ⟨g1, g2, -⟩
    refine ⟨by show Ψ (S.cut c) ∈ G; rw [hcutΨ c hc]; exact g1, (through_map hc hd.2.1.2 hZ).2.2 g2, fun e => ?_⟩
    beta_reduce at g2
    rw [← hcutΨ c hc, e, hΨ, mapOnTrace_apply hc, hc'.2] at g2
    exact hg g2
  have hR : ∀ᵐ y ∂ν, y.trace ⊆ closure half := by
    refine (ae_map_iff (p := fun y : Curve => y.trace ⊆ closure half) hcut.aemeasurable
      (IGBlueprint.Lib.N11_1Rep.meas_sub (isClosed_closure (s := half)))).2 ?_
    filter_upwards [ae_restrict_of_ae hae] with c hc using hcs c hc
  have hlow := fibre_low (η := ν) hΨm k1 hmm (c := 1) (p := ENNReal.ofReal p) ENNReal.one_ne_top
    (fun G hG => by rw [one_mul, hmi G hG]) (Q := fun y => beyondU T d r δ (y.map d.f)) (O := fun x => beyondU T d r δ x) k3 hR
    (fun x hx u hu e => by rw [hΨ, mapOnTrace_apply hu] at e; rw [e]; exact hx)
  refine ⟨A.indicator m, hmm.indicator hAm, fun G hG => ?_, ?_⟩
  · rw [lintegral_indicator hAm, Measure.restrict_restrict hAm, inter_comm, ← Measure.restrict_restrict hG]
    refine (lintegral_mono' (Measure.restrict_mono le_rfl hA1) le_rfl).trans ?_
    rw [hmi G hG, k2 _ (hΨm hG)]
    refine ((Measure.restrict_apply_le _ _).trans ?_).trans (Measure.le_map_apply hfm _)
    refine measure_mono_ae ?_
    filter_upwards [hae] with c hc
    rintro ⟨g1, -, g2⟩
    refine ⟨by show (c.map d.f).through Z ∈ G; rw [← hcutΨ c hc]; exact g1, ?_⟩
    show T.follows ((c.map d.f).after ((c.map d.f).through Z))
    rw [(through_map hc hd.2.1.2 hZ).2.1]; exact g2
  · have h1 := (ae_restrict_iff' hAm).1 (hA1.absolutelyContinuous.ae_le hlow)
    filter_upwards [h1] with y hy g1 g2 g3
    rw [indicator_of_mem (show y ∈ A from ⟨g1, g2⟩)]
    simpa using hy ⟨g1, g2⟩ g3

end IGBlueprint.Lib.N14_1FinTrcRom
