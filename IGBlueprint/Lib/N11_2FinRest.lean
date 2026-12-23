import IGBlueprint.Lib.N11_2FinRestA
import IGBlueprint.Lib.N15_4FinTail

/-!
# Node 11.2: after the first visit of a circle the chord stays away from a smaller disk

`chart_free`: in the chart of the slit half-plane, by `Geo` and `Up`, the remaining chord misses the disk of radius `L / 4` with positive
probability. `rest_of`: the restart at the first visit of the circle of radius `L`, for a measurable set of first parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_2FinRest

open IGBlueprint IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N11_2FinDefs
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N1_1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- The paths that end at the pole and miss the disk. -/
def Fr (L : ℝ) : Set Curve := {d | d.finish = pole ∧ Disjoint d.trace (dsk L)}

theorem measurableSet_Fr (L : ℝ) : MeasurableSet (Fr L) :=
  (measurable_run 1 (measurableSet_singleton pole)).inter
    (N4_1.measurableSet_disjoint_trace ((isCompact_closedBall _ _).image OnePoint.continuous_coe))

theorem chart_free (HG : Geo) (HU : Up) {k l m p q : ℝ} (hk : ordinary k) (hl : -2 < l) (hm : -2 < m) (hp : 0 < p) (hq : 0 < q)
    {b : Curve} {h : SphereMap} {ρ : Side → ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hb : Stub b) (ht : ‖value b.finish‖ = L)
    (hlow : ∀ u ∈ Ico (0 : ℝ) 1, ‖value (b.run u)‖ < L) (hs : Slit b h ρ) :
    0 < chordal k (Word.two l m p q) {d | d.map h ∈ Fr (L / 4)} := by
  have hcont : ContinuousOn h (closure half) := hs.chart.1.2
  have h0 : h (pt 0) = b.finish := hs.chart.2.1
  have hpol : h pole = pole := hs.chart.2.2
  have hpd : pole ∉ dsk (L / 4) := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
  set A : Set Sph := {x | x ∈ closure half ∧ h x ∈ dsk (L / 4)} with hA
  have hAc : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_closure (isClosed_dsk _)
  have hAp : pole ∉ A := fun hx => hpd (by have := hx.2; rwa [hpol] at this)
  set Q : Set ℂ := pt ⁻¹' A with hQ
  have hQc : IsCompact Q := by
    have h1 : IsOpen Aᶜ := hAc.isOpen_compl
    have h2 := (OnePoint.isOpen_iff_of_mem (show pole ∈ Aᶜ from hAp)).1 h1
    have h3 : ((↑) : ℂ → Sph) ⁻¹' Aᶜᶜ = Q := by rw [compl_compl]; rfl
    exact h3 ▸ (by simpa [preimage_compl] using h2.2)
  have hQi : ∀ z ∈ Q, 0 ≤ z.im := fun z hz => mem_closure_half hz.1
  have hQr : ∀ z ∈ Q, z.re ≠ 0 := by
    intro z hz hre
    have hzi := hQi z hz
    have hzz : z = (z.im : ℂ) * Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp [hre]
    rcases hzi.lt_or_eq with h1 | h1
    · refine HG b h ρ L hL hb ht hlow hs z.im h1 ?_
      show h (pt _) ∈ _
      rw [← hzz]; exact hz.2
    · have h2 := hz.2
      rw [show z = 0 from Complex.ext hre h1.symm, h0] at h2
      obtain ⟨u, hu, e⟩ := h2
      rw [← e] at ht
      have h3 := mem_closedBall_zero_iff.1 hu
      change ‖u‖ = L at ht
      linarith
  have hord := (N10_6Fin.two_legal hp hq hl hm).1
  refine (HU k l m p q hk hl hm hp hq Q hQc hQi hQr).trans_le (measure_mono_ae ?_)
  filter_upwards [N3_2.ae_trace hk.1 hord] with d hd hdQ
  refine ⟨?_, ?_⟩
  · rw [N15_4Fin.finish_map_on hcont hd, hdQ.1, hpol]
  · rw [N19_2.trace_map_eq hd hcont, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hx'
    have hxA : x ∈ A := ⟨hd hx, hx'⟩
    have hxp : x ≠ pole := fun e => hAp (e ▸ hxA)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hxp
    exact Set.disjoint_left.1 hdQ.2 hx ⟨z, hxA, rfl⟩

/-- **After the first visit of the circle the chord stays away from a smaller disk with positive probability.** -/
theorem rest_of (HG : Geo) (HU : Up) (HO : Off) {k L t : ℝ} {r : Side → ℝ} (hk : ordinary k) (hr : ∀ s, -2 < r s)
    (hL : 0 < L) (hLt : L < t) {G : Set Curve} (hG : MeasurableSet G)
    (h : 0 < chordal k (two r t) {X | X.through (circ L) ∈ G}) :
    0 < chordal k (two r t) {X | X.finish = pole ∧ X.through (circ L) ∈ G ∧
      ∀ v ∈ Icc (X.firstTime (circ L)) 1, X.run v ∉ dsk (L / 4)} := by
  have ht : 0 < t := hL.trans hLt
  have hoff := HO k t r hk hr ht
  rw [word_law hk.1 r ht] at h hoff ⊢
  set σ := vs r ht with hσ
  set w := (Sh t ht).word σ with hw
  set K := circ L with hKd
  have hK : IsClosed K := isClosed_circ L
  have hleg : w.legal := (Sh t ht).legal fun s j => vs_low hr ht s j
  have hfine := N6_4Fin.ae_fine hk.1 hleg
  have hgood := N4_5I.C3a k w hk (N5_2.ready_of_legal hleg) hleg
  have hcir : ∀ᵐ X ∂chordal k w, Cir L X := by
    filter_upwards [hgood, hoff] with X h1 h2
    exact cir_of hL h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 fun s x h3 h4 => h2 s x h3 (h4.trans hLt.le)
  have hcir' : ∀ᵐ b ∂stageLaw k w, Cir L b.path :=
    ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hleg.1) hcir
  set S := N15_4Fin.setStop K with hS
  have hSv : S.Valid := N15_4Fin.setStop_valid hK
  have hc0 : c0 ∉ S.hits := by
    rintro ⟨u, hu⟩
    have h1 : c0.rep u ∈ c0.trace := by exact N17_2Chart.rep_mem_trace c0 u
    rw [trace_c0] at h1
    rw [h1] at hu
    obtain ⟨z, hz, e⟩ := hu
    rw [show z = 0 from OnePoint.coe_injective e, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hL.ne hz
  have hlive : ∀ X : Curve, Cir L X → X.finish = pole → X ∈ S.live := by
    intro X h1 h2
    refine ⟨⟨⟨_, h1.pos.le, h1.lt.le⟩, by rw [← N1_2.run_eq_rep]; exact h1.mem⟩, fun e => ?_⟩
    have h3 : (X.part 0 (X.firstTime K)).finish = X.finish := congrArg Curve.finish e
    rw [N31_6.finish_part, h2] at h3
    obtain ⟨z, -, e'⟩ := h1.mem
    exact OnePoint.coe_ne_infty _ (e'.trans h3)
  -- the stopped stages
  have hst : ∀ᵐ b ∂stageLaw k w, b.path ∈ S.live → ∃ u : ℝ≥0, u = (hitE S b).toNNReal ∧ 0 < u ∧
      b.segment u = b.path.through K ∧ N6_4Fin.Fine w b ∧ Cir L b.path ∧ ∃ ρ, Slit (b.segment u) (b.zipChart u) ρ := by
    filter_upwards [hfine, hcir'] with b hb hm hl
    have hpos : 0 < (hitE S b).toNNReal :=
      ENNReal.toNNReal_pos (hitE_ne_zero hSv hc0 hb.good) (hitE_lt_top hSv hb.good hl).ne
    have hseg := segment_hitE hSv hb.good hl
    have hstub : Stub (b.segment (hitE S b).toNNReal) := by rw [hseg]; exact hm.stub
    refine ⟨_, rfl, hpos, hseg, hb, hm, Slit.of_chart hstub ?_⟩
    obtain ⟨U, ⟨z, hz, hU⟩, h⟩ := zipChart_chord hb.good.2.2.1 hb.good.2.2.2 hb.good.1 hb.good.2.1 hpos
    have hUe : U = half \ (b.segment (hitE S b).toNNReal).trace := by
      obtain ⟨h', r', hs'⟩ := exists_slit hstub
      have h3 : IsPreconnected (half \ (b.segment (hitE S b).toNNReal).trace) := by
        rw [← hs'.chart.1.1.2.2.1.image_eq]
        exact (hs'.chart.1.1.1.2.isPreconnected).image _ hs'.chart.1.1.2.2.2.1
      rw [hU]
      exact h3.connectedComponentIn hz
    rwa [hUe] at h
  let Λ : Curve → Measure Curve := fun y =>
    if h : ∃ ρ, Slit y (segChart y) ρ then chordal k (cutD σ h.choose_spec) else 0
  have hΛ : ∀ {y : Curve} {ρ : Side → ℝ → ℝ} (_ : Stub y) (hs : Slit y (segChart y) ρ),
      Λ y = chordal k (cutD σ hs) := fun {y ρ} hy hs => by
    have h : ∃ ρ, Slit y (segChart y) ρ := ⟨ρ, hs⟩
    show (if h : ∃ ρ, Slit y (segChart y) ρ then _ else _) = _
    rw [dite_eq_left h, cutD_congr σ hy h.choose_spec hs fun _ _ => rfl]
  set B := Fr (L / 4) with hB
  have hBm : MeasurableSet B := measurableSet_Fr _
  obtain ⟨κ, ⟨hF', -, hκm, -, hrect⟩, hκ⟩ := restart_live hk.1 hleg.1 hSv (hfine.mono fun b hb => hb.good) hc0 (Λ := Λ)
    (R := fun _ f ν' => 0 < ν' {d | d.map f ∈ B}) (by
      filter_upwards [hst] with b hb hp
      obtain ⟨u, rfl, h1, h2, h3, h4, ρ, h5⟩ := hb hp
      have h6 := segChart_spec h3.good h1
      have hstub : Stub (b.segment (hitE S b).toNNReal) := by rw [h2]; exact h4.stub
      show _ = Λ (b.path.through K)
      rw [reword_cut σ h3 h1 hstub h5, ← h2, hΛ hstub (h5.congr h6), cutD_congr σ hstub h5 (h5.congr h6) h6]) (by
      filter_upwards [hst] with b hb hp
      obtain ⟨u, rfl, h1, h2, h3, h4, ρ, h5⟩ := hb hp
      have h6 := segChart_spec h3.good h1
      have h7 := h5.congr h6
      have key : ∀ y, b.segment (hitE S b).toNNReal = y → y = b.path.through K → 0 < Λ y {d | d.map (segChart y) ∈ B} := by
        rintro _ rfl e
        have hstub : Stub (b.segment (hitE S b).toNNReal) := by rw [e]; exact h4.stub
        obtain ⟨p, q, hp, hq, e'⟩ := cut_law hk.1 r ht h7
        rw [hΛ hstub h7, e']
        exact chart_free HG HU hk (hr _) (hr _) hp hq hL hstub (by rw [e]; exact h4.tip) (by rw [e]; exact h4.low) h7
      exact key _ h2 rfl)
  set μ := chordal k w with hμ
  have hae : ∀ᵐ X ∂μ, X ∈ S.live := by
    filter_upwards [hcir, hgood] with X h1 h2 using hlive X h1 h2.2.2.1
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hF' hκm hrect hκ
  have hκpos : ∀ᵐ c ∂μ, 0 < κ (S.cut c) B := by
    filter_upwards [ae_of_ae_map hF' hκ] with c hc
    obtain ⟨U, f, ν', -, -, h1, h2, h3⟩ := hc
    rw [← h3]
    exact h1.trans_le (Measure.le_map_apply h2 B)
  have hev : 0 < μ {c | S.cut c ∈ G ∧ S.tail c ∈ B} := by
    rw [hrect G B hG hBm]
    by_contra hn
    have hn' := nonpos_iff_eq_zero.1 (not_lt.1 hn)
    have hm : AEMeasurable (fun c => κ (S.cut c) B) (μ.restrict (S.cut ⁻¹' G)) :=
      (((Measure.measurable_coe hBm).comp_aemeasurable hκm).comp_aemeasurable hF').restrict
    have h1 := (lintegral_eq_zero_iff' hm).1 hn'
    have h2 : ∀ᵐ c ∂μ.restrict (S.cut ⁻¹' G), False := by
      filter_upwards [h1, ae_restrict_of_ae hκpos] with c h1 h2
      exact h2.ne' h1
    rw [ae_iff] at h2
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h2
    exact h.ne' h2
  refine hev.trans_le (measure_mono_ae ?_)
  filter_upwards [hgood, hcir] with c hgc hci hc
  obtain ⟨hcG, hcB⟩ := hc
  have hTI : c.firstTime K ∈ unitInterval := ⟨hci.pos.le, hci.lt.le⟩
  have hLc : 0 < Lc c := Lc_pos_of_ne (by
    show c.run 0 ≠ c.run 1
    rw [hgc.2.1, hgc.2.2.1]
    exact OnePoint.coe_ne_infty _)
  refine ⟨hgc.2.2.1, hcG, fun v hv hvd => ?_⟩
  refine Set.disjoint_left.1 hcB.2 ?_ hvd
  show c.run v ∈ (c.after (c.part 0 (c.firstTime K))).trace
  rw [N1_1.after_part c hTI hLc, N15_1.trace_part c hTI.1 hTI.2 le_rfl]
  exact mem_image_of_mem _ hv

end IGBlueprint.Lib.N11_2FinRest
