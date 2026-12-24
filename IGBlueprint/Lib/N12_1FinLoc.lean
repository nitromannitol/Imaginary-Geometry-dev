import IGBlueprint.Lib.N6_3FinTrans
import IGBlueprint.S04Local

/-!
# Node 12.1: null sets of initial germs under a local change of coordinates

`loc_null`: two chords whose words agree near the root up to a symmetric local map `Q`, read in two
charts which agree near the root up to `Q`, have the same null sets of initial germs. The proof is the
first clause of node 4.1 for the identity launch and the launch of `Q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint IGBlueprint.Lib.N6_3 IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N5_2Fin hiding rad

theorem mem_cl {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im :=
  ⟨fun h => N1_1.mem_closure_half h, fun h => N14_1.mem_closure_half_of_im h⟩

theorem exists_rad {S : Set Sph} (hS : IsCompact S) {y : Sph} (h0 : y ∉ S) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, S ⊆ outside y (rad M) := by
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun M _ => by rw [he]; exact empty_subset _⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hS.exists_isMinOn hne (continuous_sdist_map continuous_id y).continuousOn
  have hpos : 0 < sdist y x₀ := by
    rcases (IGBlueprint.Lib.sdist_nonneg y x₀).lt_or_eq with h | h
    · exact h
    · have hx : x₀ = y := (N1_2.eq_of_sdist_eq_zero h.symm).symm
      exact absurd (hx ▸ hx₀) h0
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hpos
  refine ⟨M₀, fun M hM z hz => ?_⟩
  rw [outside_eq]
  have h1 : sdist y x₀ ≤ sdist y z := isMinOn_iff.1 hmin z hz
  have h2 : rad M ≤ rad M₀ := rad_anti hM
  have h3 : rad M₀ < sdist y x₀ := hM₀
  show rad M ≤ sdist y z
  linarith

/-- Images of curves are cut far from the image of the root without changing small stubs. -/
theorem stub_through_map {E : Set Sph} (hEc : IsCompact E) {ψ : SphereMap} (hψ : Continuous ψ)
    (hψE : ψ (pt 0) ∉ ψ '' E) : ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ c : Curve, c.start = pt 0 →
      ((c.through E).map ψ).stub (rad M) = (c.map ψ).stub (rad M) := by
  obtain ⟨M₁, hM₁⟩ := exists_rad (hEc.image hψ) hψE
  have hE0 : pt 0 ∉ E := fun h => hψE ⟨_, h, rfl⟩
  refine ⟨M₁, fun M hM c h0 => ?_⟩
  set p := c.rep with hpdef
  have hc' : Curve.ofRaw p = c := N17_2Chart.ofRaw_rep c
  have hp0 : p 0 = pt 0 := by rw [← start_eq_rep]; exact h0
  have hmap : ∀ q : RawCurve, (Curve.ofRaw q).map ψ =
      Curve.ofRaw (N17_2Chart.comp ψ q (K := univ) hψ.continuousOn fun _ => mem_univ _) :=
    fun q => N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hψ.continuousOn
  by_cases hex : ∃ s, p s ∈ E
  · obtain ⟨σ, hσ, hmin⟩ := exists_first_raw p hEc.isClosed hex
    have hne : p σ ≠ p 0 := fun h => hE0 (by rw [← hp0, ← h]; exact hσ)
    have hσpos : 0 < (σ : ℝ) := by
      rcases eq_or_lt_of_le σ.2.1 with h | h
      · exact absurd (by rw [show σ = 0 from Subtype.ext h.symm]) hne
      · exact h
    have ht : c.through E = Curve.ofRaw (cutR p σ) := by
      rw [← hc']
      exact through_ofRaw (clock_pos_of_ne hne) hσ hmin
    rw [ht, hmap, ← hc', hmap]
    set q := N17_2Chart.comp ψ p (K := univ) hψ.continuousOn fun _ => mem_univ _ with hq
    have hcomm : N17_2Chart.comp ψ (cutR p σ) (K := univ) hψ.continuousOn
        (fun _ => mem_univ _) = cutR q σ := ContinuousMap.ext fun _ => rfl
    rw [hcomm]
    refine stub_cutR hσpos (rad_pos M) ?_
    have hq0 : q 0 = ψ (pt 0) := by
      show ψ (p 0) = _
      rw [hp0]
    have hout := hM₁ M hM ⟨p σ, hσ, rfl⟩
    rw [outside_eq] at hout
    rw [hq0]
    exact hout
  · have hall : ∀ s : unitInterval, c.rep s ∉ E := fun s hs => hex ⟨s, hs⟩
    have ht : c.through E = c := by
      show c.part 0 (c.firstTime E) = c
      rw [N2_9.firstTime_eq_one hall, N1_1.part_zero_one]
    rw [ht]

/-- A null set of chords, as a null set of the paired law. -/
theorem paired_null {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {G : Set Curve}
    (hG : MeasurableSet G) : paired k w (Prod.fst ⁻¹' G) = chordal k w G := by
  rw [← paired_fst hk hw, Measure.map_apply measurable_fst hG]

theorem loc_null {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ready) (hv : v.ready) {R : ℝ} {Q : ℂ → ℂ}
    (hQ : Sym R Q)
    (hm : ∀ x : ℝ, |x| < R → ((x ∈ w.marks ↔ (Q x).re ∈ v.marks) ∧
      (x ∉ w.marks → w.heights k x = v.heights k (Q x).re)))
    {F F' : SphereMap} (hF : Continuous F) (hF' : Continuous F') (iF : InjOn F (closure half))
    (iF' : InjOn F' (closure half))
    (he : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → F (pt z) = F' (pt (Q z))) {N : Set Curve}
    (hN : Germ stubSeq N) (h0 : chordal k v {d | d.map F' ∈ N} = 0) :
    chordal k w {c | c.map F ∈ N} = 0 := by
  have hRp := hQ.pos
  obtain ⟨b, hb, hb0⟩ := hQ.exists_lift
  have h1 : 0 < R / 4 := by positivity
  have h2 : R / 4 < R / 3 := by linarith
  have h3 : R / 3 < R / 2 := by linarith
  have h4 : R / 2 < R := by linarith
  have h5 : 0 < R / 2 := by positivity
  set M := nst (R / 4) (R / 3) (R / 2) with hM
  set B := lau v Q b with hBdef
  have hMv : M.valid := nst_valid h1 h2 h3
  have hB : B.valid M := lau_valid hQ h5 h4 hv hb
  have hA : (N37_3.idLaunch w).valid M := N37_3.idLaunch_valid hMv hw
  have hmatch : (N37_3.idLaunch w).matchesOn M k B := by
    intro x hx
    have hx3 : |x| < R := (abs_lt.2 hx).trans h4
    exact ⟨(hm x hx3).1, ⟨0, tendsto_const_nhds, lift_tendsto hb hb0 hx3⟩, (hm x hx3).2⟩
  have hEq := ((IGBlueprint.n4_1 k hk).1 M _ B hMv hA hB hmatch).1
  have hNm : MeasurableSet N := germ_measurable (measurable_stub _) hN
  set T : Set Curve := (fun e : Curve => e.map F) ⁻¹' N with hT
  have hTm : MeasurableSet T := N61_1.measurable_cmap hF hNm
  have hT'm : MeasurableSet ((fun e : Curve => e.map F') ⁻¹' N) := N61_1.measurable_cmap hF' hNm
  have hmem : ∀ z ∈ cdisk (R / 4), pt z ∈ closure half := fun z hz => mem_cl.2 hz.1
  have harc : ∀ p ∈ M.inner.edge.trace, ∃ z ∈ cdisk (R / 4), z ≠ 0 ∧ p = pt z := by
    rintro _ hx
    obtain ⟨s, hs, rfl⟩ := mem_arc_trace hx
    have hn := norm_arcF h1.le s
    refine ⟨arcF (R / 4) s, ?_, fun h => ?_, rfl⟩
    · refine ⟨?_, hn.le⟩
      show 0 ≤ (arcF (R / 4) s).im
      rw [arcF_im]
      exact mul_nonneg h1.le (Real.sin_nonneg_of_mem_Icc (mem_Icc_pi hs))
    · rw [h, norm_zero] at hn
      linarith
  have h0m : pt 0 ∈ closure half := mem_cl.2 le_rfl
  -- the identity side
  have hEA : IsCompact M.inner.edge.trace := N4_1.isCompact_trace _
  have hFA : F (pt 0) ∉ F '' M.inner.edge.trace := by
    rintro ⟨p, hp, hpe⟩
    obtain ⟨z, hz, hz0, rfl⟩ := harc p hp
    exact hz0 (OnePoint.coe_injective (iF (hmem z hz) h0m hpe))
  obtain ⟨MA, hMA⟩ := stub_through_map hEA hF hFA
  -- the other side
  set E := B.embed '' M.inner.edge.trace with hE
  have hEc : IsCompact E := (N4_1.isClosed_E hMv hB).isCompact
  have hdb : ∀ z ∈ cdisk (R / 4), z ∈ ball (0 : ℂ) R := fun z hz => cdisk_sub_ball (by linarith) hz
  have hQm : ∀ z ∈ cdisk (R / 4), pt (Q z) ∈ closure half := fun z hz => by
    refine mem_cl.2 ?_
    rcases hz.1.lt_or_eq with h | h
    · exact (hQ.up z (hdb z hz) h).le
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h.symm)
      rw [e, hQ.real z.re (Sym.mem_ball_real.1 (e ▸ hdb z hz))]
  have hFB : F' (pt 0) ∉ F' '' E := by
    rintro ⟨_, ⟨p, hp, rfl⟩, hpe⟩
    obtain ⟨z, hz, hz0, rfl⟩ := harc p hp
    have h6 : Q z = 0 := OnePoint.coe_injective (iF' (hQm z hz) h0m hpe)
    exact hz0 (hQ.inj (hdb z hz) (mem_ball_self hRp) (h6.trans hQ.zero.symm))
  obtain ⟨MB, hMB⟩ := stub_through_map hEc hF' hFB
  have hBT : B.experiment M k (Prod.fst ⁻¹' T) = 0 := by
    have hSm : AEMeasurable (fun x : Curve × HField => (B.segment M x.1, B.localField M k x.2))
        (paired k v) :=
      ((N4_1.aemeasurable_segment_curve hk hMv hB).comp_measurable measurable_fst).prodMk
        ((N4_1.measurable_localField hMv hB k).comp measurable_snd).aemeasurable
    show (paired k v).map _ _ = 0
    rw [Measure.map_apply_of_aemeasurable hSm (measurable_fst hTm), ← h0,
      show chordal k v {d | d.map F' ∈ N} = chordal k v ((fun e : Curve => e.map F') ⁻¹' N) from rfl,
      ← paired_null hk hv.1 hT'm]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [N37_3.ae_paired_geom hk hv.1] with x hx
    show (B.segment M x.1).map F ∈ N ↔ x.1.map F' ∈ N
    obtain ⟨c1, c2, c3⟩ := launch_facts (c := x.1) hQ h1 h2 h3 h4 hv hb hx.1 hx.2
    have e1 : (B.segment M x.1).map F = (x.1.through E).map F' := by
      have hK := N4_1.isCompact_trace (x.1.through E)
      show ((x.1.through E).map (InverseOn B.embed (closure (onSphere M.outer.inside)))).map F = _
      rw [N17_2Chart.map_map hK isCompact_univ subset_rfl c1 (fun _ _ => mem_univ _) hF.continuousOn]
      refine N17_2Chart.map_congr subset_rfl fun p hp => ?_
      obtain ⟨t, ht, rfl⟩ := (N6_3Fin.trace_through x.1 E).subset hp
      obtain ⟨z, hz, hzt⟩ := c3 t ht
      rw [hzt]
      show F (InverseOn _ _ (pt (Q z))) = F' (pt (Q z))
      rw [c2 z hz]
      exact he z hz.1 (hz.2.trans_lt (by linarith))
    rw [e1]
    exact germ_congr hN MB (hMB MB le_rfl x.1 hx.1)
  have hAT := hEq.1 hBT
  have hSm : AEMeasurable (fun x : Curve × HField => ((N37_3.idLaunch w).segment M x.1,
      (N37_3.idLaunch w).localField M k x.2)) (paired k w) :=
    ((N4_1.aemeasurable_segment_curve hk hMv hA).comp_measurable measurable_fst).prodMk
      ((N4_1.measurable_localField hMv hA k).comp measurable_snd).aemeasurable
  change (paired k w).map _ _ = 0 at hAT
  rw [Measure.map_apply_of_aemeasurable hSm (measurable_fst hTm)] at hAT
  show chordal k w T = 0
  rw [← paired_null hk hw.1 hTm, ← hAT]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [N37_3.ae_paired_geom hk hw.1] with x hx
  show x.1.map F ∈ N ↔ ((N37_3.idLaunch w).segment M x.1).map F ∈ N
  rw [N37_3.segment_id hMv w hx.1 hx.2]
  exact (germ_congr hN MA (hMA MA le_rfl x.1 hx.1)).symm

end IGBlueprint.Lib.N12_1Fin
