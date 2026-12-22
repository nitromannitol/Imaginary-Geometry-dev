import IGBlueprint.Lib.N6_4FinCouple
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N6_4FinMiss
import IGBlueprint.Lib.N6_4FinJoin
import IGBlueprint.Lib.N5_3FinArms

/-!
# Node 6.4: absolute continuity of the chart image (Lemma G)

`chart_ac`: for an inclusion `F` with missing interval `[a, b]`, the law of `chordal k (wa l β a b)`
read through `F` is absolutely continuous with respect to `chordal k (wb F l β)`.

The coupling of `exists_couple` makes the two chords agree up to the far part, the restart of both
chords there is the same law read through `F` (`restart_eq`), and countably many lenses cover almost
every chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov

variable {k a b β j j' : ℝ} {l : Marks} {F : SphereMap}

theorem cont_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- What the coupling says about one pair of chords. -/
theorem pair_split (I : Incl F a b) (hj' : 0 < j') {c₀ c : Curve} (hs₀ : c₀.Simple)
    (hc₀ : halfChord c₀) (hs : c.Simple) (hc : halfChord c) (hj : 0 < j)
    (he : ((farStop j).cut c₀).map F = (farStop j').cut c) :
    (c₀ ∈ (farStop j).live → c ∈ (farStop j').live) ∧
      (c₀ ∉ (farStop j).live → c₀.map F = c) := by
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  constructor
  · intro h
    obtain ⟨τ, hτ, hcut, -⟩ := live_split hj hs₀ hc₀ h
    refine ⟨mem_hits hc.2.1, fun h1 => ?_⟩
    have h2 : (((farStop j).cut c₀).map F).finish = pole := by rw [he, h1]; exact hc.2.1
    rw [hcut, finish_part_map hc₀.2.2 I.cont le_rfl hτ.1.le hτ.2.le, ← I.top] at h2
    have h3 := I.inj (hc₀.2.2 (N9_8.run_mem_trace c₀ τ)) N17_2Chart.pole_mem h2
    exact absurd (hs₀ ⟨hτ.1.le, hτ.2.le⟩ h1I (h3.trans hc₀.2.1.symm)) hτ.2.ne
  · intro h
    rw [cut_dead hc₀.2.1 h] at he
    rw [he]
    by_contra hne
    obtain ⟨τ, hτ, hcut, -⟩ := live_split hj' hs hc ⟨mem_hits hc.2.1, hne⟩
    have h2 : (c₀.map F).finish = pole := by
      rw [finish_map_on hc₀.2.2 I.cont, hc₀.2.1, I.top]
    rw [he, hcut, N1_1J.part_finish] at h2
    exact absurd (hs ⟨hτ.1.le, hτ.2.le⟩ h1I (h2.trans hc.2.1.symm)) hτ.2.ne

/-- **One lens.** Among the chords whose path to the far part stays in the lens, the image chord
avoids every null set of the target law. -/
theorem local_null (hL : LaunchClause k) (hC : CorrClause k) (hk : flowing k) (I : Incl F a b)
    (hl : LeftList l) (hβ : -2 < β) (hcum : ∀ r, 0 ≤ r → -2 < cl l r) (hj : j ∈ Ioo a b)
    {a₀ b₀ s : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a) (hb : b < b₀) (hs : 0 < s) (hs1 : s < 1)
    {E : Set Curve} (hE : MeasurableSet E) (hν : chordal k (wb F l β) E = 0) :
    ∀ᵐ c₀ ∂chordal k (wa l β a b), (∀ y ∈ ((farStop j).cut c₀).trace, ∃ x ∈ closure half,
      x ∉ realPt '' Icc a₀ (lensQ a₀ b₀ s) ∧ lens a₀ b₀ s x = y) → c₀.map F ∉ E := by
  obtain ⟨j', hj'⟩ := I.gap
  have hj0 : 0 < j := I.apos.trans hj.1
  have hj0' : 0 < j' := gap_pos I hj'
  have hj₀ : j ∈ Ioo a₀ b₀ := ⟨ha.trans hj.1, hj.2.trans hb⟩
  have h₀ : a₀ < b₀ := hj₀.1.trans hj₀.2
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hla := legal_wa hl I.apos I.ab hβ hcum
  have hlb := legal_wb I hl hβ hcum
  obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := exists_couple hL hC hk.1 I hl hβ hcum ha₀ ha hb hs hs1
  set L := lens a₀ b₀ s with hLdef
  set q := lensQ a₀ b₀ s with hq
  have IL : Incl L a₀ q := lens_incl ha₀ h₀ hs hs1
  have hgap : realPt j ∉ L '' closure half := lens_gap h₀ hs hs1 ha₀ hj₀
  have IG : Incl (F ∘ L) a₀ q := I.comp IL fun x hx => by
    obtain ⟨y, hy, he⟩ := lens_real ha₀ h₀ hs hx
    exact ⟨y, fun h => hy ⟨ha.le.trans h.1, h.2.trans hb.le⟩, he⟩
  set wA := wa l β a b with hwA
  set wB := wb F l β with hwB
  have hPA : IsProbabilityMeasure (chordal k wA) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hla.1
  have hPB : IsProbabilityMeasure (chordal k wB) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hlb.1
  have hS := farStop_valid j
  have hS' := farStop_valid j'
  obtain ⟨Ka, hKa, hRa⟩ := restart_far hk.1 hla hj0
  obtain ⟨Kb, hKb, hRb⟩ := restart_far hk.1 hlb hj0'
  obtain ⟨κ, hκm, hκ, -⟩ := N1_1.map_pair_eq_compProd hKa
  have hMm := measurable_mapM I.cont
  -- the target side
  have hbE : ∀ᵐ c ∂chordal k wB, c ∉ E := measure_eq_zero_iff_ae_notMem.1 hν
  have hgb := N5_3Fin.legal_good hk' hlb
  have hga := N5_3Fin.legal_good hk' hla
  have hSb : MeasurableSet {p : Curve × Curve | N1_1J.joinC p ∉ E} :=
    N1_1J.measurable_joinC hE.compl
  have hb1 : ∀ᵐ x ∂((chordal k wB).restrict (farStop j').live).map (farStop j').cut,
      ∀ᵐ d ∂Kb x, (x, d) ∈ {p : Curve × Curve | N1_1J.joinC p ∉ E} := by
    refine N5_2Fin.ae_kernel_of_ae hKb hSb ?_
    rw [ae_restrict_iff' (measurableSet_live hS')]
    filter_upwards [hbE, hgb] with c h1 h2 h3
    obtain ⟨τ, hτ, hcut, htail⟩ := live_split hj0' h2.1 h2.2 h3
    have h4 := map_joinC h2.1 h2.2.2.2 continuousOn_id (injOn_id _) hτ
    have e : ∀ {x : Curve}, x.map id = x := fun {x} => by
      rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) continuousOn_id]
      exact N17_2Chart.ofRaw_rep x
    rw [e, e, e] at h4
    show N1_1J.joinC ((farStop j').cut c, (farStop j').tail c) ∉ E
    rw [hcut, htail, h4]
    exact h1
  have hb2 : ∀ᵐ c ∂chordal k wB, c ∈ (farStop j').live →
      (∀ᵐ d ∂Kb ((farStop j').cut c), N1_1J.joinC ((farStop j').cut c, d) ∉ E) ∧
        Reads k wB j' ((farStop j').cut c) (Kb ((farStop j').cut c)) := by
    rw [← ae_restrict_iff' (measurableSet_live hS')]
    filter_upwards [ae_of_ae_map hKb.1 hb1, ae_of_ae_map hKb.1 hRb] with c h1 h2
    exact ⟨h1, h2⟩
  -- the source side
  have ha1 : ∀ᵐ x ∂((chordal k wA).restrict (farStop j).live).map (farStop j).cut,
      ∀ᵐ d ∂Ka x, (x, d) ∈ {p : Curve × Curve | p.2.trace ⊆ closure half} := by
    refine N5_2Fin.ae_kernel_of_ae hKa
      (measurable_snd (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet) ?_
    rw [ae_restrict_iff' (measurableSet_live hS)]
    filter_upwards [hga] with c h2 h3
    obtain ⟨τ, hτ, -, htail⟩ := live_split hj0 h2.1 h2.2 h3
    show ((farStop j).tail c).trace ⊆ closure half
    rw [htail]
    exact (trace_part_sub hτ.1.le hτ.2.le le_rfl).trans h2.2.2.2
  have ha2 : ∀ᵐ c ∂chordal k wA, c ∈ (farStop j).live →
      (∀ᵐ d ∂Ka ((farStop j).cut c), d.trace ⊆ closure half) ∧
        Reads k wA j ((farStop j).cut c) (Ka ((farStop j).cut c)) ∧
        κ ((farStop j).cut c) = Ka ((farStop j).cut c) := by
    rw [← ae_restrict_iff' (measurableSet_live hS)]
    filter_upwards [ae_of_ae_map hKa.1 ha1, ae_of_ae_map hKa.1 hRa, ae_of_ae_map hKa.1 hκ]
      with c h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the measurable events
  set T : Set (Curve × Curve) := {p | N1_1J.joinC (mapM F p.1, mapM F p.2) ∉ E} with hT
  have hTm : MeasurableSet T := (N1_1J.measurable_joinC.comp
    ((hMm.comp measurable_fst).prodMk (hMm.comp measurable_snd))) hE.compl
  set D : Set Curve := {y | κ y (Prod.mk y ⁻¹' Tᶜ) = 0} with hD
  have hDm : MeasurableSet D :=
    (Kernel.measurable_kernel_prodMk_left hTm.compl) (measurableSet_singleton 0)
  set A : Set Curve := {c | ((farStop j).cut c).trace ⊆ L '' closure half ∧
    Disjoint ((farStop j).cut c).trace (L '' (realPt '' Icc a₀ q))} with hA
  have hK2 : IsCompact (L '' (realPt '' Icc a₀ q)) :=
    ((isCompact_Icc.image (cont_realPt)).image_of_continuousOn (IL.cont.mono (by
      rintro _ ⟨x, -, rfl⟩
      exact realPt_mem x)))
  have hAm : MeasurableSet A := by
    refine (hS.2.1 (N17_2Chart.isClosed_traceIn
      (cpt_half.image_of_continuousOn IL.cont).isClosed).measurableSet).inter
      (hS.2.1 (N4_1.measurableSet_disjoint_trace hK2))
  have hAi : ∀ {c : Curve}, (∀ y ∈ ((farStop j).cut c).trace, ∃ x ∈ closure half,
      x ∉ realPt '' Icc a₀ q ∧ L x = y) ↔ c ∈ A := by
    intro c
    constructor
    · intro h
      refine ⟨fun y hy => ?_, disjoint_left.2 ?_⟩
      · obtain ⟨x, hx, -, rfl⟩ := h y hy
        exact ⟨x, hx, rfl⟩
      · rintro y hy ⟨x', hx', he⟩
        obtain ⟨x, hx, hn, rfl⟩ := h y hy
        obtain ⟨u, hu, rfl⟩ := hx'
        exact hn (IL.inj hx (realPt_mem u) he.symm ▸ ⟨u, hu, rfl⟩)
    · rintro ⟨h1, h2⟩ y hy
      obtain ⟨x, hx, rfl⟩ := h1 hy
      exact ⟨x, hx, fun hn => disjoint_left.1 h2 hy ⟨x, hn, rfl⟩, rfl⟩
  have hPm : MeasurableSet {c : Curve | c ∈ A → (c ∈ (farStop j).live → (farStop j).cut c ∈ D) ∧
      (c ∉ (farStop j).live → mapM F c ∉ E)} := by
    have hlm := measurableSet_live hS
    have h1 : MeasurableSet {c : Curve | c ∈ (farStop j).live → (farStop j).cut c ∈ D} := by
      have e : {c : Curve | c ∈ (farStop j).live → (farStop j).cut c ∈ D} =
          (farStop j).liveᶜ ∪ (farStop j).cut ⁻¹' D := by
        ext c; simp only [mem_union, mem_compl_iff, mem_preimage]; exact imp_iff_not_or
      rw [e]; exact hlm.compl.union (hS.2.1 hDm)
    have h2 : MeasurableSet {c : Curve | c ∉ (farStop j).live → mapM F c ∉ E} := by
      have e : {c : Curve | c ∉ (farStop j).live → mapM F c ∉ E} =
          (farStop j).live ∪ mapM F ⁻¹' Eᶜ := by
        ext c; simp only [mem_union, mem_compl_iff, mem_preimage]; exact or_iff_not_imp_left.symm
      rw [e]; exact hlm.union (hMm hE.compl)
    have e : {c : Curve | c ∈ A → (c ∈ (farStop j).live → (farStop j).cut c ∈ D) ∧
        (c ∉ (farStop j).live → mapM F c ∉ E)} = Aᶜ ∪
        ({c : Curve | c ∈ (farStop j).live → (farStop j).cut c ∈ D} ∩
          {c : Curve | c ∉ (farStop j).live → mapM F c ∉ E}) := by
      ext c; simp only [mem_union, mem_compl_iff, mem_inter_iff]; exact imp_iff_not_or
    rw [e]; exact hAm.compl.union (h1.inter h2)
  -- transfer to the coupling
  have t1 : ∀ {p : Curve → Prop}, (∀ᵐ c ∂chordal k wA, p c) → ∀ᵐ x ∂J, p x.1.1 := by
    intro p h
    rw [← N15_6.paired_fst hk.1 hla.1, ← hJ1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h)
  have t2 : ∀ {p : Curve → Prop}, (∀ᵐ c ∂chordal k wB, p c) → ∀ᵐ x ∂J, p x.2.1 := by
    intro p h
    rw [← N15_6.paired_fst hk.1 hlb.1] at h
    exact ae_of_ae_map measurable_snd.aemeasurable
      (hJ2.ae_le (ae_of_ae_map measurable_fst.aemeasurable h))
  have hmiss := ae_miss hk hla I.apos I.ab hβ
  have hmain : ∀ᵐ c ∂chordal k wA, c ∈ A → (c ∈ (farStop j).live → (farStop j).cut c ∈ D) ∧
      (c ∉ (farStop j).live → mapM F c ∉ E) := by
    rw [← N15_6.paired_fst hk.1 hla.1, ← hJ1, Measure.map_map measurable_fst measurable_fst]
    refine (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable hPm).2 ?_
    filter_upwards [hJe, t1 hga, t2 hgb, t1 hmiss, t1 ha2, t2 hb2, t2 hbE]
      with x hx g1 g2 hm h1 h2 h3 hxA
    show (x.1.1 ∈ (farStop j).live → _) ∧ (x.1.1 ∉ (farStop j).live → _)
    have hxA' := hAi.2 hxA
    have hF : ((farStop j).cut x.1.1).map F = (farStop j').cut x.2.1 :=
      follow IL IG I hgap hj hj' g1.1 g2.1 g1.2 g2.2 hm (fun y hy => by
        obtain ⟨z, hz, hn, rfl⟩ := hxA' y hy
        exact ⟨z, ⟨hz, hn⟩, rfl⟩) hx
    obtain ⟨s1, s2⟩ := pair_split I hj0' g1.1 g1.2 g2.1 g2.2 hj0 hF
    refine ⟨fun hlive => ?_, fun hdead => ?_⟩
    · have hlive' := s1 hlive
      obtain ⟨f1, ⟨c, t, hc, hct, hcs, hcK⟩, f3⟩ := h1 hlive
      obtain ⟨f4, ⟨d, s', hd, hds, hdsg, hdK⟩⟩ := h2 hlive'
      obtain ⟨τ, hτ, hcut, -⟩ := live_split hj0 g1.1 g1.2 hlive
      have hsub : ((farStop j).cut x.1.1).trace ⊆ x.1.1.trace := by
        rw [hcut]; exact trace_part_sub le_rfl hτ.1.le hτ.2.le
      have hre := restart_eq hk.1 I hl hj hj' hc hd hct hds (by rw [hdsg, hcs, hF])
        (fun y hy h => hm y hy (hsub (hcs ▸ h)))
      rw [← hcK, ← hdK] at hre
      rw [hre] at f4
      have f5 := ae_of_ae_map (N17_2Chart.aemeasurable_map cpt_half I.cont f1) f4
      show κ ((farStop j).cut x.1.1) (Prod.mk ((farStop j).cut x.1.1) ⁻¹' Tᶜ) = 0
      rw [f3]
      refine measure_mono_null (fun d' hd' => ?_) (ae_iff.1 (f1.and f5))
      rintro ⟨h4, h5⟩
      refine hd' ?_
      show N1_1J.joinC (mapM F ((farStop j).cut x.1.1), mapM F d') ∉ E
      rw [mapM_eq h4, mapM_eq (hsub.trans g1.2.2.2), hF]
      exact h5
    · show mapM F x.1.1 ∉ E
      rw [mapM_eq g1.2.2.2, s2 hdead]
      exact h3
  have hfin := N5_2Fin.ae_of_given_on hKa hTm (A := fun y => y ∈ D) (by
    filter_upwards [hκ] with y hy hyD
    rw [← hy]
    exact ae_iff.2 hyD)
  rw [ae_restrict_iff' (measurableSet_live hS)] at hfin
  filter_upwards [hmain, hfin, hga] with c h1 h2 h3 hcA
  obtain ⟨h4, h5⟩ := h1 (hAi.1 hcA)
  by_cases hlive : c ∈ (farStop j).live
  · have h6 := h2 hlive (h4 hlive)
    obtain ⟨τ, hτ, hcut, htail⟩ := live_split hj0 h3.1 h3.2 hlive
    change N1_1J.joinC (mapM F ((farStop j).cut c), mapM F ((farStop j).tail c)) ∉ E at h6
    rw [hcut, htail, mapM_eq ((trace_part_sub le_rfl hτ.1.le hτ.2.le).trans h3.2.2.2),
      mapM_eq ((trace_part_sub hτ.1.le hτ.2.le le_rfl).trans h3.2.2.2),
      map_joinC h3.1 h3.2.2.2 I.cont I.inj hτ] at h6
    exact h6
  · have h6 := h5 hlive
    rwa [mapM_eq h3.2.2.2] at h6

/-- **Lemma G.** The chord of `wa` read through an inclusion with missing interval `[a, b]` is
absolutely continuous with respect to the chord of `wb`. -/
theorem chart_ac (hL : LaunchClause k) (hC : CorrClause k) (hk : flowing k) (I : Incl F a b)
    (hl : LeftList l) (hβ : -2 < β) (hcum : ∀ r, 0 ≤ r → -2 < cl l r) :
    (chordal k (wa l β a b)).map (fun c => c.map F) ≪ chordal k (wb F l β) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hla := legal_wa hl I.apos I.ab hβ hcum
  have hga := N5_3Fin.legal_good hk' hla
  have hmiss := ae_miss hk hla I.apos I.ab hβ
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  have hj0 : 0 < j := I.apos.trans hj.1
  have ha := I.apos
  refine Measure.AbsolutelyContinuous.mk fun E hE hν => ?_
  rw [Measure.map_apply_of_aemeasurable
    (N17_2Chart.aemeasurable_map cpt_half I.cont (hga.mono fun c h => h.2.2.2)) hE]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  have hδ : ∀ n : ℕ, 0 < a / (n + 2) ∧ a / (n + 2) < a := fun n =>
    ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; nlinarith [n.cast_nonneg (α := ℝ)]⟩
  have hall : ∀ᵐ c₀ ∂chordal k (wa l β a b), ∀ (n : ℕ) (r : ℚ), (0 : ℝ) < r → (r : ℝ) < 1 →
      (∀ y ∈ ((farStop j).cut c₀).trace, ∃ x ∈ closure half,
        x ∉ realPt '' Icc (a - a / (n + 2)) (lensQ (a - a / (n + 2)) (b + a / (n + 2)) r) ∧
          lens (a - a / (n + 2)) (b + a / (n + 2)) r x = y) → c₀.map F ∉ E := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro r
    by_cases h0 : (0 : ℝ) < r
    · by_cases h1 : (r : ℝ) < 1
      · have hloc := local_null hL hC hk I hl hβ hcum hj (a₀ := a - a / (n + 2))
          (b₀ := b + a / (n + 2)) (s := r) (by linarith [(hδ n).2])
          (by linarith [(hδ n).1]) (by linarith [(hδ n).1]) h0 h1 hE hν
        exact hloc.mono fun c hc _ _ => hc
      · exact Eventually.of_forall fun c _ h => absurd h h1
    · exact Eventually.of_forall fun c h => absurd h h0
  filter_upwards [hall, hga, hmiss] with c h1 h2 h3
  set K := ((farStop j).cut c).trace with hK
  have hKc : K ⊆ c.trace :=
    trace_part_sub le_rfl (N15_3G1Cut.firstTime_mem c (far j)).1 (N15_3G1Cut.firstTime_mem c (far j)).2
  have hKcpt : IsCompact K := N4_1.isCompact_trace _
  have hO : IsOpen (realPt ⁻¹' Kᶜ) := hKcpt.isClosed.isOpen_compl.preimage cont_realPt
  have hIO : ∀ x ∈ Icc a b, realPt x ∈ Kᶜ := fun x hx h => h3 x hx (hKc h)
  obtain ⟨ε, hε, hεa⟩ := Metric.isOpen_iff.1 hO a (hIO a ⟨le_rfl, I.ab.le⟩)
  obtain ⟨ε', hε', hεb⟩ := Metric.isOpen_iff.1 hO b (hIO b ⟨I.ab.le, le_rfl⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (a / min ε ε')
  have hm : 0 < min ε ε' := lt_min hε hε'
  have hnd : a / (n + 2) < min ε ε' := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hm] at hn
    nlinarith
  obtain ⟨d1, d2⟩ := hδ n
  have hdis : Disjoint K (realPt '' Icc (a - a / (n + 2)) (b + a / (n + 2))) := by
    refine disjoint_left.2 ?_
    rintro _ hy ⟨x, hx, rfl⟩
    rcases lt_or_ge x a with hxa | hxa
    · refine hεa (?_ : x ∈ Metric.ball a ε) hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, min_le_left ε ε']
    · rcases le_or_gt x b with hxb | hxb
      · exact hIO x ⟨hxa, hxb⟩ hy
      · refine hεb (?_ : x ∈ Metric.ball b ε') hy
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.2, min_le_right ε ε']
  obtain ⟨s₀, hs₀, hcov⟩ := lens_cover (by linarith) (by linarith [I.ab]) hKcpt
    (hKc.trans h2.2.2.2) hdis
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hs₀ zero_lt_one)
  have hr0 : (0 : ℝ) < r := (le_max_right _ _).trans_lt hr1
  exact h1 n r hr0 hr2 (hcov r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩ hr0)

end IGBlueprint.Lib.N6_4Fin
