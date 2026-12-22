import IGBlueprint.Lib.N13_1FinChr
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N9_4FinStat

/-!
# Node 13.1: the restart of a chord at the first visit of a closed set

`first_stub`: the part of a middle curve up to the first visit of a closed set.
`restart_cut`: for a chord of a word whose partial sums are at least `avoid k`, given the part up to the first
visit, the remaining path has the law `rem` of every slit chart of that part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N9_3Fin (openTrace_simple)
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The part of a middle curve up to a time is a stub. -/
theorem part_stub {c : Curve} (hc : Middle c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : Stub (c.part 0 t) where
  simple := N4_5B.simple_part hc.2.1 le_rfl h0 h1.le
  start := by rw [N31_6.start_part]; exact hc.1.1
  sub := by
    have hs := N4_5B.simple_part hc.2.1 le_rfl h0 h1.le
    rintro _ ⟨u, hu, rfl⟩
    have h2 : (c.part 0 t).run u ∈ (c.part 0 t).trace := ⟨u, ⟨hu.1.le, hu.2⟩, rfl⟩
    rw [N15_1.trace_part c le_rfl h0.le h1.le] at h2
    obtain ⟨v, hv, e⟩ := h2
    rw [← e]
    refine hc.2.2 ?_
    rw [openTrace_simple hc.2.1]
    have vI : v ∈ unitInterval := ⟨hv.1, hv.2.trans h1.le⟩
    refine ⟨⟨v, vI, rfl⟩, ?_⟩
    rintro (h | h)
    · have h3 : v = 0 := hc.2.1 vI ⟨le_rfl, zero_le_one⟩ h
      rw [h3] at e
      have h4 : (c.part 0 t).run 0 = (c.part 0 t).run u := by
        rw [← e]; exact N31_6.start_part c 0 t
      exact hu.1.ne (hs ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2⟩ h4)
    · exact (hv.2.trans_lt h1).ne (hc.2.1 vI ⟨zero_le_one, le_rfl⟩ h)

/-- A closed set off the origin that every middle curve visits. -/
structure Met (K : Set Sph) : Prop where
  shut : IsClosed K
  off : pt 0 ∉ K
  hit : ∀ c, Middle c → ∃ u ∈ Ico (0 : ℝ) 1, c.run u ∈ K

theorem first_stub {K : Set Sph} (hK : Met K) {c : Curve} (hc : Middle c) :
    0 < c.firstTime K ∧ c.firstTime K < 1 ∧ c.run (c.firstTime K) ∈ K ∧
      (∀ v ∈ Ico (0 : ℝ) (c.firstTime K), c.run v ∉ K) ∧ Stub (c.through K) := by
  obtain ⟨u, hu, hu'⟩ := hK.hit c hc
  have uI : u ∈ unitInterval := ⟨hu.1, hu.2.le⟩
  have h1 : c.firstTime K < 1 := (csInf_le (N2_9.bdd_first c K) (.inr ⟨uI, hu'⟩)).trans_lt hu.2
  have h2 : c.run (c.firstTime K) ∈ K := by
    have := N15_4Fin.rep_ft hK.shut (c := c) ⟨⟨u, uI⟩, by rw [← N1_2.run_eq_rep]; exact hu'⟩
    rw [← N1_2.run_eq_rep] at this
    exact this
  have h0 : 0 < c.firstTime K := (N2_9.firstTime_nonneg _ _).lt_of_ne fun h => hK.off (by
    rw [← h] at h2; rw [← hc.1.1]; exact h2)
  refine ⟨h0, h1, h2, fun v hv hv' => ?_, part_stub hc h0 h1⟩
  exact absurd (csInf_le (N2_9.bdd_first c K) (.inr ⟨⟨hv.1, hv.2.le.trans h1.le⟩, hv'⟩)) (not_le.2 hv.2)

theorem live_of {K : Set Sph} (hK : Met K) {c : Curve} (hc : Middle c) : c ∈ (N15_4Fin.setStop K).live := by
  obtain ⟨u, hu, hu'⟩ := hK.hit c hc
  obtain ⟨h0, h1, h2, -, -⟩ := first_stub hK hc
  refine ⟨⟨⟨u, hu.1, hu.2.le⟩, by rw [← N1_2.run_eq_rep]; exact hu'⟩, fun e => ?_⟩
  have h3 : (c.part 0 (c.firstTime K)).finish = c.finish := congrArg Curve.finish e
  rw [N31_6.finish_part] at h3
  exact h1.ne (hc.2.1 ⟨h0.le, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h3)

theorem avoid_gt' {k : ℝ} (hk : ordinary k) : -2 < avoid k := by
  unfold avoid; linarith [hk.1]

/-- **A chord whose partial sums are at least `avoid k` is a middle curve.** -/
theorem ae_mid {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, avoid k ≤ σ s j) :
    ∀ᵐ c ∂chordal k (S.word σ), Middle c := by
  filter_upwards [ae_word hk (fun s j => (avoid_gt' hk).trans_le (hσ s j)) (R := fun _ => True)
    (fun s _ j => hσ s j)] with c hc
  refine middle_iff_off.2 ⟨⟨⟨hc.1.2.1, hc.1.2.2.1, hc.1.2.2.2.1⟩, hc.1.1⟩, ?_, ?_⟩ <;>
  · refine Set.disjoint_left.2 fun x hx hr => ?_
    exact Set.disjoint_left.1 (hc.2.1.2 _ trivial) hx ⟨x, hr, rfl⟩

theorem cutD_congr {S : Shp} (σ : Vals S) {a : Curve} (ha : Stub a) {f g : SphereMap} {r r' : Side → ℝ → ℝ}
    (hs : Slit a f r) (hs' : Slit a g r') (e : EqOn g f (closure half)) : cutD σ hs' = cutD σ hs := by
  have h1 : ∀ s m, 0 ≤ m → r' s m = r s m := fun s m hm => hs'.places ha (hs.congr e) hm
  unfold cutD tl
  refine congrArg₂ Word.mk (congrArg List.ofFn (funext fun j => ?_)) (congrArg List.ofFn (funext fun j => ?_)) <;>
  · refine Prod.ext ?_ rfl
    show Side.sign _ * r' _ _ = Side.sign _ * r _ _
    rw [h1 _ _ (abs_nonneg _)]

/-- The word of a stopped stage. -/
theorem reword_cut {S : Shp} (σ : Vals S) {b : Stage} (hb : N6_4Fin.Fine (S.word σ) b) {t : ℝ≥0} (ht : 0 < t)
    (ha : Stub (b.segment t)) {r : Side → ℝ → ℝ} (hs : Slit (b.segment t) (b.zipChart t) r) :
    b.reword (S.word σ) t = cutD σ hs := by
  rw [N42_1Fin.reword_pushed hb]
  have key : ∀ s, (N7_3Fin.pushed (S.word σ) b.toDrive.realDriver t).atSide s = (cutD σ hs).atSide s := fun s => by
    rw [N7_3Fin.atSide_pushed, S.atSide, side_ofFn, List.map_ofFn, cutD, tl_side]
    refine congrArg List.ofFn (funext fun j => Prod.ext ?_ (jmp_cutV _ _).symm)
    exact slit_loc hb.good ht ha hs s (S.posn_ray s j)
  exact congrArg₂ Word.mk (key .left) (key .right)

/-- **The restart at the first visit of a closed set.** -/
theorem restart_cut {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, avoid k ≤ σ s j) {K : Set Sph}
    (hK : Met K) : ∃ κ, Given (chordal k (S.word σ)) (fun c => c.through K) (fun c => c.after (c.through K)) κ ∧
      ∀ᵐ c ∂chordal k (S.word σ), ∀ h r (hs : Slit (c.through K) h r), κ (c.through K) = rem k σ hs := by
  set w := S.word σ with hw
  set T := N15_4Fin.setStop K with hT
  have hTv : T.Valid := N15_4Fin.setStop_valid hK.shut
  have hleg : w.legal := S.legal fun s j => (avoid_gt' hk).trans_le (hσ s j)
  have hfine := N6_4Fin.ae_fine hk.1 hleg
  have hmid := ae_mid hk hσ
  have hmid' : ∀ᵐ b ∂stageLaw k w, Middle b.path :=
    ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hleg.1) hmid
  have hc0 : c0 ∉ T.hits := by
    rintro ⟨t, ht⟩
    have h1 : c0.rep t ∈ c0.trace := by rw [← range_rep]; exact ⟨t, rfl⟩
    rw [trace_c0] at h1
    exact hK.off (h1 ▸ ht)
  -- the stopped stages
  have hst : ∀ᵐ b ∂stageLaw k w, ∃ t : ℝ≥0, t = (hitE T b).toNNReal ∧ 0 < t ∧ b.segment t = b.path.through K ∧
      N6_4Fin.Fine w b ∧ Stub (b.segment t) ∧ ∃ r, Slit (b.segment t) (b.zipChart t) r := by
    filter_upwards [hfine, hmid'] with b hb hm
    have hl := live_of hK hm
    have hpos : 0 < (hitE T b).toNNReal :=
      ENNReal.toNNReal_pos (hitE_ne_zero hTv hc0 hb.good) (hitE_lt_top hTv hb.good hl).ne
    have hseg := segment_hitE hTv hb.good hl
    have hstub : Stub (b.segment (hitE T b).toNNReal) := by rw [hseg]; exact (first_stub hK hm).2.2.2.2
    refine ⟨_, rfl, hpos, hseg, hb, hstub, Slit.of_chart hstub ?_⟩
    obtain ⟨U, ⟨z, hz, hU⟩, h⟩ := zipChart_chord hb.good.2.2.1 hb.good.2.2.2 hb.good.1 hb.good.2.1 hpos
    have hUe : U = half \ (b.segment (hitE T b).toNNReal).trace := by
      obtain ⟨h', r', hs'⟩ := exists_slit hstub
      have h3 : IsPreconnected (half \ (b.segment (hitE T b).toNNReal).trace) := by
        rw [← hs'.chart.1.1.2.2.1.image_eq]
        exact (hs'.chart.1.1.1.2.isPreconnected).image _ hs'.chart.1.1.2.2.2.1
      rw [hU]
      exact h3.connectedComponentIn hz
    rwa [hUe] at h
  let Λ : Curve → Measure Curve := fun y =>
    if h : ∃ r, Slit y (segChart y) r then chordal k (cutD σ h.choose_spec) else 0
  have hΛ : ∀ {y : Curve} {r : Side → ℝ → ℝ} (_ : Stub y) (hs : Slit y (segChart y) r),
      Λ y = chordal k (cutD σ hs) := fun {y r} hy hs => by
    have h : ∃ r, Slit y (segChart y) r := ⟨r, hs⟩
    show (if h : ∃ r, Slit y (segChart y) r then _ else _) = _
    rw [dite_eq_left h, cutD_congr σ hy h.choose_spec hs fun _ _ => rfl]
  have h := restart_live hk.1 hleg.1 hTv (hfine.mono fun b hb => hb.good) hc0 (Λ := Λ)
    (R := fun y f ν' => ∃ r, ∃ hs : Slit y f r, ν' = chordal k (cutD σ hs)) (by
      filter_upwards [hst] with b hb hp
      obtain ⟨t, rfl, h1, h2, h3, h4, r, h5⟩ := hb
      have h6 := segChart_spec h3.good h1
      show _ = Λ (b.path.through K)
      rw [reword_cut σ h3 h1 h4 h5, ← h2, hΛ h4 (h5.congr h6), cutD_congr σ h4 h5 (h5.congr h6) h6]) (by
      filter_upwards [hst] with b hb hp
      obtain ⟨t, rfl, h1, h2, h3, h4, r, h5⟩ := hb
      have h6 := segChart_spec h3.good h1
      have key : ∀ y, b.segment (hitE T b).toNNReal = y →
          ∃ r, ∃ hs : Slit y (segChart y) r, Λ y = chordal k (cutD σ hs) := by
        rintro _ rfl
        exact ⟨r, h5.congr h6, hΛ h4 (h5.congr h6)⟩
      exact key _ h2)
  rw [Measure.restrict_eq_self_of_ae_mem (hmid.mono fun c hc => live_of hK hc)] at h
  obtain ⟨κ, hκ, hR⟩ := h
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [ae_of_ae_map hκ.1 hR, hmid] with c hc hm h r hs
  obtain ⟨U, f, ν', -, -, ⟨r', hs', rfl⟩, hl⟩ := hc
  have h1 : κ (c.through K) = rem k σ hs' := hl.2.symm
  rw [h1]
  exact rem_eq hk.1 σ (first_stub hK hm).2.2.2.2 hs hs'

end IGBlueprint.Lib.N13_1Fin
