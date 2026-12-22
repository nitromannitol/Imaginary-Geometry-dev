import IGBlueprint.Lib.N27_3GeoDefs
import IGBlueprint.Lib.N27_3CapImage
import IGBlueprint.Lib.N27_5ExitNest
import IGBlueprint.Lib.N27_5ExitIndex
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.Lib.N5_2SegmentTransfer
import IGBlueprint.Lib.N5_2MappedNest
import IGBlueprint.Lib.N6_4IntThrough
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N27_3ShoreMeas
import IGBlueprint.Lib.N42_1WordField

/-! One countable family of nests serves every shore point of node 27.3. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N27_5
open IGBlueprint.Lib.N37_3Mu (pNest)

variable {k : ℝ} {g : GatePair}

/-- Cutting at `A` and then at `B` stays inside the cut at `B`, and keeps every
initial piece that misses both sets. -/
private theorem two_cuts (c : Curve) (A : Set Sph) {B : Set Sph} (hB : IsClosed B) :
    ((c.through A).through B).trace ⊆ (c.through B).trace ∧
    ∀ v ∈ unitInterval, (∀ s ∈ Icc 0 v, c.run s ∉ A) → (∀ s ∈ Icc 0 v, c.run s ∉ B) →
      c.run v ∈ ((c.through A).through B).trace := by
  have hτ := N15_3G1Cut.firstTime_mem c A
  by_cases h : ¬ Disjoint c.trace B ∧ c.firstTime B ≤ c.firstTime A
  · have he : (c.through A).through B = c.through B :=
      N4_6ClosedHit.through_part hτ h.2 (N4_6ClosedHit.first_hits hB h.1)
    rw [he]
    exact ⟨subset_rfl, fun v hv _ hb => prefix_mem_through hv hb⟩
  have hsubA : (c.through A).trace ⊆ c.trace :=
    (N4_1.trace_through_subset c A).trans (image_mono (Icc_subset_Icc le_rfl hτ.2))
  have hcase : Disjoint c.trace B ∨ c.firstTime A < c.firstTime B := by
    rcases not_and_or.1 h with h | h
    · exact Or.inl (not_not.1 h)
    · exact Or.inr (not_le.1 h)
  have hd : Disjoint (c.through A).trace B := by
    rcases hcase with h | h
    · exact h.mono_left hsubA
    · rw [N15_3Acc.trace_through_eq]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ hsB
      have h1 : c.firstTime B ≤ s := N15_3G1Cut.firstTime_le ⟨hs.1, hs.2.trans hτ.2⟩ hsB
      exact absurd (h1.trans hs.2) (not_le.2 h)
  rw [N6_3Box.through_eq_self hd]
  refine ⟨?_, fun v hv ha _ => prefix_mem_through hv ha⟩
  rcases hcase with h | h
  · rwa [N6_3Box.through_eq_self h]
  · rw [N15_3Acc.trace_through_eq, N15_3Acc.trace_through_eq]
    exact image_mono (Icc_subset_Icc le_rfl h.le)

private theorem through_congr_run {c : Curve} {A B : Set Sph}
    (h : ∀ t ∈ unitInterval, c.run t ∈ A ↔ c.run t ∈ B) : c.through A = c.through B := by
  have he : {t | t ∈ unitInterval ∧ c.run t ∈ A} = {t | t ∈ unitInterval ∧ c.run t ∈ B} := by
    ext t
    exact and_congr_right (h t)
  unfold Curve.through Curve.firstTime
  rw [show {t ∈ unitInterval | c.run t ∈ A} = {t ∈ unitInterval | c.run t ∈ B} from he]

/-- In its own coordinate the segment of a curve in a nest is the cut at the inner edge. -/
private theorem idSeg_eq_through {N : Nest} (hN : N.valid) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) : idSeg N c = c.through N.inner.edge.trace := by
  have hA : (N4_6.idLaunch Word.bare).valid N := N4_6.idLaunch_valid hN N4_6.ready_bare
  have he := N5_4.segment_map_embed hN hA h0 hc
  change (idSeg N c).map id = c.through (id '' N.inner.edge.trace) at he
  rwa [N1_1.map_id, image_id] at he

private theorem within_sub {A B : Cap} (h : A.within B) :
    points A.inside ⊆ points B.inside ∧ A.flat ⊆ B.flat := by
  refine ⟨fun z hz => ?_, Icc_subset_Icc h.1.le h.2.1.le⟩
  obtain ⟨w, hw, he⟩ := h.2.2.1 (mem_image_of_mem pt hz)
  exact (OnePoint.coe_injective he) ▸ hw

private theorem capRel_not_edge {C : Cap} (hC : C.valid) {w : ℂ} (hw : w ∈ capRel C) :
    pt w ∉ C.edge.trace := by
  intro hmem
  rcases hw with hw | ⟨x, hx, rfl⟩
  · have hfr : pt w ∈ frontier (onSphere C.inside) :=
      (N37_3.frontier_of_valid hC).symm ▸ Or.inl hmem
    have ho : IsOpen (onSphere C.inside) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ C.inside.2
    rw [ho.frontier_eq] at hfr
    exact hfr.2 (mem_image_of_mem pt hw)
  · obtain ⟨s, hs, he⟩ := hmem
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · have h : C.edge.run 0 = realPt C.l := hC.2.2.2.1
      rw [← h0, h] at he
      exact hx.1.ne (Complex.ofReal_injective (OnePoint.coe_injective he))
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · have h : C.edge.run 1 = realPt C.r := hC.2.2.2.2.1
      rw [h1, h] at he
      exact hx.2.ne (Complex.ofReal_injective (OnePoint.coe_injective he)).symm
    have hopen : C.edge.run s ∈ C.edge.openTrace := ⟨s, ⟨h0, h1⟩, rfl⟩
    obtain ⟨z, hz, hze⟩ := hC.2.2.1.1.2.1 hopen
    have h2 : z = (x : ℂ) := OnePoint.coe_injective (hze.trans he)
    have h3 : 0 < z.im := hz
    rw [h2, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3

/-- The chart inverts `φ` on the half plane and on the real collar. -/
theorem chartExt_apply {a : Stage} {K : ShoreKey k g} {φ : ℂ → ℂ} {r : ℝ}
    (hU : Uniformized a K φ r) {z : ℂ} (hz : z ∈ H ∪ Complex.ofReal '' Ioo (-r) r) :
    chartExt K (φ z) = z := by
  refine extendFrom_eq ?_ (hU.lim z hz)
  change φ z ∈ closure {w : ℂ | 0 < w.im}
  rw [Complex.closure_setOf_lt_im]
  rcases hz with hz | ⟨t, ht, rfl⟩
  · exact le_of_lt (show 0 < (φ z).im from hU.collar.mapsH hz)
  · exact le_of_eq (hU.collar.real t ht).1.symm

/-- Near the launch the chart word has the boundary data of a plain line. -/
private theorem chart_radius (hk : 0 < k) (K : ShoreKey k g) {s : Side} {m yhit : ℝ}
    (hC : ChartHeights K s m yhit) :
    ∃ δ > 0, ∀ x : ℝ, |x| < δ → x ≠ 0 → x ∉ (chartWord K).marks ∧
      (chartWord K).heights k x = if x < 0 then -lam k else lam k := by
  let gc : GatePair := ⟨chartSteps K, keyShift K, 0, 0, 0⟩
  have hfree : gc.freeAt k (keyShift K) 0 := by
    obtain ⟨d, hd, h⟩ := Metric.mem_nhdsWithin_iff.1 hC.nearStart
    refine ⟨d, hd, fun u hu hu0 => ?_⟩
    have h1 := h (show u ∈ Metric.ball (0 : ℝ) d ∩ {0}ᶜ from
      ⟨by simpa [Real.dist_eq, abs_lt] using hu, hu0⟩)
    change (keyWord K).heights k (keyShift K + u) + tilt k g = _
    rw [add_comm (keyShift K) u, show (keyWord K).heights k (u + keyShift K) + tilt k g = _ from h1]
    ring
  obtain ⟨δ, hδ, hh, hm⟩ :=
    N27_4.freeAt_word_heights (g := gc) hk (chartSteps_valid K) hfree
  refine ⟨δ, hδ, fun x hx hx0 => ?_⟩
  exact ⟨hm x (abs_lt.1 hx) hx0, hh x (abs_lt.1 hx) hx0⟩

private theorem zero_mem_marks (w : Word) : (0 : ℝ) ∈ w.marks := by
  unfold Word.marks InteractingSLE.forceJumpSet
  simp

/-- The nest of the incoming line: a listed nest around a compact arc. -/
private theorem exists_chart_nest (hk : flowing k) (hg : g.valid k) {a : Stage}
    {K : ShoreKey k g} {φ : ℂ → ℂ} {r : ℝ} (hU : Uniformized a K φ r) {s : Side} {m yhit : ℝ}
    (hC : ChartHeights K s m yhit) {K₀ : Set ℂ} (hK : IsCompact K₀)
    (hKH : ∀ z ∈ K₀, z ∈ H ∨ z = 0) :
    ∃ M ∈ listedNests, φ '' K₀ ⊆ capRel M.inner ∧ ChartNest k g K M ∧
      PlainNest k (incWord k g) M ∧ Inverts k g a K M := by
  have hk0 : 0 < k := hk.1
  have hr := hU.pos
  obtain ⟨δ1, hδ1, hh1, hm1⟩ := N27_4.freeAt_word_heights hk0 hg.1 hg.2.2.2
  have hwI : (incWord k g).ready := N27_4.freeAt_word_ready hk0 hg.1 hg.2.2.2
  obtain ⟨δ2, hδ2, hchart⟩ := chart_radius hk0 K hC
  have hφ0 : ContinuousAt φ 0 :=
    (hU.collar.diff.differentiableAt ((isOpen_halfPlane.union Metric.isOpen_ball).mem_nhds
      (Or.inr (Metric.mem_ball_self hr)))).continuousAt
  obtain ⟨η, hη, hηφ⟩ := Metric.continuousAt_iff.1 hφ0 δ1 hδ1
  set ρ := min (min r η) δ2 with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hr hη) hδ2
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hρ2 : ρ ≤ δ2 := min_le_right _ _
  obtain ⟨M, hML, hKM, hcl⟩ := long_cap_coverage hU.collar hρ hρr hK hKH
  have hM := valid_of_listed hML
  have hIoo : Ioo (-ρ) ρ ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hρr) hρr
  have hsub : H ∪ Complex.ofReal '' Ioo (-ρ) ρ ⊆ H ∪ Complex.ofReal '' Ioo (-r) r :=
    union_subset_union_right _ (image_mono hIoo)
  have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  have hpre : ∀ w ∈ closure (points M.outer.inside),
      ∃ z ∈ H ∪ Complex.ofReal '' Ioo (-r) r, φ z = w := by
    intro w hw
    obtain ⟨z, hz, he⟩ := hcl hw
    exact ⟨z, hsub hz, he⟩
  have hpreH : ∀ w ∈ points M.outer.inside, ∃ z ∈ H, φ z = w := by
    intro w hw
    have hwH : 0 < w.im := points_subset_H hM.2.2.1 hw
    obtain ⟨z, hz, he⟩ := hpre w (subset_closure hw)
    rcases hz with hz | ⟨t, ht, rfl⟩
    · exact ⟨z, hz, he⟩
    · rw [← he, (hU.collar.real t ht).1] at hwH
      exact absurd hwH (lt_irrefl _)
  have hflat : ∀ x ∈ M.outer.flat, ∃ t ∈ Ioo (-ρ) ρ, φ (t : ℂ) = (x : ℂ) := by
    intro x hx
    have h1 : realPt x ∈ closure (onSphere M.outer.inside) :=
      N37_3.realPt_mem_closure hM.2.2.1 hx
    rw [closed_cap_image hM.2.2.1] at h1
    obtain ⟨w, hw, he⟩ := h1
    have hwx : w = (x : ℂ) := OnePoint.coe_injective he
    obtain ⟨z, hz, hze⟩ := hcl (hwx ▸ hw)
    rcases hz with hz | ⟨t, ht, rfl⟩
    · have h2 : 0 < (φ z).im := hU.collar.mapsH hz
      rw [hze, Complex.ofReal_im] at h2
      exact absurd h2 (lt_irrefl _)
    · exact ⟨t, ht, hze⟩
  have hchi : ∀ t ∈ Ioo (-r) r, chartExt K (φ (t : ℂ)) = (t : ℂ) := fun t ht =>
    chartExt_apply hU (Or.inr ⟨t, ht, rfl⟩)
  have hcloU : closure (onSphere M.outer.inside) = pt '' closure (points M.outer.inside) :=
    closed_cap_image hM.2.2.1
  have hemb : ∀ z ∈ H ∪ Complex.ofReal '' Ioo (-r) r,
      (chartLaunch K).embed (pt (φ z)) = pt z := fun z hz => by
    change pt (chartExt K (φ z)) = pt z
    rw [chartExt_apply hU hz]
  have hrep : ∀ p ∈ closure (onSphere M.outer.inside),
      ∃ z ∈ H ∪ Complex.ofReal '' Ioo (-r) r, p = pt (φ z) := by
    intro p hp
    rw [hcloU] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    obtain ⟨z, hz, rfl⟩ := hpre w hw
    exact ⟨z, hz, rfl⟩
  have hcc : ContinuousOn (chartExt K) (φ '' (H ∪ Complex.ofReal '' Ioo (-r) r)) := by
    refine continuousOn_extendFrom ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      change φ z ∈ closure {w : ℂ | 0 < w.im}
      rw [Complex.closure_setOf_lt_im]
      rcases hz with hz | ⟨t, ht, rfl⟩
      · exact le_of_lt (show 0 < (φ z).im from hU.collar.mapsH hz)
      · exact le_of_eq (hU.collar.real t ht).1.symm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hU.lim z hz⟩
  have hlc : localCoord (chartLaunch K).embed = chartExt K := by
    funext z
    rfl
  have hHo : IsOpen (φ '' H) :=
    QuantumZipper.CA.isOpen_image_of_injOn' isOpen_halfPlane
      (hU.collar.diff.mono subset_union_left) (hU.collar.inj.mono subset_union_left)
  have hchiH : ∀ z ∈ H, chartExt K (φ z) = keyF K (φ z + (g.y : ℂ)) := by
    intro z hz
    have : (𝓝[H] (φ z)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (subset_closure (hU.collar.mapsH hz))
    rw [chartExt_apply hU (Or.inl hz)]
    exact tendsto_nhds_unique (hU.lim z (Or.inl hz))
      ((hU.deriv z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hD : ∀ w ∈ points M.outer.inside, HasDerivAt (chartExt K)
      (Complex.exp (QuantumZipper.logDerivFwd (keyDrv K) (keyTime K)
        (w + ((g.y - g.x : ℝ) : ℂ)))) w := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hpreH w hw
    refine (hU.deriv z hz).congr_of_eventuallyEq ?_
    filter_upwards [hHo.mem_nhds (mem_image_of_mem φ hz)] with y hy
    obtain ⟨z', hz', rfl⟩ := hy
    exact hchiH z' hz'
  have hwall : ∀ x ∈ M.outer.flat, ∀ t : ℝ, t ∈ Ioo (-ρ) ρ → φ (t : ℂ) = (x : ℂ) →
      (chartLaunch K).wall x = t := by
    intro x _ t ht he
    change (chartExt K (x : ℂ)).re = t
    rw [← he, hchi t (hIoo ht), Complex.ofReal_re]
  have hsign : ∀ (x t : ℝ), t ∈ Ioo (-r) r → φ (t : ℂ) = (x : ℂ) →
      (x < 0 ↔ t < 0) ∧ (x = 0 ↔ t = 0) := by
    intro x t ht he
    have h1 : (φ (t : ℂ)).re = x := by rw [he, Complex.ofReal_re]
    have h2 : (φ ((0 : ℝ) : ℂ)).re = 0 := by
      rw [Complex.ofReal_zero, hU.collar.zero, Complex.zero_re]
    have hlt : (φ (t : ℂ)).re < (φ ((0 : ℝ) : ℂ)).re ↔ t < 0 :=
      hU.collar.mono.lt_iff_lt ht h0r
    have heq : (φ (t : ℂ)).re = (φ ((0 : ℝ) : ℂ)).re ↔ t = 0 :=
      hU.collar.mono.injOn.eq_iff ht h0r
    rw [h1, h2] at hlt heq
    exact ⟨hlt, heq⟩
  have hvalid : (chartLaunch K).valid M := by
    refine ⟨hU.ready, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · have h := hemb ((0 : ℝ) : ℂ) (Or.inr ⟨0, h0r, rfl⟩)
      rwa [Complex.ofReal_zero, hU.collar.zero] at h
    · have hval : ContinuousOn value (closure (onSphere M.outer.inside)) := by
        intro p hp
        obtain ⟨z, _, rfl⟩ := hrep p hp
        exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).continuousWithinAt
      have hmaps : MapsTo value (closure (onSphere M.outer.inside))
          (φ '' (H ∪ Complex.ofReal '' Ioo (-r) r)) := by
        intro p hp
        obtain ⟨z, hz, rfl⟩ := hrep p hp
        exact ⟨z, hz, rfl⟩
      exact OnePoint.continuous_coe.comp_continuousOn (hcc.comp hval hmaps)
    · intro p hp q hq he
      obtain ⟨z, hz, rfl⟩ := hrep p hp
      obtain ⟨z', hz', rfl⟩ := hrep q hq
      rw [hemb z hz, hemb z' hz'] at he
      rw [OnePoint.coe_injective he]
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hpreH w hw
      rw [hemb z (Or.inl hz)]
      exact mem_image_of_mem _ hz
    · rintro ⟨p, _, he⟩
      exact OnePoint.coe_ne_infty _ he
    · rw [hlc]
      exact fun w hw => (hD w hw).differentiableAt.differentiableWithinAt
    · change ContinuousOn (fun z => (QuantumZipper.logDerivFwd (keyDrv K) (keyTime K)
        (z + ((g.y - g.x : ℝ) : ℂ))).im) (points M.outer.inside)
      refine Complex.continuous_im.comp_continuousOn (hU.logCont.mono fun w hw => ?_)
      obtain ⟨z, hz, rfl⟩ := hpreH w hw
      exact mem_image_of_mem φ hz
    · intro w hw
      rw [hlc, (hD w hw).deriv]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      change _ = (‖Complex.exp _‖ : ℂ) * IGBlueprint.cis (QuantumZipper.logDerivFwd (keyDrv K)
        (keyTime K) (w + ((g.y - g.x : ℝ) : ℂ))).im
      unfold IGBlueprint.cis
      rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    · intro x hx y hy hxy
      obtain ⟨t, ht, he⟩ := hflat x hx
      obtain ⟨t', ht', he'⟩ := hflat y hy
      rw [hwall x hx t ht he, hwall y hy t' ht' he']
      refine (hU.collar.mono.lt_iff_lt (hIoo ht) (hIoo ht')).1 ?_
      change (φ (t : ℂ)).re < (φ (t' : ℂ)).re
      rw [he, he']
      simpa using hxy
    · intro x hx
      obtain ⟨t, ht, he⟩ := hflat x hx
      rw [hwall x hx t ht he]
      have h := hemb (t : ℂ) (Or.inr ⟨t, hIoo ht, rfl⟩)
      rwa [he] at h
  have hIooM : ∀ x ∈ Ioo M.outer.l M.outer.r, x ∈ M.outer.flat := fun x hx =>
    Ioo_subset_Icc_self hx
  have hnear : ∀ x : ℂ, 𝓝[points M.outer.inside] x ≤ 𝓝[H] x := fun x =>
    nhdsWithin_mono x (points_subset_H hM.2.2.1)
  have hmid : points M.middle.inside ⊆ points M.outer.inside := (within_sub hM.2.2.2.2).1
  refine ⟨M, hML, hKM, ⟨hvalid, ?_, ?_⟩, ⟨N4_6.idLaunch_valid hM hwI, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨t, ht, he⟩ := hflat x (hIooM x hx)
    have hwA : (N4_6.idLaunch Word.bare).wall x = x := rfl
    have hwB := hwall x (hIooM x hx) t ht he
    have hs := hsign x t (hIoo ht) he
    have ht2 : |t| < δ2 := (abs_lt.2 ht).trans_le hρ2
    rw [hwA, hwB]
    change (x ∈ Word.bare.marks ↔ t ∈ (chartWord K).marks) ∧
      (∃ a, Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝[points M.outer.inside] (x : ℂ)) (𝓝 a) ∧
        Tendsto (fun z => (QuantumZipper.logDerivFwd (keyDrv K) (keyTime K)
          (z + ((g.y - g.x : ℝ) : ℂ))).im) (𝓝[points M.outer.inside] (x : ℂ)) (𝓝 a)) ∧
      (x ∉ Word.bare.marks → Word.bare.heights k x = (chartWord K).heights k t)
    have harg : Tendsto (fun z => (QuantumZipper.logDerivFwd (keyDrv K) (keyTime K)
        (z + ((g.y - g.x : ℝ) : ℂ))).im) (𝓝[points M.outer.inside] (x : ℂ)) (𝓝 0) := by
      have h := hU.argReal t (hIoo ht)
      rw [he] at h
      exact h.mono_left (hnear (x : ℂ))
    refine ⟨?_, ⟨0, tendsto_const_nhds, harg⟩, fun hxm => ?_⟩
    · by_cases ht0 : t = 0
      · rw [ht0, hs.2.2 ht0]
        exact iff_of_true (zero_mem_marks _) (zero_mem_marks _)
      · have hx0 : x ≠ 0 := fun h => ht0 (hs.2.1 h)
        exact iff_of_false (exit_bare_heights k hx0).1 (hchart t ht2 ht0).1
    · have hx0 : x ≠ 0 := fun h => hxm (h ▸ zero_mem_marks _)
      have ht0 : t ≠ 0 := fun h => hx0 (hs.2.2 h)
      rw [(exit_bare_heights k hx0).2, (hchart t ht2 ht0).2]
      exact if_congr hs.1 rfl rfl
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := hrep p hp
    rw [hemb z hz]
    change φ z ∈ QuantumZipper.Hbar ∧
      Tendsto (fun w => pt (keyF K (w + (g.y : ℂ)))) (𝓝[IGBlueprint.H] (φ z)) (𝓝 (pt z))
    refine ⟨?_, (OnePoint.continuous_coe.tendsto z).comp (hU.lim z hz)⟩
    change 0 ≤ (φ z).im
    rcases hz with hz | ⟨t, ht, rfl⟩
    · exact le_of_lt (show 0 < (φ z).im from hU.collar.mapsH hz)
    · exact le_of_eq (hU.collar.real t ht).1.symm
  · intro x hx
    obtain ⟨t, ht, he⟩ := hflat x (hIooM x hx)
    have hxδ : |x| < δ1 := by
      have h := hηφ (x := (t : ℂ)) (by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_lt.2 ht).trans_le hρη)
      rwa [hU.collar.zero, dist_zero_right, he, Complex.norm_real, Real.norm_eq_abs] at h
    change (x ∈ Word.bare.marks ↔ x ∈ (incWord k g).marks) ∧
      (∃ a, Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝[points M.outer.inside] (x : ℂ)) (𝓝 a) ∧
        Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝[points M.outer.inside] (x : ℂ)) (𝓝 a)) ∧
      (x ∉ Word.bare.marks → Word.bare.heights k x = (incWord k g).heights k x)
    refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hxm => ?_⟩
    · by_cases hx0 : x = 0
      · rw [hx0]
        exact iff_of_true (zero_mem_marks _) (zero_mem_marks _)
      · exact iff_of_false (exit_bare_heights k hx0).1 (hm1 x (abs_lt.1 hxδ) hx0)
    · have hx0 : x ≠ 0 := fun h => hxm (h ▸ zero_mem_marks _)
      rw [(exit_bare_heights k hx0).2]
      exact (hh1 x (abs_lt.1 hxδ) hx0).symm
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hpreH w (hmid hw)
    rw [chartExt_apply hU (Or.inl hz)]
    exact hU.unzip z hz

/-- The three caps of `pNest p`, carried by the chart of the arc family `F`. -/
private def imageNests (i : FamIndex × (ℚ × ℚ × ℕ × ℕ)) : Set Nest :=
  {D | D.valid ∧ ∃ h1 h2 h3, D = ⟨imageCap (pNest i.2).inner (famQ i.1) h1,
    imageCap (pNest i.2).middle (famQ i.1) h2, imageCap (pNest i.2).outer (famQ i.1) h3⟩}

private theorem imageNests_subsingleton (i : FamIndex × (ℚ × ℚ × ℕ × ℕ)) :
    (imageNests i).Subsingleton := by
  rintro D ⟨_, _, _, _, rfl⟩ D' ⟨_, _, _, _, rfl⟩
  rfl

private theorem exists_image_nest {F : FamIndex} {p : ℚ × ℚ × ℕ × ℕ} (hp : (pNest p).valid)
    (hd : DifferentiableOn ℂ (famQ F) famDom)
    (hcl : closure (points (famCap p).inside) ⊆ famDom)
    (hi : InjOn (famQ F) (closure (points (famCap p).inside)))
    (hH : MapsTo (famQ F) H H) (h0 : famQ F 0 = 0)
    (hreal : ∀ t ∈ (famCap p).flat, (famQ F t).im = 0)
    (hmono : StrictMonoOn (fun t : ℝ => (famQ F t).re) (famCap p).flat)
    (hder : ∀ t ∈ (famCap p).flat, ∃ c : ℝ, 0 < c ∧ deriv (famQ F) t = (c : ℂ)) :
    ∃ D ∈ imageNests (F, p),
      points D.middle.inside ⊆ famQ F '' points (pNest p).middle.inside ∧
      closure (points D.outer.inside) ⊆ famQ F '' closure (points (famCap p).inside) ∧
      D.inner.edge.trace = atInfinity (famQ F) '' (pNest p).inner.edge.trace := by
  have hout : (pNest p).outer = famCap p := rfl
  have hMO := within_sub hp.2.2.2.2
  have hIM := within_sub hp.2.2.2.1
  have hU : IsOpen famDom := isOpen_famDom
  have himg : ∀ C : Cap, C.valid → points C.inside ⊆ points (famCap p).inside →
      C.flat ⊆ (famCap p).flat → ∃ ho : IsOpen (famQ F '' points C.inside),
      (imageCap C (famQ F) ho).valid ∧
      ContinuousOn (atInfinity (famQ F)) (closure (onSphere C.inside)) ∧
      InjOn (atInfinity (famQ F)) (closure (onSphere C.inside)) ∧
      onSphere (imageCap C (famQ F) ho).inside = atInfinity (famQ F) '' onSphere C.inside ∧
      (imageCap C (famQ F) ho).edge.trace = atInfinity (famQ F) '' C.edge.trace := by
    intro C hC hsub hfl
    have hsubc := closure_mono hsub
    exact image_cap_valid hC hU hd (hsubc.trans hcl) (hi.mono hsubc) hH h0
      (fun x hx => hreal x (hfl hx)) (hmono.mono hfl) (fun x hx => hder x (hfl hx))
  obtain ⟨o1, v1, c1, i1, s1, e1⟩ := himg (pNest p).inner hp.1 (hIM.1.trans hMO.1)
    (hIM.2.trans hMO.2)
  obtain ⟨o2, v2, c2, i2, s2, e2⟩ := himg (pNest p).middle hp.2.1 hMO.1 hMO.2
  obtain ⟨o3, v3, c3, i3, s3, e3⟩ := himg (pNest p).outer hp.2.2.1 subset_rfl subset_rfl
  have hflat : ∀ C : Cap, C.valid → C.flat ⊆ (famCap p).flat → ∀ x y : ℝ, x ∈ C.flat →
      y ∈ C.flat → x < y → (famQ F x).re < (famQ F y).re := fun C _ hfl x y hx hy hxy =>
    hmono (hfl hx) (hfl hy) hxy
  have hl : ∀ C : Cap, C.valid → C.l ∈ C.flat := fun C hC => ⟨le_rfl, (hC.1.trans hC.2.1).le⟩
  have hr : ∀ C : Cap, C.valid → C.r ∈ C.flat := fun C hC => ⟨(hC.1.trans hC.2.1).le, le_rfl⟩
  have hf1 : (pNest p).inner.flat ⊆ (famCap p).flat := hIM.2.trans hMO.2
  have hf2 : (pNest p).middle.flat ⊆ (famCap p).flat := hMO.2
  have w12 : (imageCap (pNest p).inner (famQ F) o1).within
      (imageCap (pNest p).middle (famQ F) o2) := by
    refine mapped_cap_within hp.2.1 hp.2.2.2.1 c2 i2 s1 s2 e2 ?_ ?_
    · exact hflat (famCap p) hp.2.2.1 subset_rfl _ _ (hf2 (hl _ hp.2.1)) (hf1 (hl _ hp.1))
        hp.2.2.2.1.1
    · exact hflat (famCap p) hp.2.2.1 subset_rfl _ _ (hf1 (hr _ hp.1)) (hf2 (hr _ hp.2.1))
        hp.2.2.2.1.2.1
  have w23 : (imageCap (pNest p).middle (famQ F) o2).within
      (imageCap (pNest p).outer (famQ F) o3) := by
    refine mapped_cap_within hp.2.2.1 hp.2.2.2.2 c3 i3 s2 s3 e3 ?_ ?_
    · exact hflat (famCap p) hp.2.2.1 subset_rfl _ _ (hl _ hp.2.2.1) (hf2 (hl _ hp.2.1))
        hp.2.2.2.2.1
    · exact hflat (famCap p) hp.2.2.1 subset_rfl _ _ (hf2 (hr _ hp.2.1)) (hr _ hp.2.2.1)
        hp.2.2.2.2.2.1
  refine ⟨⟨_, _, _⟩, ⟨⟨v1, v2, v3, w12, w23⟩, o1, o2, o3, rfl⟩, subset_rfl, ?_, e1⟩
  change closure (famQ F '' points (famCap p).inside) ⊆ famQ F '' closure (points (famCap p).inside)
  exact closure_minimal (image_mono subset_closure)
    ((isCompact_closure_points hp.2.2.1).image_of_continuousOn
      (hd.continuousOn.mono hcl)).isClosed

/-- One countable family of nests: for every uniformized record, hitting arc and
incoming curve there is a nest around the incoming arc and one around the image arc. -/
theorem geo_nests (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∃ F : Set Nest, F.Countable ∧ (∀ N ∈ F, N.valid) ∧
      ∀ (a : Stage) (K : ShoreKey k g) (s : Side) (m yhit t r ρ x : ℝ) (φ : ℂ → ℂ)
        (γ : ℝ → ℂ) (d : Curve) (O : Window),
        Uniformized a K φ r → HitArc γ t yhit → ChartHeights K s m yhit →
        InitialArcs d φ γ t → d.trace ⊆ closure half → x ≠ 0 → 0 < ρ →
        (Metric.ball (0 : ℂ) ρ ∩ H) ∪ γ '' Ioo 0 t ⊆ points O →
        ∀ u ∈ Ioo 0 t, ∃ M ∈ F, ∃ N ∈ F,
          ChartNest k g K M ∧ PlainNest k (incWord k g) M ∧ Inverts k g a K M ∧
          PlainNest k (chartWord K) N ∧ x ∉ N.outer.flat ∧ N.middle.inside ≤ O ∧
          ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
            (chartLaunch K).segment M c = idSeg M d → pt (γ u) ∈ (idSeg N c).trace := by
  refine ⟨listedNests ∪ ⋃ i, imageNests i,
    countable_listedNests.union (countable_iUnion fun i => (imageNests_subsingleton i).countable),
    ?_, ?_⟩
  · rintro N (hN | hN)
    · exact valid_of_listed hN
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hN
      exact hi.1
  intro a K s m yhit t r ρ x φ γ d O hU hγ hC hinit hdtr hx hρ hO u hu
  have hk0 : 0 < k := hk.1
  -- the arc, completed at its launch point
  set γ' : ℝ → ℂ := fun v => if v ≤ 0 then 0 else γ v with hγ'
  set T : ℝ := (u + t) / 2 with hT
  have huT : u < T := by rw [hT]; linarith [hu.2]
  have hTt : T < t := by rw [hT]; linarith [hu.2]
  have hpos : ∀ v, 0 < v → γ' v = γ v := fun v hv => if_neg (not_le.2 hv)
  have h00 : γ' 0 = 0 := if_pos le_rfl
  have hγ'c : ContinuousOn γ' (Icc 0 T) := by
    intro v hv
    rcases hv.1.eq_or_lt with h | h
    · subst h
      have h1 : ContinuousWithinAt γ' (Ioi 0) 0 := by
        change Tendsto γ' (𝓝[>] 0) (𝓝 (γ' 0))
        rw [h00]
        refine hγ.start.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hpos w hw).symm
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
    · have h1 : ContinuousAt γ v := hγ.cont.continuousAt (Ioo_mem_nhds h (hv.2.trans_lt hTt))
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h] with w hw
      exact (hpos w hw).symm
  have hγ'H : ∀ v ∈ Ioc 0 T, γ' v ∈ H := fun v hv => by
    rw [hpos v hv.1]
    exact hγ.mapsH ⟨hv.1, hv.2.trans_lt hTt⟩
  have hγ'i : InjOn γ' (Icc 0 T) := by
    have hne : ∀ v ∈ Icc 0 T, 0 < v → γ' v ≠ 0 := fun v hv h0v he => by
      have h1 : 0 < (γ' v).im := hγ'H v ⟨h0v, hv.2⟩
      rw [he] at h1
      exact lt_irrefl _ h1
    intro v hv w hw he
    rcases hv.1.eq_or_lt with h | h <;> rcases hw.1.eq_or_lt with h' | h'
    · rw [← h, ← h']
    · rw [← h, h00] at he
      exact absurd he.symm (hne w hw h')
    · rw [← h', h00] at he
      exact absurd he (hne v hv h)
    · rw [hpos v h, hpos w h'] at he
      exact hγ.inj ⟨h, hv.2.trans_lt hTt⟩ ⟨h', hw.2.trans_lt hTt⟩ he
  set K₀ : Set ℂ := γ' '' Icc 0 u with hK₀def
  have hK₀ : IsCompact K₀ :=
    isCompact_Icc.image_of_continuousOn (hγ'c.mono (Icc_subset_Icc le_rfl huT.le))
  have hKH : ∀ z ∈ K₀, z ∈ H ∨ z = 0 := by
    rintro _ ⟨v, hv, rfl⟩
    rcases hv.1.eq_or_lt with h | h
    · exact Or.inr (by rw [← h, h00])
    · exact Or.inl (hγ'H v ⟨h, hv.2.trans huT.le⟩)
  obtain ⟨M, hML, hKM, hCN, hPM, hInv⟩ := exists_chart_nest hk hg hU hC hK₀ hKH
  have hM := valid_of_listed hML
  -- the nest around the image arc
  obtain ⟨δ, hδ, hchart⟩ := chart_radius hk0 K hC
  set ρ' : ℝ := min (min ρ |x|) δ with hρ'def
  have hρ' : 0 < ρ' := lt_min (lt_min hρ (abs_pos.2 hx)) hδ
  have hρ'ρ : ρ' ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ'x : ρ' ≤ |x| := (min_le_left _ _).trans (min_le_right _ _)
  have hρ'δ : ρ' ≤ δ := min_le_right _ _
  set O' : Set ℂ := Metric.ball 0 ρ' ∪ (points O ∩ H) with hO'def
  have hO'o : IsOpen O' := Metric.isOpen_ball.union (O.2.inter isOpen_halfPlane)
  have hγO : ∀ v ∈ Icc 0 T, γ' v ∈ O' := by
    intro v hv
    rcases hv.1.eq_or_lt with h | h
    · rw [← h, h00]
      exact Or.inl (Metric.mem_ball_self hρ')
    · have hvt : v ∈ Ioo 0 t := ⟨h, hv.2.trans_lt hTt⟩
      rw [hpos v h]
      exact Or.inr ⟨hO (Or.inr (mem_image_of_mem γ hvt)), hγ.mapsH hvt⟩
  obtain ⟨F0, p, _, hp, _, _, _, hd', hcl, hi, hHH, h0', hreal, hmono, hder, hinO, _, _, _,
    havoid⟩ := exists_arc_nest (u := u) (T := T) hγ'c hγ'i h00 hγ'H hu.1.le huT hO'o hγO
  obtain ⟨D, hDF, hDmid, hDcl, hDe⟩ :=
    exists_image_nest hp hd' hcl hi hHH h0' hreal hmono hder
  have hDv : D.valid := hDF.1
  have hDO : closure (points D.outer.inside) ⊆ O' := by
    refine hDcl.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hinO z hz
  have hsmall : ∀ y ∈ D.outer.flat, |y| < ρ' := by
    intro y hy
    have h1 : realPt y ∈ closure (onSphere D.outer.inside) :=
      N37_3.realPt_mem_closure hDv.2.2.1 hy
    rw [closed_cap_image hDv.2.2.1] at h1
    obtain ⟨w, hw, he⟩ := h1
    have hwy : w = (y : ℂ) := OnePoint.coe_injective he
    rcases hDO (hwy ▸ hw) with h | ⟨_, h⟩
    · rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h
    · have h2 : 0 < (y : ℂ).im := h
      rw [Complex.ofReal_im] at h2
      exact absurd h2 (lt_irrefl _)
  refine ⟨M, Or.inl hML, D, Or.inr (mem_iUnion.2 ⟨(F0, p), hDF⟩), hCN, hPM, hInv,
    ⟨N4_6.idLaunch_valid hDv hU.ready, ?_⟩, fun h => ?_, ?_, ?_⟩
  · intro y hy
    have hyδ : |y| < δ := (hsmall y (Ioo_subset_Icc_self hy)).trans_le hρ'δ
    change (y ∈ Word.bare.marks ↔ y ∈ (chartWord K).marks) ∧
      (∃ a, Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝[points D.outer.inside] (y : ℂ)) (𝓝 a) ∧
        Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝[points D.outer.inside] (y : ℂ)) (𝓝 a)) ∧
      (y ∉ Word.bare.marks → Word.bare.heights k y = (chartWord K).heights k y)
    refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hym => ?_⟩
    · by_cases hy0 : y = 0
      · rw [hy0]
        exact iff_of_true (zero_mem_marks _) (zero_mem_marks _)
      · exact iff_of_false (exit_bare_heights k hy0).1 (hchart y hyδ hy0).1
    · have hy0 : y ≠ 0 := fun h => hym (h ▸ zero_mem_marks _)
      rw [(exit_bare_heights k hy0).2, (hchart y hyδ hy0).2]
  · exact absurd ((hsmall x h).trans_le hρ'x) (lt_irrefl _)
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hDmid hz
    have hwo : w ∈ points (famCap p).inside := (within_sub hp.2.2.2.2).1 hw
    have hwH : w ∈ H := points_subset_H hp.2.2.1 hwo
    rcases hinO w (subset_closure hwo) with h | h
    · exact hO (Or.inl ⟨Metric.ball_subset_ball hρ'ρ h, hHH hwH⟩)
    · exact h.1
  intro c hc0 hctr hseg
  obtain ⟨v, hv, hd0, hdv, _, hdim⟩ := hinit u hu
  set f : SphereMap := (chartLaunch K).embed with hf
  set K' : Set Sph := closure (onSphere M.outer.inside) with hK'def
  have hA : (chartLaunch K).valid M := hCN.1
  have hfc : ContinuousOn f K' := hA.2.2.1
  have hfi : InjOn f K' := hA.2.2.2.1
  have hK' : IsCompact K' := isClosed_closure.isCompact
  set E : Set Sph := D.inner.edge.trace with hEdef
  have hEc : IsClosed E := (N19_2.isCompact_trace _).isClosed
  have he : idSeg M d = d.through M.inner.edge.trace := idSeg_eq_through hM hd0 hdtr
  have hmap : (idSeg M d).map f = c.through (f '' M.inner.edge.trace) := by
    rw [← hseg]
    exact N5_4.segment_map_embed hM hA hc0 hctr
  have hsub : (idSeg M d).trace ⊆ K' :=
    (launch_segment_map_spec hM (N4_6.idLaunch_valid hM N4_6.ready_bare) hd0 hdtr).1
  set E' : Set Sph := K' ∩ f ⁻¹' E with hE'def
  have hE'c : IsClosed E' := hfc.preimage_isClosed_of_isClosed isClosed_closure hEc
  have hfE : ((idSeg M d).map f).through E = ((idSeg M d).through E').map f := by
    rw [← N6_4.through_map_injOn hK' hsub hfc hfi hE'c inter_subset_left]
    refine through_congr_run fun τ hτ => ?_
    have h1 : ((idSeg M d).map f).run τ ∈ ((idSeg M d).map f).trace := mem_image_of_mem _ hτ
    rw [trace_map_compact hK' hsub hfc] at h1
    obtain ⟨y, hy, hye⟩ := h1
    constructor
    · intro h
      exact ⟨y, ⟨hsub hy, by rw [mem_preimage, hye]; exact h⟩, hye⟩
    · rintro ⟨z, hz, hze⟩
      rw [← hze]
      exact hz.2
  have hv01 : v ∈ unitInterval := ⟨hv.1.le, hv.2⟩
  have hpoint : ∀ τ ∈ Icc 0 v, ∃ z ∈ K₀, z ∈ H ∪ Complex.ofReal '' Ioo (-r) r ∧
      d.run τ = pt (φ z) := by
    intro τ hτ
    have h0r : (0 : ℂ) ∈ H ∪ Complex.ofReal '' Ioo (-r) r :=
      Or.inr ⟨0, ⟨neg_lt_zero.2 hU.pos, hU.pos⟩, Complex.ofReal_zero⟩
    have h1 : d.run τ ∈ d.run '' Icc 0 v := mem_image_of_mem _ hτ
    rw [hdim] at h1
    obtain ⟨w, hw, hwe⟩ := h1
    rcases hw with rfl | ⟨σ, hσ, rfl⟩
    · refine ⟨0, ⟨0, ⟨le_rfl, hu.1.le⟩, h00⟩, h0r, ?_⟩
      rw [hU.collar.zero]
      exact hwe.symm
    · refine ⟨γ σ, ⟨σ, ⟨hσ.1.le, hσ.2⟩, hpos σ hσ.1⟩, Or.inl (hγ.mapsH ?_), hwe.symm⟩
      exact ⟨hσ.1, hσ.2.trans_lt hu.2⟩
  have hav1 : ∀ τ ∈ Icc 0 v, d.run τ ∉ M.inner.edge.trace := by
    intro τ hτ
    obtain ⟨z, hz, _, he'⟩ := hpoint τ hτ
    rw [he']
    exact capRel_not_edge hM.1 (hKM (mem_image_of_mem φ hz))
  have hav2 : ∀ τ ∈ Icc 0 v, d.run τ ∉ E' := by
    intro τ hτ h
    obtain ⟨z, hz, hzr, he'⟩ := hpoint τ hτ
    obtain ⟨σ, hσ, hσz⟩ := hz
    have h1 : f (d.run τ) = pt z := by
      rw [he', hf]
      change pt (chartExt K (φ z)) = pt z
      rw [chartExt_apply hU hzr]
    have h2 : pt (γ' σ) ∈ E := by
      rw [hσz, ← h1]
      exact h.2
    rw [hDe] at h2
    exact havoid σ hσ h2
  have hγu : γ u ∈ H := hγ.mapsH hu
  have hfv : f (d.run v) = pt (γ u) := by
    rw [hdv, hf]
    change pt (chartExt K (φ (γ u))) = pt (γ u)
    rw [chartExt_apply hU (Or.inl hγu)]
  have hmem : d.run v ∈ ((idSeg M d).through E').trace := by
    rw [he]
    exact (two_cuts d M.inner.edge.trace hE'c).2 v hv01 hav1 hav2
  have hsub' : ((idSeg M d).through E').trace ⊆ K' :=
    ((N4_1.trace_through_subset _ _).trans
      (image_mono (Icc_subset_Icc le_rfl (N15_3G1Cut.firstTime_mem _ _).2))).trans hsub
  have h1 : pt (γ u) ∈ (((idSeg M d).map f).through E).trace := by
    rw [hfE, trace_map_compact hK' hsub' hfc, ← hfv]
    exact mem_image_of_mem f hmem
  rw [hmap] at h1
  rw [idSeg_eq_through hDv hc0 hctr]
  exact (two_cuts c (f '' M.inner.edge.trace) hEc).1 h1

/-- The incoming curve of the physical field stays in the closed half plane. -/
theorem inc_closed (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, (incCurve k g h).trace ⊆ closure half := by
  have h := N5_4.ae_graph_geom hk.1 (N5_2.word_ordered g.steps k g.y g.β)
  rw [← N42_1WordField.word_flow_field_law hg.1 hk.1 g.y g.β] at h
  have e : startField k g.y g.β = InteractingSLE.Exist.flowField g.y (g.β * chi k) :=
    funext fun h => N42_1Translation.pullAdd_translate g.y (g.β * chi k) h
  change ∀ᵐ H ∂g.steps.law.map (InteractingSLE.Exist.flowField g.y (g.β * chi k)),
    (graphPath k (incWord k g) H).start = pt 0 ∧
      (graphPath k (incWord k g) H).trace ⊆ closure half at h
  rw [← e] at h
  exact (ae_of_ae_map (measurable_startField k g.y g.β).aemeasurable h).mono fun _ hh => hh.2

end IGBlueprint.Lib.N27_3
