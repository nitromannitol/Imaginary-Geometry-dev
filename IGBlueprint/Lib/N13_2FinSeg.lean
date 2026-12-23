import IGBlueprint.Lib.N13_2FinCpl
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N8_1FinKey
import IGBlueprint.Lib.AeFactor

/-!
# Node 13.2: the chart image of one piece of a pass

`stage_ac`: for a ready word `w` whose right weights keep the path off the right ray, the law of the
chord of `w` read through an inclusion `F` is absolutely continuous with respect to the chord of any
word `v` whose heights are those of `w` read through `F` (`Same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N4_6ReceiverIndex

/-- A simple curve inside another one with the same end points is that curve. -/
theorem eq_of_sub {l z : Curve} (hl : l.Simple) (hz : z.Simple) (hs : z.trace ⊆ l.trace)
    (h0 : z.start = l.start) (h1 : z.finish = l.finish) : z = l := by
  have e0 : l.firstTime {z.start} = 0 := by
    rw [h0]; exact N14_1.firstTime_start rfl
  have m1 : z.finish ∈ l.trace := by rw [h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have m0 : z.start ∈ l.trace := by rw [h0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨ht, he⟩ := N17_2Step.firstTime_spec m1
  have e1 : l.firstTime {z.finish} = 1 :=
    hl ht ⟨zero_le_one, le_rfl⟩ (he.trans h1)
  have h := N3_2.between_simple hl hz hs ⟨m0, m1, by rw [e0]; exact ht.1⟩
  rw [Curve.between, e0, e1, N1_1.part_zero_one] at h
  exact h.symm

/-- The path of a stage which stays off the right ray. -/
structure Chd (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt 0
  sub : c.trace ⊆ closure half
  off : Disjoint c.trace Side.right.physicalRay
  last : c.finish = pole ∨ pole ∉ c.trace

theorem chd_of_fit {w : Word} {a : Stage} (h : N7_3Fin.Fit .left w a) : Chd a.path where
  simple := h.simple
  start := h.walk.start
  sub := h.walk.sub
  off := h.off
  last := by
    by_cases hl : a.life = ⊤
    · exact Or.inl (StrongMarkov.path_finish' h.gen hl)
    · obtain ⟨x, hS, -⟩ := h.stop_at (lt_top_iff_ne_top.2 hl)
      right
      rw [hS.tr]
      rintro ⟨z, -, hz⟩
      exact pt_ne_pole z hz

theorem ae_chd {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (hr : ∀ r, 0 ≤ r → avoid k ≤ w.cum .right r) : ∀ᵐ c ∂chordal k w, Chd c := by
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec hk hw
  have h4 := N8_1Fin.aeFit hk .left w hw hr
  rw [← h2] at h4
  filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c h5 h6
  have := chd_of_fit h6
  rwa [h5.1] at this

section Det

variable {F L : SphereMap} {a b a₀ q j : ℝ} {c₀ c : Curve}

theorem off_real {c : Curve} (h : Chd c) {x : ℝ} (hx : 0 < x) : realPt x ∉ c.trace := fun hm =>
  disjoint_left.1 h.off hm ⟨x, mem_right hx, rfl⟩

/-- The case of a path to the pole. -/
theorem det_top (IL : Incl L a₀ q) (IG : Incl (F ∘ L) a₀ q) (I : Incl F a b)
    (hj : realPt j ∉ L '' closure half) (hj0 : 0 < j) (h₀ : Chd c₀) (h : Chd c)
    (hE : ∀ y ∈ c₀.trace, y ∈ L '' (closure half \ realPt '' Icc a₀ q))
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a₀ →
      seg (nest i) L c₀ = seg (nest i) (F ∘ L) c) (hf : c₀.finish = pole) :
    c₀.map F = c := by
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hr1 : c₀.run 1 = pole := hf
  have hrt : ∀ u ∈ Icc (0 : ℝ) 1, c₀.run u ∈ c₀.trace := fun u hu => ⟨u, hu, rfl⟩
  have hfar : ∀ u ∈ Ico (0 : ℝ) 1, c₀.run u ∉ far j := by
    rintro u hu (h' | ⟨y, hy, h'⟩)
    · exact absurd (h₀.simple ⟨hu.1, hu.2.le⟩ h1I (h'.trans hr1.symm)) hu.2.ne
    · exact off_real h₀ (hj0.trans_le hy) (h' ▸ hrt u ⟨hu.1, hu.2.le⟩)
  have hpt : ∀ u ∈ Ico (0 : ℝ) 1, F (c₀.run u) ∈ c.trace := by
    intro u hu
    obtain ⟨x, hx, he⟩ := hE _ (hrt u ⟨hu.1, hu.2.le⟩)
    have h2 := follow_point (G := F ∘ L) IL IG hj h₀.start h₀.sub h.start h.sub hseg
      (t := u) ⟨hu.1, hu.2.le⟩ (fun v hv => hE _ (hrt v ⟨hv.1, hv.2.trans hu.2.le⟩))
      (fun v hv => hfar v ⟨hv.1, hv.2.trans_lt hu.2⟩) hx.1 ⟨u, ⟨hu.1, le_rfl⟩, he.symm⟩
    rw [Function.comp_apply, he] at h2
    exact h2
  have hcomp : ContinuousOn (fun u => F (c₀.run u)) (Icc 0 1) :=
    I.cont.comp (N1_2.continuousOn_run c₀) fun u hu => h₀.sub (hrt u hu)
  have hctr : IsClosed c.trace := by
    rw [N15_3G1Cut.trace_eq_range]
    exact (isCompact_range c.rep.continuous).isClosed
  have hpt' : ∀ u ∈ Icc (0 : ℝ) 1, F (c₀.run u) ∈ c.trace := by
    intro u hu
    rcases hu.2.lt_or_eq with h' | rfl
    · exact hpt u ⟨hu.1, h'⟩
    · have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
        rw [closure_Ico one_ne_zero.symm]
        exact ⟨zero_le_one, le_rfl⟩
      have h2 : ContinuousWithinAt (fun u => F (c₀.run u)) (Ico 0 1) 1 :=
        (hcomp 1 hu).mono Ico_subset_Icc_self
      have h3 : (fun u => F (c₀.run u)) '' Ico 0 1 ⊆ c.trace := image_subset_iff.2 hpt
      exact closure_minimal h3 hctr (h2.mem_closure_image h1)
  have hsub : (c₀.map F).trace ⊆ c.trace := by
    rw [trace_map_on cpt_half h₀.sub I.cont]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact hpt' u hu
  have hfin : (c₀.map F).finish = pole := by
    rw [finish_map_on h₀.sub I.cont, hf, I.top]
  refine eq_of_sub h.simple (simple_map_on h₀.simple h₀.sub I.cont I.inj) hsub ?_ ?_
  · rw [start_map_on h₀.sub I.cont, h₀.start, I.zero, h.start]
  · rw [hfin]
    refine (h.last.resolve_right fun hn => hn ?_).symm
    have := hsub ⟨1, h1I, rfl⟩
    rwa [show (c₀.map F).run 1 = pole from hfin] at this

/-- The case of a path which ends at a real point: one nest contains it. -/
theorem det_fin (IL : Incl L a₀ q) (IG : Incl (F ∘ L) a₀ q)
    (h₀ : Chd c₀) (h : Chd c)
    (hE : ∀ y ∈ c₀.trace, y ∈ L '' (closure half \ realPt '' Icc a₀ q))
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a₀ →
      seg (nest i) L c₀ = seg (nest i) (F ∘ L) c) (hf : pole ∉ c₀.trace) :
    c₀.map F = c := by
  have hc₀ : IsClosed c₀.trace := by
    rw [N15_3G1Cut.trace_eq_range]
    exact (isCompact_range c₀.rep.continuous).isClosed
  set K' : Set Sph := closure half ∩ L ⁻¹' c₀.trace with hK'
  have hK'c : IsCompact K' := (IL.cont.preimage_isClosed_of_isClosed isClosed_closure hc₀).isCompact
  have hpole : pole ∉ K' := by
    rintro ⟨-, h'⟩
    refine hf ?_
    rwa [mem_preimage, IL.top] at h'
  have hval : ContinuousOn value K' := fun y hy =>
    (N4_5.continuousAt_value fun h => hpole (h ▸ hy)).continuousWithinAt
  set K : Set ℂ := value '' K' with hKdef
  have hK : IsCompact K := hK'c.image_of_continuousOn hval
  have hKpt : ∀ z ∈ K, pt z ∈ K' := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [N4_5.pt_value' fun h => hpole (h ▸ hy)]
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  obtain ⟨i, hi, hcov⟩ := N4_6IndexedCover.exists_indexed_cover hK
    (fun z hz => im_of_closure (hKpt z hz).1) (l := -(max M 0 + 1)) (r := a₀) (by linarith) IL.apos
    (fun z hz hz0 => by
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
      have h1 : realPt z.re ∈ K' := by
        have := hKpt z hz
        rwa [hzr] at this
      constructor
      · have h2 := (Complex.abs_re_le_norm z).trans (hM z hz)
        have h3 := neg_le_of_abs_le h2
        linarith [le_max_left M 0]
      · by_contra h6
        obtain ⟨h1h, h2⟩ := h1
        obtain ⟨y, hy, h3⟩ := hE _ h2
        have h4 : realPt z.re = y := IL.inj h1h hy.1 h3.symm
        have h5 : z.re ∉ Icc a₀ q := fun h => hy.2 ⟨_, h, h4⟩
        have h7 : q < z.re := by
          by_contra h7
          exact h5 ⟨not_lt.1 h6, not_lt.1 h7⟩
        obtain ⟨j, hj⟩ := IL.gap
        have h8 := rl_gt IL hj h7
        have h9 : realPt (rl L z.re) ∈ c₀.trace := by
          rw [← rl_spec IL h5]; exact h2
        exact off_real h₀ ((gap_pos IL hj).trans h8) h9)
  set N := nest i with hNdef
  have hN : N.valid := nest_valid i
  have hflat : N.outer.flat ⊆ Iio a₀ := hi.trans fun _ h => h.2
  obtain ⟨AL, hAL⟩ := incl_lift IL
  obtain ⟨AG, hAG⟩ := incl_lift IG
  have hready : Word.bare.ready := N5_2.ready_of_legal ⟨⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩, fun s r _ => by
      rw [cum_cl]; cases s <;> simp [cl, Word.bare, Word.atSide, Side.select]⟩
  have hLv := launch_valid IL hN hflat hready hAL
  have hGv := launch_valid IG hN hflat hready hAG
  have hio := N4_1.closure_inner_subset hN
  have hoh := closure_mono (outer_half hN)
  have hmemK : ∀ y ∈ K', y ∈ closure (onSphere N.inner.inside) ∧ y ∉ N.inner.edge.trace :=
    fun y hy => by
      have h1 := hcov (value y) ⟨y, hy, rfl⟩
      rwa [N4_5.pt_value' fun h => hpole (h ▸ hy)] at h1
  -- the first path does not meet the edge
  have hdis : ∀ u : unitInterval, c₀.rep u ∉ L '' N.inner.edge.trace := by
    rintro u ⟨e, he, h'⟩
    exact (hmemK e ⟨edge_half hN he, by
      rw [mem_preimage, h']; exact N17_2Chart.rep_mem_trace c₀ u⟩).2 he
  have hthr : c₀.through (L '' N.inner.edge.trace) = c₀ := by
    show c₀.part 0 (c₀.firstTime _) = c₀
    rw [N2_9.firstTime_eq_one hdis, N1_1.part_zero_one]
  have hsL := N4_1.segment_trace_subset hN hLv h₀.start h₀.sub
  have hsG := N4_1.segment_trace_subset hN hGv h.start h.sub
  have hs := hseg i hflat
  change (c₀.through (L '' N.inner.edge.trace)).map (InverseOn L (closure (onSphere N.outer.inside))) =
    (c.through ((F ∘ L) '' N.inner.edge.trace)).map
      (InverseOn (F ∘ L) (closure (onSphere N.outer.inside))) at hs
  change (c₀.through (L '' N.inner.edge.trace)).trace ⊆ L '' _ at hsL
  change (c.through ((F ∘ L) '' N.inner.edge.trace)).trace ⊆ (F ∘ L) '' _ at hsG
  rw [hthr] at hs hsL
  have ciL : ContinuousOn (InverseOn L (closure (onSphere N.outer.inside)))
      (L '' closure (onSphere N.inner.inside)) := N4_1.continuousOn_inverseOn hN hLv
  have ciG : ContinuousOn (InverseOn (F ∘ L) (closure (onSphere N.outer.inside)))
      ((F ∘ L) '' closure (onSphere N.inner.inside)) := N4_1.continuousOn_inverseOn hN hGv
  have kL : IsCompact (L '' closure (onSphere N.inner.inside)) := N4_1.isCompact_F hN hLv
  have kG : IsCompact ((F ∘ L) '' closure (onSphere N.inner.inside)) := N4_1.isCompact_F hN hGv
  have iL : ∀ {x}, x ∈ closure (onSphere N.inner.inside) →
      InverseOn L (closure (onSphere N.outer.inside)) (L x) = x := fun hx =>
    inverseOn_eq (IL.inj.mono hoh) (hio hx)
  have iG : ∀ {x}, x ∈ closure (onSphere N.inner.inside) →
      InverseOn (F ∘ L) (closure (onSphere N.outer.inside)) ((F ∘ L) x) = x := fun hx =>
    inverseOn_eq (IG.inj.mono hoh) (hio hx)
  have kI : IsCompact (closure (onSphere N.inner.inside)) := isClosed_closure.isCompact
  -- the second path does not meet the edge
  have hthr' : c.through ((F ∘ L) '' N.inner.edge.trace) = c := by
    show c.part 0 (c.firstTime _) = c
    rw [N2_9.firstTime_eq_one, N1_1.part_zero_one]
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ := hcon
    have hEc : IsClosed ((F ∘ L) '' N.inner.edge.trace) := N4_1.isClosed_E hN hGv
    have h1 := N4_6ClosedHit.first_hits (c := c) hEc (not_disjoint_iff.2
      ⟨_, N17_2Chart.rep_mem_trace c u, hu⟩)
    have h2 : (c.through ((F ∘ L) '' N.inner.edge.trace)).finish ∈
        (F ∘ L) '' N.inner.edge.trace := by
      show (c.part 0 _).finish ∈ _
      rw [N1_1J.part_finish]
      exact h1
    obtain ⟨e, he, h3⟩ := h2
    have heI : e ∈ closure (onSphere N.inner.inside) := by
      refine frontier_subset_closure ?_
      rw [N4_1.frontier_of_valid hN.1]
      exact Or.inl he
    have h4 := congrArg Curve.finish hs
    have h5 : (c₀.map (InverseOn L (closure (onSphere N.outer.inside)))).finish =
        InverseOn L (closure (onSphere N.outer.inside)) c₀.finish := by
      rw [N17_2Chart.map_eq kL hsL ciL, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
      exact congrArg _ (N17_2Chart.run_coe c₀ 1).symm
    have h6 : ((c.through ((F ∘ L) '' N.inner.edge.trace)).map
        (InverseOn (F ∘ L) (closure (onSphere N.outer.inside)))).finish = e := by
      rw [N17_2Chart.map_eq kG hsG ciG, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
      rw [show (c.through ((F ∘ L) '' N.inner.edge.trace)).rep 1 =
        (c.through ((F ∘ L) '' N.inner.edge.trace)).finish from
          (N17_2Chart.run_coe _ 1).symm, ← h3]
      exact iG heI
    rw [h5, h6] at h4
    have hfm : c₀.finish ∈ c₀.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨x, hx, h7⟩ := hsL hfm
    rw [← h7, iL hx] at h4
    exact (hmemK x ⟨hoh (hio hx), by rw [mem_preimage, h7]; exact hfm⟩).2 (h4 ▸ he)
  rw [hthr'] at hs hsG
  -- read both back
  have m1 : MapsTo (InverseOn L (closure (onSphere N.outer.inside)))
      (L '' closure (onSphere N.inner.inside)) (closure (onSphere N.inner.inside)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [iL hx]; exact hx
  have m2 : MapsTo (InverseOn (F ∘ L) (closure (onSphere N.outer.inside)))
      ((F ∘ L) '' closure (onSphere N.inner.inside)) (closure (onSphere N.inner.inside)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [iG hx]; exact hx
  have cFL : ContinuousOn (F ∘ L) (closure (onSphere N.inner.inside)) :=
    IG.cont.mono (hio.trans hoh)
  have h1 := congrArg (fun d : Curve => d.map (F ∘ L)) hs
  rw [N17_2Chart.map_map kL kI hsL ciL m1 cFL, N17_2Chart.map_map kG kI hsG ciG m2 cFL,
    N17_2Chart.map_congr (g := F) hsL (by
      rintro _ ⟨x, hx, rfl⟩
      simp only [Function.comp_apply]
      rw [iL hx]),
    N17_2Chart.map_congr (g := id) hsG (by
      rintro _ ⟨x, hx, rfl⟩
      show (F ∘ L) (InverseOn (F ∘ L) _ ((F ∘ L) x)) = _
      rw [iG hx]
      rfl), N1_1.map_id] at h1
  exact h1

end Det

end IGBlueprint.Lib.N13_2Fin
