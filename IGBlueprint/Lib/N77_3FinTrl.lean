import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N14_1LiftAgreement

/-!
# Node 77.3: one path read in two charts

`cover`: a piece of a path in the image of an inclusion `L`, before the far part of the line, lies in one flared nest.
`trail`: if two paths have the same segments in all flared nests of the inclusions `L` and `G`, then the first path up to
its first visit of a closed set `D`, which contains the far part, and the second path up to its first visit of the matching
set `D'` are the images of one curve `ξ`. The paths may end on the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N4_6ReceiverIndex

variable {L G : SphereMap} {a q j j' : ℝ} {c₀ c : Curve} {D D' : Set Sph}

/-- The closed half-plane without the missing interval. -/
def Off (a q : ℝ) : Set Sph := closure half \ realPt '' Icc a q

theorem off_sub {a q : ℝ} : Off a q ⊆ closure half := sdiff_subset

/-- **One nest contains a piece of a path.** -/
theorem cover (IL : Incl L a q) (hj : realPt j ∉ L '' closure half) {t : ℝ} (ht : t ∈ unitInterval)
    (hE : ∀ u ∈ Icc 0 t, c₀.run u ∈ L '' Off a q) (hfar : ∀ u ∈ Icc 0 t, c₀.run u ∉ far j) :
    ∃ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a ∧
      ∀ u ∈ Icc 0 t, c₀.run u ∉ L '' (nest i).inner.edge.trace := by
  set K' : Set Sph := closure half ∩ L ⁻¹' (c₀.run '' Icc 0 t) with hK'
  have hrun : IsCompact (c₀.run '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run c₀).mono (Icc_subset_Icc_right ht.2))
  have hK'c : IsCompact K' :=
    (IL.cont.preimage_isClosed_of_isClosed isClosed_closure hrun.isClosed).isCompact
  have hpole : pole ∉ K' := by
    rintro ⟨-, u, hu, h⟩
    exact hfar u hu (by rw [h, IL.top]; exact pole_far j)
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
    (fun z hz => im_of_closure (hKpt z hz).1) (l := -(max M 0 + 1)) (r := a) (by linarith) IL.apos
    (fun z hz hz0 => by
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
      have h1 : realPt z.re ∈ K' := by
        have := hKpt z hz
        rwa [hzr] at this
      constructor
      · have h2 := (Complex.abs_re_le_norm z).trans (hM z hz)
        have h3 := neg_le_of_abs_le h2
        linarith [le_max_left M 0]
      · obtain ⟨h1h, u, hu, h2⟩ := h1
        obtain ⟨y, hy, h3⟩ := hE u hu
        have h4 : realPt z.re = y := IL.inj h1h hy.1 (h2.symm.trans h3.symm)
        have h5 : z.re ∉ Icc a q := fun h => hy.2 ⟨_, h, h4⟩
        by_contra h6
        have h7 : q < z.re := by
          by_contra h7
          exact h5 ⟨not_lt.1 h6, not_lt.1 h7⟩
        refine hfar u hu ?_
        rw [h2, rl_spec IL h5]
        exact real_far.2 (rl_gt IL hj h7).le)
  have hN : (nest i).valid := nest_valid i
  refine ⟨i, hi.trans fun _ h => h.2, ?_⟩
  rintro u hu ⟨e, he, h⟩
  have heK : e ∈ K' := ⟨edge_half hN he, u, hu, h.symm⟩
  have h1 := (hcov (value e) ⟨e, heK, rfl⟩).2
  rw [N4_5.pt_value' fun h => hpole (h ▸ heK)] at h1
  exact h1 he

/-- The trace of a segment. -/
theorem seg_trace (IL : Incl L a q) {i : FlaredIndex} (hflat : (nest i).outer.flat ⊆ Iio a)
    (h0 : c₀.start = pt 0) (hc : c₀.trace ⊆ closure half) :
    (c₀.through (L '' (nest i).inner.edge.trace)).trace = L '' (seg (nest i) L c₀).trace ∧
      (seg (nest i) L c₀).trace ⊆ closure half ∧
      L (seg (nest i) L c₀).finish = (c₀.through (L '' (nest i).inner.edge.trace)).finish ∧
      (seg (nest i) L c₀).finish ∈ closure half := by
  have hN : (nest i).valid := nest_valid i
  obtain ⟨AL, hAL⟩ := incl_lift IL
  have hready : Word.bare.ready := N5_2.ready_of_legal ⟨⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩, fun s r _ => by
      rw [cum_cl]; cases s <;> simp [cl, Word.bare, Word.atSide, Side.select]⟩
  have hLv := launch_valid IL hN hflat hready hAL
  have hio := N4_1.closure_inner_subset hN
  have hoh := closure_mono (outer_half hN)
  have hsL := N4_1.segment_trace_subset hN hLv h0 hc
  have hcp := N4_1.isCompact_F hN hLv
  have hci := N4_1.continuousOn_inverseOn hN hLv
  set b := c₀.through (L '' (nest i).inner.edge.trace) with hb
  have hinv : ∀ y ∈ b.trace, InverseOn L (closure (onSphere (nest i).outer.inside)) y ∈ closure half ∧
      L (InverseOn L (closure (onSphere (nest i).outer.inside)) y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsL hy
    rw [inverseOn_eq (IL.inj.mono hoh) (hio hx)]
    exact ⟨hoh (hio hx), rfl⟩
  have e1 : (seg (nest i) L c₀).trace = InverseOn L (closure (onSphere (nest i).outer.inside)) '' b.trace :=
    trace_map_on hcp hsL hci
  have e2 : (seg (nest i) L c₀).finish = InverseOn L (closure (onSphere (nest i).outer.inside)) b.finish := by
    show (b.map _).finish = _
    rw [N17_2Chart.map_eq hcp hsL hci, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
    exact congrArg _ (N17_2Chart.run_coe b 1).symm
  have hfb : b.finish ∈ b.trace := N9_8.run_mem_trace b 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, image_image]
    ext y
    constructor
    · exact fun hy => ⟨y, hy, (hinv y hy).2⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [(hinv x hx).2]
      exact hx
  · rw [e1]
    rintro _ ⟨y, hy, rfl⟩
    exact (hinv y hy).1
  · rw [e2]; exact (hinv _ hfb).2
  · rw [e2]; exact (hinv _ hfb).1

/-- The points of the first path before the far part are points of the second path. -/
theorem trail_point (IL : Incl L a q) (IG : Incl G a q) (hj : realPt j ∉ L '' closure half)
    (h0 : c₀.start = pt 0) (hc0 : c₀.trace ⊆ closure half) (h0' : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a → seg (nest i) L c₀ = seg (nest i) G c)
    {t : ℝ} (ht : t ∈ unitInterval) (hE : ∀ u ∈ Icc 0 t, c₀.run u ∈ L '' Off a q)
    (hfar : ∀ u ∈ Icc 0 t, c₀.run u ∉ far j) {x : Sph} (hx : x ∈ closure half) (hxt : L x = c₀.run t) :
    G x ∈ c.trace :=
  follow_point IL IG hj h0 hc0 h0' hc hseg ht hE hfar hx ⟨t, ⟨ht.1, le_rfl⟩, hxt.symm⟩

/-- A path which never reaches the far part covers the whole second path. -/
theorem trail_all (IL : Incl L a q) (IG : Incl G a q) (hj : realPt j ∉ L '' closure half)
    (h0 : c₀.start = pt 0) (hc0 : c₀.trace ⊆ closure half) (h0' : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a → seg (nest i) L c₀ = seg (nest i) G c)
    (hE : c₀.trace ⊆ L '' Off a q) (hfar : Disjoint c₀.trace (far j)) :
    ∀ y ∈ c.trace, ∃ x ∈ closure half, L x ∈ c₀.trace ∧ G x = y := by
  have hrt : ∀ u ∈ Icc (0 : ℝ) 1, c₀.run u ∈ c₀.trace := fun u hu => ⟨u, hu, rfl⟩
  obtain ⟨i, hi, hn⟩ := cover IL hj (t := 1) ⟨zero_le_one, le_rfl⟩ (fun u hu => hE (hrt u hu))
    fun u hu => disjoint_left.1 hfar (hrt u hu)
  obtain ⟨a1, a2, a3, a4⟩ := seg_trace IL hi h0 hc0
  obtain ⟨b1, b2, b3, b4⟩ := seg_trace IG hi h0' hc
  have hoh := closure_mono (outer_half (nest_valid i))
  have hedge := edge_half (nest_valid i)
  have e1 : c₀.through (L '' (nest i).inner.edge.trace) = c₀ := N6_3Fin.through_miss (by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hn u hu)
  rw [e1] at a1 a3
  have e2 : c.through (G '' (nest i).inner.edge.trace) = c := by
    by_contra hne
    have hd : ¬ Disjoint c.trace (G '' (nest i).inner.edge.trace) := fun h => hne (N6_3Fin.through_miss h)
    have hcl : IsClosed (G '' (nest i).inner.edge.trace) :=
      ((N4_1.isCompact_trace _).image_of_continuousOn (IG.cont.mono hedge)).isClosed
    have h1 := N4_6ClosedHit.first_hits hcl hd
    have h2 : (c.through (G '' (nest i).inner.edge.trace)).finish ∈ G '' (nest i).inner.edge.trace := by
      show (c.part 0 _).finish ∈ _
      rwa [N1_1J.part_finish]
    rw [← b3, ← hseg i hi] at h2
    obtain ⟨e, he, h3⟩ := h2
    have h4 := IG.inj (hedge he) a4 h3
    refine hn 1 ⟨zero_le_one, le_rfl⟩ ⟨e, he, ?_⟩
    rw [h4, a3]; rfl
  rw [e2] at b1
  intro y hy
  rw [b1, ← hseg i hi] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x, a2 hx, ?_, rfl⟩
  rw [a1]; exact ⟨x, hx, rfl⟩

theorem inv_cont (IL : Incl L a q) : ContinuousOn (InverseOn L (closure half)) (L '' closure half) :=
  N14_1.continuousOn_inverseOn cpt_half IL.cont IL.inj

/-- What `trail` says about the two paths. -/
structure Trail (L G : SphereMap) (a q : ℝ) (D D' : Set Sph) (c₀ c ξ : Curve) : Prop where
  sub : ξ.trace ⊆ Off a q
  simple : ξ.Simple
  start : ξ.start = pt 0
  one : ξ.map L = c₀.through D
  two : ξ.map G = c.through D'
  far : ∀ u ∈ Ico (0 : ℝ) 1, L (ξ.run u) ∉ D
  whole : Disjoint c₀.trace D → c₀.through D = c₀ ∧ c.through D' = c ∧ Disjoint c.trace D'

/-- **The two paths are the images of one curve up to the first visit.** -/
theorem trail (IL : Incl L a q) (IG : Incl G a q) (hj : realPt j ∉ L '' closure half)
    (hs₀ : c₀.Simple) (hs : c.Simple) (h0 : c₀.start = pt 0) (hc0 : c₀.trace ⊆ closure half)
    (h0' : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a → seg (nest i) L c₀ = seg (nest i) G c)
    (hD : IsClosed D) (hfD : far j ⊆ D) (hD0 : pt 0 ∉ D) (hD' : IsClosed D')
    (hDD : ∀ x ∈ Off a q, L x ∈ D ↔ G x ∈ D') (hE : (c₀.through D).trace ⊆ L '' Off a q) :
    ∃ ξ : Curve, Trail L G a q D D' c₀ c ξ := by
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  set T := c₀.firstTime D with hT
  have hT0 : 0 ≤ T := N2_9.firstTime_nonneg _ _
  have hT1 : T ≤ 1 := N2_9.firstTime_le_one _ _
  have hbefore : ∀ u ∈ Ico 0 T, c₀.run u ∉ D := fun u hu h =>
    absurd (N15_3G1Cut.firstTime_le ⟨hu.1, hu.2.le.trans hT1⟩ h) (not_le.2 hu.2)
  have hTpos : 0 < T := by
    refine lt_of_le_of_ne hT0 fun h => ?_
    by_cases hd : Disjoint c₀.trace D
    · rw [hT, N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace c₀ u) hu] at h
      exact zero_ne_one h
    · have h2 := N4_6ClosedHit.first_hits hD hd
      rw [← hT, ← h] at h2
      exact hD0 (h0 ▸ h2)
  have htr : (c₀.through D).trace = c₀.run '' Icc 0 T := N6_3Fin.trace_through _ _
  have hth : (c₀.through D).trace ⊆ closure half := by
    rw [htr]; rintro _ ⟨u, hu, rfl⟩; exact hc0 ⟨u, ⟨hu.1, hu.2.trans hT1⟩, rfl⟩
  have hsp : (c₀.through D).Simple := N4_5B.simple_part hs₀ le_rfl hTpos hT1
  -- the common curve
  have hI : ∀ x ∈ Off a q, InverseOn L (closure half) (L x) = x := fun x hx => inverseOn_eq IL.inj hx.1
  have hK : IsCompact (L '' closure half) := cpt_half.image_of_continuousOn IL.cont
  have hsK : (c₀.through D).trace ⊆ L '' closure half := hE.trans (image_mono off_sub)
  have hinj : InjOn (InverseOn L (closure half)) (L '' closure half) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [inverseOn_eq IL.inj hx, inverseOn_eq IL.inj hy] at h
    rw [h]
  have htm : ∀ {b : Curve}, b.trace ⊆ L '' closure half → (b.map (InverseOn L (closure half))).trace =
      InverseOn L (closure half) '' b.trace := fun hb => trace_map_on hK hb (inv_cont IL)
  set ξ := (c₀.through D).map (InverseOn L (closure half)) with hξ
  have hξt : ξ.trace = InverseOn L (closure half) '' (c₀.through D).trace := htm hsK
  have hξsub : ξ.trace ⊆ Off a q := by
    rw [hξt]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hE hy
    rwa [hI x hx]
  have hξh := hξsub.trans off_sub
  have hξL : ξ.map L = c₀.through D := by
    rw [hξ, N17_2Chart.map_map hK cpt_half hsK (inv_cont IL) (by
      rintro _ ⟨x, hx, rfl⟩; rwa [inverseOn_eq IL.inj hx]) IL.cont]
    refine (N17_2Chart.map_congr (g := id) hsK ?_).trans (N1_1.map_id _)
    rintro _ ⟨x, hx, rfl⟩
    show L (InverseOn L (closure half) (L x)) = L x
    rw [inverseOn_eq IL.inj hx]
  have hξs : ξ.Simple := by
    rw [hξ, N17_2Chart.map_eq hK hsK (inv_cont IL)]
    refine N4_5B.simple_ofRaw fun u v h => ?_
    exact N7_1C.injective_rep hsp (hinj (hsK (N17_2Chart.rep_mem_trace _ u)) (hsK (N17_2Chart.rep_mem_trace _ v)) h)
  have hξst : L ξ.start = c₀.run 0 := by
    rw [← start_map_on hξh IL.cont, hξL]
    show (c₀.part 0 T).start = _
    rw [N1_1J.part_start]
  have hξfi : L ξ.finish = c₀.run T := by
    rw [← finish_map_on hξh IL.cont, hξL]
    show (c₀.part 0 T).finish = _
    rw [N1_1J.part_finish]
  have hξ0 : ξ.start = pt 0 :=
    IL.inj (hξh (N9_8.run_mem_trace ξ 0)) N17_2Chart.pt_zero_mem (hξst.trans (by rw [IL.zero]; exact h0))
  have hcomp : ContinuousOn (fun u => G (ξ.run u)) unitInterval :=
    IG.cont.comp (N1_2.continuousOn_run ξ) fun u _ => hξh (N9_8.run_mem_trace ξ u)
  have hpar : ∀ s ∈ Ico (0 : ℝ) 1, ∃ u ∈ Ico 0 T, L (ξ.run s) = c₀.run u := by
    intro s hs
    have h1 : L (ξ.run s) ∈ (c₀.through D).trace := by
      rw [← hξL, trace_map_on cpt_half hξh IL.cont]; exact ⟨_, N9_8.run_mem_trace ξ s, rfl⟩
    rw [htr] at h1
    obtain ⟨u, hu, e⟩ := h1
    refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h2 => ?_⟩, e.symm⟩
    rw [h2, ← hξfi] at e
    exact hs.2.ne' (hξs h1I ⟨hs.1, hs.2.le⟩ (IL.inj (hξh (N9_8.run_mem_trace ξ 1)) (hξh (N9_8.run_mem_trace ξ s)) e))
  have hfarξ : ∀ u ∈ Ico (0 : ℝ) 1, L (ξ.run u) ∉ D := fun s hs => by
    obtain ⟨u, hu, e⟩ := hpar s hs
    rw [e]; exact hbefore u hu
  have hGo : ∀ s ∈ Ico (0 : ℝ) 1, G (ξ.run s) ∈ c.trace := by
    intro s hs
    obtain ⟨u, hu, e⟩ := hpar s hs
    refine trail_point IL IG hj h0 hc0 h0' hc hseg (t := u) ⟨hu.1, hu.2.le.trans hT1⟩ (fun v hv => ?_)
      (fun v hv h => hbefore v ⟨hv.1, hv.2.trans_lt hu.2⟩ (hfD h)) (hξh (N9_8.run_mem_trace ξ s)) e
    exact hE (htr ▸ ⟨v, ⟨hv.1, hv.2.trans hu.2.le⟩, rfl⟩)
  have hG1 : G (ξ.run 1) ∈ c.trace := by
    have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact h1I
    have h2 : ContinuousWithinAt (fun u => G (ξ.run u)) (Ico (0 : ℝ) 1) 1 :=
      (hcomp 1 h1I).mono Ico_subset_Icc_self
    have h3 : (fun u => G (ξ.run u)) '' Ico (0 : ℝ) 1 ⊆ c.trace := image_subset_iff.2 hGo
    exact closure_minimal h3 (N4_1.isCompact_trace c).isClosed (h2.mem_closure_image h1)
  set z := ξ.map G with hz
  have hzs : z.Simple := simple_map_on hξs hξh IG.cont IG.inj
  have hztr : z.trace = G '' ξ.trace := trace_map_on cpt_half hξh IG.cont
  have hzst : z.start = pt 0 := by rw [hz, start_map_on hξh IG.cont, hξ0, IG.zero]
  have hzfi : z.finish = G (ξ.run 1) := finish_map_on hξh IG.cont
  have hsub : z.trace ⊆ c.trace := by
    rw [hztr]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rcases hs.2.lt_or_eq with h | rfl
    · exact hGo s ⟨hs.1, h⟩
    · exact hG1
  have h00 : c.firstTime {z.start} = 0 := by rw [hzst]; exact N14_1.firstTime_start h0'
  have hfin : z.finish ∈ c.trace := by rw [hzfi]; exact hG1
  obtain ⟨hτ, hτe⟩ := N17_2Step.firstTime_spec hfin
  have hbet := N3_2.between_simple hs hzs hsub
    ⟨by rw [hzst]; exact ⟨0, h0I, h0'⟩, hfin, by rw [h00]; exact hτ.1⟩
  rw [Curve.between, h00] at hbet
  set τ := c.firstTime {z.finish} with hτd
  have hτtr : z.trace = c.run '' Icc 0 τ := by rw [← hbet]; exact N15_1.trace_part c le_rfl hτ.1 hτ.2
  have hall : Disjoint c₀.trace D → c₀.through D = c₀ ∧ c.through D' = c ∧ Disjoint c.trace D' := by
    intro hd
    have e1 : c₀.through D = c₀ := N6_3Fin.through_miss hd
    have h5 := trail_all IL IG hj h0 hc0 h0' hc hseg (by rw [← e1]; exact hE) (hd.mono_right hfD)
    have h6 : Disjoint c.trace D' := by
      refine disjoint_left.2 fun y hy hyD => ?_
      obtain ⟨x, hx, hx1, rfl⟩ := h5 y hy
      obtain ⟨x', hx', e⟩ := hE (e1.symm ▸ hx1)
      rw [← IL.inj hx'.1 hx e] at hyD hx1
      exact disjoint_left.1 hd hx1 ((hDD x' hx').2 hyD)
    exact ⟨e1, N6_3Fin.through_miss h6, h6⟩
  have htwo : z = c.through D' := by
    by_cases hd : Disjoint c₀.trace D
    · obtain ⟨e1, e2, h6⟩ := hall hd
      have h5 := trail_all IL IG hj h0 hc0 h0' hc hseg (by rw [← e1]; exact hE) (hd.mono_right hfD)
      rw [e2]
      have h7 : c.run 1 ∈ z.trace := by
        obtain ⟨x, hx, hx1, e⟩ := h5 _ (N9_8.run_mem_trace c 1)
        rw [← e1, ← hξL, trace_map_on cpt_half hξh IL.cont] at hx1
        obtain ⟨x', hx', e'⟩ := hx1
        rw [hztr, ← e, ← IL.inj (hξh hx') hx e']
        exact ⟨x', hx', rfl⟩
      rw [hτtr] at h7
      obtain ⟨u, hu, e⟩ := h7
      have h8 : u = 1 := hs ⟨hu.1, hu.2.trans hτ.2⟩ h1I e
      have h9 : τ = 1 := le_antisymm hτ.2 (h8 ▸ hu.2)
      rw [← hbet, h9]
      exact StrongMarkov.part_zero_one' c
    · have h2 : c₀.run T ∈ D := N4_6ClosedHit.first_hits hD hd
      have h3 : z.finish ∈ D' := by
        rw [hzfi]
        exact (hDD _ (hξsub (N9_8.run_mem_trace ξ 1))).1 (by rw [show L (ξ.run 1) = _ from hξfi]; exact h2)
      have hnot : ∀ u ∈ Ico 0 τ, c.run u ∉ D' := by
        intro u hu hf
        have h1 : c.run u ∈ z.trace := by rw [hτtr]; exact ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
        rw [hztr] at h1
        obtain ⟨_, ⟨s, hs', rfl⟩, e⟩ := h1
        rcases hs'.2.lt_or_eq with h | rfl
        · exact hfarξ s ⟨hs'.1, h⟩ ((hDD _ (hξsub (N9_8.run_mem_trace ξ s))).2 (e ▸ hf))
        · have h4 : u = τ := hs ⟨hu.1, hu.2.le.trans hτ.2⟩ hτ (by rw [← e, hτe, hzfi])
          exact hu.2.ne h4
      have hτeq : c.firstTime D' = τ := by
        refine le_antisymm (N15_3G1Cut.firstTime_le hτ (by rw [hτe]; exact h3)) ?_
        refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
        exact le_firstTime hD' (ht.le.trans hτ.2) fun u hu => hnot u ⟨hu.1, hu.2.trans_lt ht⟩
      show z = c.part 0 (c.firstTime D')
      rw [hτeq, hbet]
  exact ⟨ξ, hξsub, hξs, hξ0, hξL, htwo, hfarξ, hall⟩

end IGBlueprint.Lib.N77_3Fin.Sup
