import IGBlueprint.Lib.N15_5FinRay
import IGBlueprint.Lib.N15_4FinTail
import IGBlueprint.Lib.N15_4FinNear
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N5_4Fin

/-!
# Node 15.5: a chord with a low right weight has infinitely many contacts in a compact interval

* `Crowd c`: distinct real points of `(1,2)` on the trace, as close to one another as desired; this
  event is measurable, and it makes the set of real points of `[1,2]` on the trace infinite;
* **`crowd_pos`**: for `0 < k < 4` and `-2 < q < avoid k` the chord of the word `(l;q)` has this
  property with positive probability. Stop it at the first visit of `[5/4,7/4]`, which has positive
  probability by node 5.4. The remaining path is the image of a chord whose opening right weight is
  `q` (`cum_right`), so it has right contacts at arbitrarily small times by node 6.2, and the chart
  carries them to real points just beyond the stopping point (`chart_right`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- Two disjoint small rational intervals inside `(1,2)`, both visited. -/
def Crowd (c : Curve) : Prop :=
  ∀ n : ℕ, ∃ p q p' q' : ℚ, (1 : ℝ) < p ∧ (q : ℝ) < p' ∧ (q' : ℝ) < 2 ∧
    (q' : ℝ) - p < 1 / ((n : ℝ) + 1) ∧ ¬Disjoint c.trace (realPt '' Icc (p : ℝ) q) ∧
      ¬Disjoint c.trace (realPt '' Icc (p' : ℝ) q')

theorem measurableSet_crowd : MeasurableSet {c : Curve | Crowd c} := by
  have hm : ∀ p q : ℚ, MeasurableSet {c : Curve | ¬Disjoint c.trace (realPt '' Icc (p : ℝ) q)} :=
    fun p q => (N6_3Fin.measurableSet_miss (isClosed_realPt isCompact_Icc)).compl
  have e : {c : Curve | Crowd c} = ⋂ n : ℕ, ⋃ p : ℚ, ⋃ q : ℚ, ⋃ p' : ℚ, ⋃ q' : ℚ,
      ({_c : Curve | (1 : ℝ) < p ∧ (q : ℝ) < p' ∧ (q' : ℝ) < 2 ∧
        (q' : ℝ) - p < 1 / ((n : ℝ) + 1)} ∩
      ({c : Curve | ¬Disjoint c.trace (realPt '' Icc (p : ℝ) q)} ∩
        {c : Curve | ¬Disjoint c.trace (realPt '' Icc (p' : ℝ) q')})) := by
    ext c
    simp only [Crowd, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, and_assoc]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun p' => MeasurableSet.iUnion fun q' =>
      (MeasurableSet.const _).inter ((hm p q).inter (hm p' q'))

theorem Crowd.mono {c d : Curve} (h : Crowd c) (hcd : c.trace ⊆ d.trace) : Crowd d := by
  intro n
  obtain ⟨p, q, p', q', h1, h2, h3, h4, h5, h6⟩ := h n
  exact ⟨p, q, p', q', h1, h2, h3, h4, fun h => h5 (h.mono_left hcd), fun h => h6 (h.mono_left hcd)⟩

/-- Real points of the trace just beyond a point of `(1,2)` make a crowd. -/
theorem crowd_of_right {c : Curve} {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2)
    (h : ∀ y₀ > x, ∃ y ∈ Ioo x y₀, realPt y ∈ c.trace) : Crowd c := by
  intro n
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨y, hy, hyc⟩ := h (min 2 (x + 1 / ((n : ℝ) + 1))) (lt_min hx.2 (by linarith))
  obtain ⟨z, hz, hzc⟩ := h y hy.1
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hz.1
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hz.2
  obtain ⟨p', hp1, hp1'⟩ := exists_rat_btwn hq'
  obtain ⟨q', hq1, hq1'⟩ := exists_rat_btwn hy.2
  have h1 := hq1'.trans_le (min_le_left _ _)
  have h2 := hq1'.trans_le (min_le_right _ _)
  exact ⟨p, q, p', q', hx.1.trans hp, hp1, h1, by linarith,
    not_disjoint_iff.2 ⟨_, hzc, mem_image_of_mem _ ⟨hp'.le, hq.le⟩⟩,
    not_disjoint_iff.2 ⟨_, hyc, mem_image_of_mem _ ⟨hp1'.le, hq1.le⟩⟩⟩

theorem realPt_injective : Function.Injective realPt := fun _ _ h =>
  Complex.ofReal_injective (OnePoint.coe_injective h)

/-- A crowd is infinite. -/
theorem Crowd.infinite {c : Curve} (h : Crowd c) :
    {x : ℝ | x ∈ Icc (1 : ℝ) 2 ∧ realPt x ∈ c.trace}.Infinite := by
  intro hf
  set S := {x : ℝ | x ∈ Icc (1 : ℝ) 2 ∧ realPt x ∈ c.trace} with hS
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, x < y → δ ≤ y - x := by
    have hP : ((S ×ˢ S) ∩ {p : ℝ × ℝ | p.1 < p.2}).Finite := (hf.prod hf).subset inter_subset_left
    rcases ((S ×ˢ S) ∩ {p : ℝ × ℝ | p.1 < p.2}).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
      have h1 : (x, y) ∈ (S ×ˢ S) ∩ {p : ℝ × ℝ | p.1 < p.2} := ⟨⟨hx, hy⟩, hxy⟩
      rw [he] at h1
      exact absurd h1 (notMem_empty _)
    · obtain ⟨p, hp, hmin⟩ := hP.exists_minimalFor (fun p : ℝ × ℝ => p.2 - p.1) _ hne
      refine ⟨p.2 - p.1, sub_pos.2 hp.2, fun x hx y hy hxy => ?_⟩
      by_contra hn
      exact hn (hmin (j := (x, y)) ⟨⟨hx, hy⟩, hxy⟩ (not_le.1 hn).le)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨p, q, p', q', h1, h2, h3, h4, h5, h6⟩ := h n
  obtain ⟨_, ha, x, hx, rfl⟩ := not_disjoint_iff.1 h5
  obtain ⟨_, hb, y, hy, rfl⟩ := not_disjoint_iff.1 h6
  have hxy : x < y := hx.2.trans_lt (h2.trans_le hy.1)
  have := hsep x ⟨⟨h1.le.trans hx.1, by linarith [hy.2]⟩, ha⟩ y
    ⟨⟨by linarith [hx.1], hy.2.trans h3.le⟩, hb⟩ hxy
  linarith [hx.1, hy.2]

theorem adjacent_marks (l q : ℝ) : (Word.adjacent l q).marks ⊆ {0} := by
  rintro x (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rfl
  · change Fin 1 at i
    rw [Subsingleton.elim i 0]
    rfl
  · change Fin 1 at i
    rw [Subsingleton.elim i 0]
    rfl

/-- The chord of `(l;q)` visits `(5/4,7/4)` with positive probability. -/
theorem visit_pos {k l q : ℝ} (hk : flowing k) (hl : -2 < l) (hq : -2 < q) (hqa : q < avoid k) :
    0 < adjLaw k l q {c | ∃ t ∈ Ioc (0 : ℝ) 1, c.run t ∈ realPt '' Ioo (5 / 4 : ℝ) (7 / 4)} := by
  have hw := N7_1.legal_adj hl hq
  obtain ⟨a, ha, ha0, ha1, -⟩ := exists_thin_cut (ζ := 3 / 2) (ε := 1) (by norm_num) one_pos
  have hread : OpenReading (Word.adjacent l q) .right (Ioo (5 / 4 : ℝ) (7 / 4)) q := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by norm_num), fun x hx => ?_, fun x _ => ?_⟩
    · show 0 < (1 : ℝ) * x
      linarith [hx.1]
    · exact N3_2.cum_adjacent_side l q .right (abs_nonneg x)
  obtain ⟨B, -, hB, hpos⟩ := N5_4Fin.n5_4 k _ hk (N5_2.ready_of_legal hw) .right _ q hread
    (disjoint_left.2 fun x hx hm => by
      have := adjacent_marks l q hm
      rw [mem_singleton_iff] at this
      linarith [hx.1]) ⟨by unfold crit; linarith [hk.2], hqa⟩ a ha ha0
    ⟨3 / 2, by norm_num, ha1.symm⟩ univ univ isOpen_univ (subset_univ _) univ_mem
  refine hpos.trans_le (measure_mono fun c hc => ?_)
  obtain ⟨t, ht, h, -⟩ := hB hc
  exact ⟨t, ht, h⟩

/-- The first visit of a compact set of positive reals by a good stage. -/
theorem first_visit {J : Set ℝ} (hJ : IsCompact J) (hJ0 : ∀ x ∈ J, 0 < x) {a : Stage}
    (ha : a ∈ GoodSt) (hc0 : c0 ∉ (setStop (realPt '' J)).hits)
    (hp : a.path ∈ (setStop (realPt '' J)).live) :
    ∃ x ∈ J, 0 < (hitE (setStop (realPt '' J)) a).toNNReal ∧
      a.η (hitE (setStop (realPt '' J)) a).toNNReal = (x : ℂ) ∧
      ∀ s < (hitE (setStop (realPt '' J)) a).toNNReal, a.η s ≠ (x : ℂ) := by
  have hK := isClosed_realPt hJ
  set S := setStop (realPt '' J) with hS
  have hSv : S.Valid := setStop_valid hK
  have hfin := (hitE_lt_top hSv ha hp).ne
  have hpos : 0 < (hitE S a).toNNReal := ENNReal.toNNReal_pos (hitE_ne_zero hSv hc0 ha) hfin
  have h1 := finish_cut hK hp.1
  rw [← hS, ← segment_hitE hSv ha hp, N6_4Fin.finish_segment ha hpos] at h1
  obtain ⟨x, hx, hxe⟩ := h1
  have hxe' : a.η (hitE S a).toNNReal = (x : ℂ) := (OnePoint.coe_injective hxe).symm
  refine ⟨x, hx, hpos, hxe', fun s hs he => ?_⟩
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, ha.1.1.1] at he
    exact (hJ0 x hx).ne (Complex.ofReal_injective (by rw [Complex.ofReal_zero]; exact he))
  have hh : a.segment s ∈ S.hits := by
    have e := N6_4Fin.finish_segment ha hs0
    refine ⟨1, ?_⟩
    have e1 : (a.segment s).rep 1 = (a.segment s).finish := (N17_2Chart.run_coe _ 1).symm
    rw [e1, e, he]
    exact mem_image_of_mem _ hx
  have := (hitE_le_iff hSv ha s).2 hh
  rw [← ENNReal.coe_toNNReal hfin] at this
  exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hs)

/-- The image of the remaining chord has a crowd. -/
theorem crowd_image {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hq : w.cum .right 0 < avoid k) {f : SphereMap} (hf : ContinuousOn f (closure half)) {x : ℝ}
    (hx : x ∈ Ioo (1 : ℝ) 2)
    (hr : ∀ y₀ > x, ∃ s₁ > 0, ∀ s ∈ Ioo (0 : ℝ) s₁, ∃ y ∈ Ioo x y₀, f (realPt s) = realPt y) :
    ∀ᵐ d ∂chordal k w, Crowd (d.map f) := by
  have hrd := N5_2.ready_of_legal hw
  filter_upwards [N4_5I.C3a k w hk hrd hw, N6_2Germ.n6_2_full k w .right hk hrd hq] with d hd hc
  refine crowd_of_right hx fun y₀ hy₀ => ?_
  obtain ⟨s₁, hs₁, h⟩ := hr y₀ hy₀
  have hcont : ContinuousWithinAt d.run I 0 := N5_2Fin.continuousOn_run d 0 ⟨le_rfl, zero_le_one⟩
  have hnb : pt '' Metric.ball (0 : ℂ) s₁ ∈ 𝓝 (d.run 0) := by
    rw [hd.2.1]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self hs₁, rfl⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (hcont hnb)
  obtain ⟨t, ht, s, hs, hst⟩ := hc ε hε
  have htI : t ∈ I := ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩
  have hs0 : 0 < s := by simpa [Side.ray, Side.sign] using hs
  obtain ⟨z, hz, hze⟩ := hεs ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_right _ _), htI⟩
  have hzs : z = (s : ℂ) := OnePoint.coe_injective (hze.trans hst.symm)
  have hs1 : s < s₁ := by
    rw [hzs, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at hz
    exact hz
  obtain ⟨y, hy, hye⟩ := h s ⟨hs0, hs1⟩
  refine ⟨y, hy, ?_⟩
  rw [N19_2.trace_map_eq hd.2.2.2.1 hf, ← hye, hst]
  exact mem_image_of_mem _ ⟨t, htI, rfl⟩

/-- **A chord with a low right weight has a crowd of right contacts with positive probability.** -/
theorem crowd_pos {k l q : ℝ} (hk : flowing k) (hl : -2 < l) (hq : -2 < q) (hqa : q < avoid k) :
    0 < adjLaw k l q {c | Crowd c} := by
  have hk0 := hk.1
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  set w := Word.adjacent l q with hwdef
  have hw : w.legal := N7_1.legal_adj hl hq
  set J : Set ℝ := Icc (5 / 4) (7 / 4) with hJdef
  have hJ : IsCompact J := isCompact_Icc
  have hJ0 : ∀ x ∈ J, 0 < x := fun x hx => by linarith [hx.1]
  set K := realPt '' J with hKdef
  have hK : IsClosed K := isClosed_realPt hJ
  set S := setStop K with hSdef
  have hS : S.Valid := setStop_valid hK
  have h0K : pt 0 ∉ K := by
    rintro ⟨x, hx, he⟩
    have e : (x : ℂ) = 0 := OnePoint.coe_injective he
    rw [Complex.ofReal_eq_zero] at e
    exact (hJ0 x hx).ne' e
  have hc0 : c0 ∉ S.hits := by
    rintro ⟨t, ht⟩
    have : c0.rep t = pt 0 := by
      have hr := (N17_2Chart.run_coe c0 t).symm
      have hm : c0.run t ∈ c0.trace := mem_image_of_mem _ t.2
      have htr : c0.trace = (fun _ : ℝ => pt 0) '' I := N5_2.trace_ofFun continuousOn_const
      rw [htr] at hm
      obtain ⟨_, _, he⟩ := hm
      rw [hr, ← he]
    rw [this] at ht
    exact h0K ht
  have hfine := N6_4Fin.ae_fine hk0 hw
  have hgood : ∀ᵐ a ∂stageLaw k w, a ∈ GoodSt := hfine.mono fun a h => h.good
  have hL : -2 < ∑ i, min (w.ρL i) 0 := by
    show -2 < ∑ i : Fin 1, min (w.ρL i) 0
    rw [Fin.sum_univ_one]
    exact lt_min hl (by norm_num)
  have hR : -2 < ∑ i, min (w.ρR i) 0 := by
    show -2 < ∑ i : Fin 1, min (w.ρR i) 0
    rw [Fin.sum_univ_one]
    exact lt_min hq (by norm_num)
  have hlegal := ae_legal_all hk0 hw (hgood.mono fun a ha => ha.2.1)
    (hgood.mono fun a ha => ha.2.2.1)
  obtain ⟨κ, ⟨hF', -, -, -, hrect⟩, hκ⟩ := restart_live hk0 hw.1 hS hgood hc0
    (Λ := fun y => chordal k (segWord w y))
    (by
      filter_upwards [hgood, ae_wordM hk0 hw.1 hL hR] with a ha hm hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
      show chordal k (a.reword w (hitE S a).toNNReal) = chordal k (segWord w (S.cut a.path))
      rw [reword_eq_segWord w ha hm hpos, segment_hitE hS ha hp])
    (R := fun _ f ν' => ∀ᵐ d ∂ν', Crowd (d.map f))
    (by
      filter_upwards [hfine, ae_wordM hk0 hw.1 hL hR, hlegal] with a hfa hm hla hp
      have ha := hfa.good
      obtain ⟨x, hx, hpos, hxe, hfirst⟩ := first_visit hJ hJ0 ha hc0 hp
      have hseg := segment_hitE hS ha hp
      obtain ⟨U, -, hch⟩ := segChart_chord ha hpos
      rw [← hseg, ← reword_eq_segWord w ha hm hpos]
      refine crowd_image hko (hla _) ?_ hch.1.2 (x := x)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
        fun y₀ hy₀ => chart_right ha hpos (hJ0 x hx) hxe hfirst hy₀
      rw [cum_right hfa hpos (hJ0 x hx) hxe hfirst]
      exact hqa)
  set μ := chordal k w with hμ
  have hG := N4_5I.C3a k w hko (N5_2.ready_of_legal hw) hw
  -- the remaining path has a crowd
  have h1 : (μ.restrict S.live) {c | S.cut c ∈ univ ∧ S.tail c ∈ {c | Crowd c}ᶜ} = 0 := by
    rw [hrect _ _ .univ measurableSet_crowd.compl, preimage_univ, Measure.restrict_univ]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_of_ae_map hF' hκ] with c hc
    obtain ⟨U, f, ν', -, -, h1, h2, h3⟩ := hc
    rw [← h3]
    exact ae_iff.1 ((ae_map_iff h2 measurableSet_crowd).2 h1)
  rw [Measure.restrict_apply' (measurableSet_live hS)] at h1
  -- the visit
  have h2 : 0 < μ {c | ∃ t ∈ Ioc (0 : ℝ) 1, c.run t ∈ realPt '' Ioo (5 / 4 : ℝ) (7 / 4)} :=
    visit_pos hk hl hq hqa
  by_contra hn
  have hn' : μ {c | Crowd c} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hn)
  refine h2.ne' (measure_mono_null (fun c hc => ?_)
    (measure_union_null (measure_union_null h1 hn') hG))
  by_cases hgc : N4_5I.Good c
  swap
  · exact Or.inr hgc
  left
  obtain ⟨t, ht, htJ⟩ := hc
  have hhit : c ∈ S.hits := ⟨⟨t, ht.1.le, ht.2⟩, by
    rw [← N17_2Chart.run_coe]
    exact image_mono Ioo_subset_Icc_self htJ⟩
  have hlive : c ∈ S.live := by
    refine ⟨hhit, fun he => ?_⟩
    have := finish_cut hK hhit
    rw [← hSdef, he, show c.finish = pole from hgc.2.2.1] at this
    exact pole_notMem_realPt J this
  by_cases hcr : Crowd (S.tail c)
  · right
    have hTI := ft_mem K c
    have hLc : 0 < Lc c := Lc_pos_of_ne (by
      show c.run 0 ≠ c.run 1
      rw [hgc.2.1, hgc.2.2.1]
      exact OnePoint.coe_ne_infty _)
    refine hcr.mono ?_
    show (c.after (c.part 0 (c.firstTime K))).trace ⊆ c.trace
    rw [N1_1.after_part c hTI hLc, N15_1.trace_part c hTI.1 hTI.2 le_rfl]
    exact image_mono (Icc_subset_Icc_left hTI.1)
  · exact Or.inl ⟨⟨mem_univ _, hcr⟩, hlive⟩

end IGBlueprint.Lib.N15_5Fin
