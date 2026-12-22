import IGBlueprint.Lib.N15_7FinChamber
import IGBlueprint.Lib.N15_7FinProb
import IGBlueprint.Lib.N14_1Meas

/-!
# Node 15.7: an arc free of incoming contacts

**`n15_7`**: the exact statement of node 15.7, without hypotheses.

By `N15_5Fin.plane_iff` the pair is the reading of two independent chords: the frontier `c` with weights
`(κ/2-2; -κ/2)`, and a chord `y` with weights `(-κ/2; κ-4)` read in the left pocket of `c`. Almost surely
`c` has contacts in `(0,1)` and in `(1,∞)` and misses `1` (`over_one`). The arc of `c` over `1` is the
image of a compact interval of positive reals, which `y` misses with positive probability (`avoid_pos`).
Then the arc is inside the frontier of one component between the two paths (`free_of_off`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N15_7Fin

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N15_5Fin
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- **The arc over `1`.** -/
theorem over_one {c : Curve} (hg : Good c) (h1 : realPt 1 ∉ c.trace) {t₁ t₂ v₁ v₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1) (e₁ : c.run t₁ = realPt v₁)
    (e₂ : c.run t₂ = realPt v₂) (hv₁ : v₁ ∈ Ioo (0 : ℝ) 1) (hv₂ : 1 < v₂) :
    overOne c ∧ t₁ ≤ (incident c 1).first ∧ (incident c 1).last ≤ t₂ := by
  have hJ : N9_8.ispec c 1 (incident c 1) := N9_8.incident_spec
    (N6_6Pocket.exists_ispec hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 h1)
  set J := incident c 1 with hJdef
  have hs : J.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hJ)
    (show 0 < Side.right.sign * 1 by show 0 < (1 : ℝ) * 1; norm_num)
  obtain ⟨p, hp, hpb, hpf, hpl, -⟩ := pocket_between hg (Ioo_subset_Icc_self ht₁)
    (Ioo_subset_Icc_self ht₂) e₁ e₂ hv₁.1 hv₁.2 hv₂ h1
  have hd : J.dom = p.dom := by
    apply SetLike.coe_injective
    exact (Set.image_injective.mpr OnePoint.coe_injective)
      (N6_6Region.region_at (N6_6Region.dom_region hJ.1) (N6_6Region.dom_region hp)
        (N6_6Region.dom_in hJ.1) (N6_6Region.dom_in hp) (N6_6Region.dom_closed hJ.1)
        (N6_6Region.dom_closed hp) h1 (N6_6Region.base_closure hJ.1 hJ.2.1)
        (N6_6Region.base_closure hp hpb))
  obtain ⟨hf, hl⟩ := N5_3Fin.times_of_dom hg hJ.1 hp hd
  rw [← hf] at hpf
  rw [← hl] at hpl
  have hfl := hJ.1.2.1
  obtain ⟨a, ha, b, hb, -, ea, eb, hbase⟩ := base_ray hg hJ.1 hs
  have hhalf : ray (1 / 2) = realPt 1 := by
    rw [ray_lt (by norm_num)]
    congr 1
    norm_num
  have hmid : (1 / 2 : ℝ) ∈ Ioo a b := by
    have h := hJ.2.1
    rw [hbase, ← hhalf] at h
    obtain ⟨u, hu, e⟩ := h
    exact ray_inj ⟨ha.1.trans hu.1.le, hu.2.le.trans hb.2⟩ (by norm_num) e ▸ hu
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun h => by
    rw [← h, ray_zero, ← show c.run 0 = pt 0 from hg.2.1] at ea
    have := hg.1 ⟨le_rfl, zero_le_one⟩ ⟨hJ.1.1, hfl.le.trans hJ.1.2.2.1⟩ ea
    linarith [ht₁.1]
  have hb1 : b < 1 := lt_of_le_of_ne hb.2 fun h => by
    rw [h, ray_one, ← show c.run 1 = pole from hg.2.2.1] at eb
    have := hg.1 ⟨zero_le_one, le_rfl⟩ ⟨hJ.1.1.trans hfl.le, hJ.1.2.2.1⟩ eb
    linarith [ht₂.2]
  have ha1 : 0 < 1 - a := by linarith [hmid.1]
  have hb2 : 0 < 1 - b := by linarith
  refine ⟨⟨hJ.1, hs, ?_, ?_⟩, hpf, hpl⟩
  · refine ⟨a / (1 - a), ⟨div_pos ha0 ha1, (div_lt_one ha1).2 (by linarith [hmid.1])⟩, ?_⟩
    rw [← ray_lt (by linarith), ea]
    exact hJ.1.2.2.2.2.1.1.2.1.symm
  · refine ⟨b / (1 - b), (one_lt_div hb2).2 (by linarith [hmid.2]), ?_⟩
    rw [← ray_lt hb1, eb]
    exact hJ.1.2.2.2.2.1.1.2.2.symm

/-! ### Two measurable events for the pair `(c, w)` -/

/-- The contacts before and beyond `1` that enclose the arc over `1` in the times `[s,t]`. -/
def Around (s t : ℝ) : Set Curve :=
  {c | ¬Disjoint (c.part s 1).trace (realPt '' Icc 0 1) ∧
    ¬Disjoint (c.part 0 t).trace (N6_4Fin.far 1)}

theorem measurableSet_around (s t : ℝ) : MeasurableSet (Around s t) := by
  have h : ∀ (a b : ℝ) {A : Set Sph}, IsClosed A →
      MeasurableSet {c : Curve | ¬Disjoint (c.part a b).trace A} := fun a b A hA =>
    ((N6_3Fin.measurableSet_miss hA).preimage
      (N17_2Step.measurable_part measurable_const measurable_const)).compl
  exact (h s 1 (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed).inter
    (h 0 t (N6_4Fin.isClosed_far 1))

/-- The arc over `1` is enclosed in a time interval on which `w` misses `c`. -/
def Event : Set (Curve × Curve) :=
  ⋃ (s : ℚ) (t : ℚ) (_ : 0 < (s : ℝ) ∧ (s : ℝ) < t ∧ (t : ℝ) < 1),
    {x | x.1 ∈ Around s t ∧ realPt 1 ∉ x.1.trace ∧ Disjoint (x.1.run '' Icc (s : ℝ) t) x.2.trace}

theorem measurableSet_event : MeasurableSet Event := by
  have hM : MeasurableSet {c : Curve | realPt 1 ∉ c.trace} := by
    convert N6_3Fin.measurableSet_miss (isClosed_singleton (x := realPt 1)) using 1
    ext c
    exact (disjoint_singleton_right).symm
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun h => ?_
  exact ((measurableSet_around s t).preimage measurable_fst).inter
    ((hM.preimage measurable_fst).inter (N14_1.measurableSet_disjoint_window h.2.1))

/-- `w` is a chord read in the left pocket of `c`. -/
def Read : Set (Curve × Curve) :=
  {x | Open .left x.1 ∧ Good (readLeft x) ∧ x.2 = join .left (x.1, readLeft x)}

theorem measurableSet_chord : MeasurableSet {c : Curve | Good c} := by
  convert N4_5I.measurableSet_good using 1
  ext c
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
    N6_6Rec.rec_of_simple h.1 h.2.1 h.2.2.1 h.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

theorem measurableSet_read : MeasurableSet Read := by
  have hO : MeasurableSet {c : Curve | Open .left c} := by
    convert measurableSet_chord.inter (measurable_off .left) using 1
    ext c
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  exact (hO.preimage measurable_fst).inter ((measurableSet_chord.preimage measurable_readLeft).inter
    (measurableSet_eq_fun measurable_snd
      ((measurable_join .left).comp (measurable_fst.prodMk measurable_readLeft))))

theorem read_mem {c y : Curve} (hc : Open .left c) (hy : Good y) :
    (c, join .left (c, y)) ∈ Read := by
  have hp : N9_8.ispec c (-1) (incident c (-1)) := hc.spec
  have hL := left_of hc hp.1 (spec_side (s := .left) hp)
  have hj : join .left (c, y) = y.map (incident c (-1)).chart := join_eq (s := .left) hp hy.2
  have hr : readLeft (c, join .left (c, y)) = y := by
    rw [hj]
    exact readLeft_eq hp (N6_4Fin.simple_map_on hy.1 hy.2.2.2 hL.cont hL.inj)
      ⟨hy.1, hy.2, (hL.trace_map hy).ge⟩
  refine ⟨hc, ?_, ?_⟩
  · rw [hr]; exact hy
  · show join .left (c, y) = join .left (c, readLeft (c, join .left (c, y)))
    rw [hr]

/-- **On the two events the arc over `1` is free.** -/
theorem free_of_event {x : Curve × Curve} (hE : x ∈ Event) (hR : x ∈ Read) :
    overOne x.1 ∧ freeArc (x.2, x.1) := by
  obtain ⟨c, w⟩ := x
  obtain ⟨hc, hy, hw⟩ := hR
  simp only [Event, mem_iUnion] at hE
  obtain ⟨s, t, ⟨hs, hst, ht⟩, ⟨hA1, hA2⟩, h1, hd⟩ := hE
  simp only at hc hw hA1 hA2 h1 hd
  have hg : Good c := ⟨hc.1, hc.2.1⟩
  have h0r : c.run 0 = pt 0 := hg.2.1
  have h1r : c.run 1 = pole := hg.2.2.1
  rw [N15_1.trace_part c hs.le (hst.trans ht).le le_rfl] at hA1
  rw [N15_1.trace_part c le_rfl (hs.trans hst).le ht.le] at hA2
  obtain ⟨_, ⟨t₁, ht₁, e₁⟩, v₁, hv₁, rfl⟩ := not_disjoint_iff.1 hA1
  obtain ⟨_, ⟨t₂, ht₂, rfl⟩, hf⟩ := not_disjoint_iff.1 hA2
  have ht₁0 : 0 < t₁ := hs.trans_le ht₁.1
  have ht₂1 : t₂ < 1 := ht₂.2.trans_lt ht
  obtain ⟨v₂, hv₂, e₂⟩ : ∃ v₂ : ℝ, 1 ≤ v₂ ∧ realPt v₂ = c.run t₂ := by
    rcases hf with h | ⟨v, hv, h⟩
    · exact absurd (hg.1 ⟨ht₂.1, ht₂1.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h1r.symm)) ht₂1.ne
    · exact ⟨v, hv, h⟩
  have ht₁1 : t₁ < 1 := lt_of_le_of_ne ht₁.2 fun h => by
    rw [h, h1r] at e₁
    exact OnePoint.coe_ne_infty _ e₁.symm
  have ht₂0 : 0 < t₂ := lt_of_le_of_ne ht₂.1 fun h => by
    rw [← h, h0r, ← show realPt 0 = pt 0 by simp [realPt]] at e₂
    linarith [N4_5D.realPt_inj e₂]
  have hv₁1 : v₁ < 1 := lt_of_le_of_ne hv₁.2 fun h => h1 (by
    rw [← h, ← e₁]; exact N9_8.run_mem_trace c t₁)
  have hv₁0 : 0 < v₁ := lt_of_le_of_ne hv₁.1 fun h => by
    rw [← h, show realPt 0 = pt 0 by simp [realPt], ← h0r] at e₁
    exact ht₁0.ne' (hg.1 ⟨ht₁0.le, ht₁1.le⟩ ⟨le_rfl, zero_le_one⟩ e₁)
  have hv₂1 : 1 < v₂ := lt_of_le_of_ne hv₂ fun h => h1 (by
    rw [h, e₂]; exact N9_8.run_mem_trace c t₂)
  obtain ⟨ho, hf1, hl1⟩ := over_one hg h1 ⟨ht₁0, ht₁1⟩ ⟨ht₂0, ht₂1⟩ e₁ e₂.symm ⟨hv₁0, hv₁1⟩ hv₂1
  refine ⟨ho, ?_⟩
  have hp : N9_8.ispec c (-1) (incident c (-1)) := hc.spec
  have hL := left_of hc hp.1 (spec_side (s := .left) hp)
  rw [join_eq (s := .left) hp hy.2] at hw
  have hJ := ho.1
  have harc : ((incident c 1).arc c).trace ⊆ c.run '' Icc (s : ℝ) t := by
    rw [Pocket.arc, N15_1.trace_part c hJ.1 hJ.2.1.le hJ.2.2.1]
    exact image_mono (Icc_subset_Icc (ht₁.1.trans hf1) (hl1.trans ht₂.2))
  rw [hw] at hd ⊢
  obtain ⟨C, hC, hCo⟩ := free_of_off hL hy hs hst.le ht hd
  exact ⟨C, hC, harc.trans hCo, hd.mono_left harc⟩

theorem free_of_swap {z : Arms} (hz : z.swap ∈ Event ∩ Read) : overOne z.2 ∧ freeArc z := by
  have h := free_of_event hz.1 hz.2
  simpa only [Prod.fst_swap, Prod.snd_swap, Prod.mk.eta] using h

/-! ### The probability -/

variable {k l r a b : ℝ}

/-- The event has positive probability for the independent reading. -/
theorem event_pos (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (hlo : avoid k ≤ l)
    (hra : r < avoid k) (ha : -2 < a) (hb : -2 < b) (hba : b < avoid k) :
    0 < glued .left (adjLaw k l r) (adjLaw k a b) (Event ∩ Read) := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have p1 := prob_adj hk.1 l r
  have p2 := prob_adj hk.1 a b
  have hO := adj_open ho hl hr .left (show avoid k ≤ Side.left.select l r from hlo)
  have hY := good_adjacent ho ha hb
  have hm := measurable_pair .left
  have hER := measurableSet_event.inter measurableSet_read
  rw [glued, Measure.map_apply hm hER]
  by_contra hn
  have h0 := (Measure.measure_prod_null (hm hER)).1 (nonpos_iff_eq_zero.1 (not_lt.1 hn))
  obtain ⟨c, hc0, hc, ⟨t₁, ht₁, v₁, hv₁, e₁⟩, ⟨t₂, ht₂, v₂, hv₂, e₂⟩, h1⟩ :=
    (h0.and (hO.and ((near_ae hk hl hr hra).and ((far_ae hk hl hr hra).and
      (miss_one hk hl hr))))).exists
  obtain ⟨s, hs0, hs1⟩ := exists_rat_btwn (lt_min ht₁.1 ht₂.1)
  obtain ⟨t, ht0, ht1⟩ := exists_rat_btwn (max_lt ht₁.2 ht₂.2)
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have ht1' : (t : ℝ) < 1 := by exact_mod_cast ht1
  have hst : (s : ℝ) < t := (hs1.trans_le (min_le_left _ _)).trans ((le_max_left _ _).trans_lt ht0)
  have hp : N9_8.ispec c (-1) (incident c (-1)) := hc.spec
  have hL := left_of hc hp.1 (spec_side (s := .left) hp)
  obtain ⟨⟨u, v, hu, huv, hsub⟩, -, -, hon⟩ := lift_spec hL hs0' hst.le ht1'
  refine (avoid_pos hk ha hb hba hu huv).ne' (measure_mono_null_ae ?_ hc0)
  filter_upwards [hY] with y hy hyo
  refine ⟨?_, read_mem hc hy⟩
  refine mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨⟨hs0', hst, ht1'⟩, ⟨?_, ?_⟩, h1, ?_⟩⟩⟩
  · show ¬Disjoint (c.part s 1).trace _
    rw [N15_1.trace_part c hs0'.le (hst.trans ht1').le le_rfl]
    exact not_disjoint_iff.2 ⟨_, ⟨t₁, ⟨(hs1.trans_le (min_le_left _ _)).le, ht₁.2.le⟩, e₁⟩,
      v₁, ⟨hv₁.1.le, hv₁.2.le⟩, rfl⟩
  · show ¬Disjoint (c.part 0 t).trace _
    rw [N15_1.trace_part c le_rfl (hs0'.trans hst).le ht1'.le]
    exact not_disjoint_iff.2 ⟨_, ⟨t₂, ⟨ht₂.1.le, ((le_max_right _ _).trans_lt ht0).le⟩, e₂⟩,
      N6_4Fin.real_far.2 hv₂.le⟩
  · show Disjoint (c.run '' Icc (s : ℝ) t) (join .left (c, y)).trace
    rw [join_eq (s := .left) hp hy.2, disjoint_left]
    intro z hz hzy
    obtain ⟨x, hx, rfl⟩ := hon z hz
    exact hyo x (hsub hx) ((hL.mem_map hy (N9_8.realPt_mem_closure_half x)).1 hzy)

/-- **Node 15.7.** -/
theorem n15_7 (K : ℝ) (hK : narrow K) (μ : Measure Arms)
    (h : PlaneArms (dual K) (-dual K/2) μ) :
    (∀ᵐ z ∂μ, overOne z.2) ∧ Positive μ {z | overOne z.2 ∧ freeArc z} := by
  set k := dual K with hkdef
  have hK0 : 0 < K := by linarith [hK.1]
  have hk2 : 2 < k := (lt_div_iff₀ hK0).2 (by linarith [hK.2])
  have hk4 : k < 4 := (div_lt_iff₀ hK0).2 (by linarith [hK.1])
  have hk : flowing k := ⟨by linarith, hk4⟩
  have hav : avoid k = k / 2 - 2 := rfl
  have hr0 : -2 < -k / 2 := by linarith
  have hl0 : -2 < -2 - -k / 2 := by linarith
  have hra : -k / 2 < avoid k := by rw [hav]; linarith
  constructor
  · have h1 := (near_ae hk hl0 hr0 hra).and ((far_ae hk hl0 hr0 hra).and
      ((miss_one hk hl0 hr0).and (good_adjacent ⟨hk.1, hk.2.le⟩ hl0 hr0)))
    rw [← h.2.1.2] at h1
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h1]
      with z ⟨⟨t₁, ht₁, v₁, hv₁, e₁⟩, ⟨t₂, ht₂, v₂, hv₂, e₂⟩, h1, hg⟩
    exact (over_one hg h1 ht₁ ht₂ e₁ e₂ hv₁ hv₂).1
  · have hpl := (plane_iff hk hk2 (Closed.n3_2 k (k - 4) (-k / 2) hk (by linarith) hr0).1
      ⟨hr0, le_rfl⟩).1 h
    have hpos := event_pos (l := -2 - -k / 2) (r := -k / 2) (a := -k / 2) (b := k - 4) hk hl0 hr0
      (by rw [hav]; linarith) hra hr0 (by linarith) (by rw [hav]; linarith)
    have hER := measurableSet_event.inter measurableSet_read
    rw [← hpl, Measure.map_apply measurable_swap hER] at hpos
    refine ⟨Prod.swap ⁻¹' (Event ∩ Read), measurable_swap hER, ?_, hpos⟩
    intro z hz
    exact free_of_swap hz

end IGBlueprint.Lib.N15_7Fin
