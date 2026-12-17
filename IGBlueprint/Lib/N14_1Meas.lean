import IGBlueprint.Lib.N14_1Side
import IGBlueprint.Lib.N15_3Good
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 14.1: a measurable test for an ordered pair

* **`measurableSet_disjoint_openTrace`**: the event that the open trace of the first curve misses
  the trace of the second is measurable.
* `ChainTest z R`: `z` lies in a finite connected union of rational disks, whose closures miss `R`
  and lie in `H`, and which meets a rational disk at a negative real point missing `R`.
* **`mem_dom_of_chainTest`**: then `z` is in the left pocket of `R`.
* **`chainTest_of_mem_dom`**: conversely every point of the left pocket passes the test.
* **`measurableSet_chainTest`**: the test at `L.run (1/2)` is a measurable event of `(L, R)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem sph_borelM : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borelM

/-! ### Disjoint traces -/

theorem exists_rat_near {a b s δ : ℝ} (hab : a < b) (hs : s ∈ Icc a b) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc a b ∧ |(q : ℝ) - s| < δ := by
  rcases lt_or_eq_of_le hs.2 with h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < min b (s + δ) from lt_min h (by linarith))
    refine ⟨q, ⟨by linarith [hs.1], hq2.le.trans (min_le_left _ _)⟩, ?_⟩
    rw [abs_lt]; constructor <;> linarith [min_le_right b (s + δ)]
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max a (s - δ) < s from
      max_lt (h ▸ hab) (by linarith))
    refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, by linarith⟩, ?_⟩
    rw [abs_lt]; constructor <;> linarith [le_max_right a (s - δ)]

/-- Missing on a compact window of times, by a uniform rational gap. -/
theorem disjoint_window_iff {L R : Curve} {a b : ℝ} (hab : a < b) :
    Disjoint (L.run '' Icc a b) R.trace ↔
      ∃ m : ℕ, ∀ s t : ℚ, (s : ℝ) ∈ Icc a b → (t : ℝ) ∈ Icc (0 : ℝ) 1 →
        1 / ((m : ℝ) + 1) ≤ dist (L.run s) (R.run t) := by
  have hcL := N17_2Window.continuous_run L
  have hcR := N17_2Window.continuous_run R
  constructor
  · intro hd
    have hA : IsCompact (L.run '' Icc a b) := isCompact_Icc.image hcL
    have hB : IsCompact R.trace := N37_3.isCompact_trace R
    rcases ((L.run '' Icc a b) ×ˢ R.trace).eq_empty_or_nonempty with he | hne
    · refine ⟨0, fun s t hs ht => ?_⟩
      exact absurd (show (L.run s, R.run t) ∈ (L.run '' Icc a b) ×ˢ R.trace from
        ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩) (by rw [he]; exact id)
    obtain ⟨p, hp, hmin⟩ := (hA.prod hB).exists_isMinOn hne continuous_dist.continuousOn
    have hpos : 0 < dist p.1 p.2 := dist_pos.2 fun h => Set.disjoint_left.1 hd hp.1 (h ▸ hp.2)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact ⟨m, fun s t hs ht => hm.le.trans (isMinOn_iff.1 hmin (L.run s, R.run t)
      ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩)⟩
  · rintro ⟨m, hm⟩
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    have he : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := by positivity
    obtain ⟨δ1, hδ1, h1⟩ := Metric.continuous_iff.1 hcL s _ he
    obtain ⟨δ2, hδ2, h2⟩ := Metric.continuous_iff.1 hcR t _ he
    obtain ⟨s', hs', hs'd⟩ := exists_rat_near hab hs hδ1
    obtain ⟨t', ht', ht'd⟩ := exists_rat_near zero_lt_one ht hδ2
    have e1 := h1 s' (by rw [Real.dist_eq]; exact hs'd)
    have e2 := h2 t' (by rw [Real.dist_eq]; exact ht'd)
    have := hm s' t' hs' ht'
    have h3 : dist (L.run s') (R.run t') ≤ dist (L.run s') (L.run s) + dist (R.run t') (R.run t) := by
      have := dist_triangle (L.run s') (L.run s) (R.run t')
      rw [← hts, dist_comm (R.run t) (R.run t')] at this
      rw [hts] at this ⊢
      linarith [dist_comm (L.run s) (R.run t')]
    linarith

theorem measurableSet_disjoint_window {a b : ℝ} (hab : a < b) :
    MeasurableSet {p : Curve × Curve | Disjoint (p.1.run '' Icc a b) p.2.trace} := by
  have e : {p : Curve × Curve | Disjoint (p.1.run '' Icc a b) p.2.trace} =
      ⋃ m : ℕ, ⋂ s : ℚ, ⋂ t : ℚ, {p : Curve × Curve | (s : ℝ) ∈ Icc a b → (t : ℝ) ∈ Icc (0 : ℝ) 1 →
        1 / ((m : ℝ) + 1) ≤ dist (p.1.run s) (p.2.run t)} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    exact disjoint_window_iff hab
  rw [e]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => ?_
  by_cases hs : (s : ℝ) ∈ Icc a b
  · by_cases ht : (t : ℝ) ∈ Icc (0 : ℝ) 1
    · simp only [hs, ht, forall_const]
      exact measurableSet_le measurable_const
        (((N1_1.measurable_run _).comp measurable_fst).dist ((N1_1.measurable_run _).comp measurable_snd))
    · simp only [ht, imp_false, not_true_eq_false, IsEmpty.forall_iff, ofPred_true,
        MeasurableSet.univ, implies_true]
  · simp only [hs, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]

/-- **The open trace of the first curve missing the second is a measurable event.** -/
theorem measurableSet_disjoint_openTrace :
    MeasurableSet {p : Curve × Curve | Disjoint p.1.openTrace p.2.trace} := by
  have e : {p : Curve × Curve | Disjoint p.1.openTrace p.2.trace} =
      ⋂ n : ℕ, {p : Curve × Curve | Disjoint (p.1.run '' Icc (1 / ((n : ℝ) + 3))
        (1 - 1 / ((n : ℝ) + 3))) p.2.trace} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h n
      refine h.mono_left (image_mono fun s hs => (show s ∈ Ioo (0 : ℝ) 1 from ⟨?_, ?_⟩))
      · exact lt_of_lt_of_le (by positivity) hs.1
      · have : 0 < 1 / ((n : ℝ) + 3) := by positivity
        linarith [hs.2]
    · intro h
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hR
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hs.1 (sub_pos.2 hs.2))
      have h3 : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      refine Set.disjoint_left.1 (h n) ⟨s, ⟨?_, ?_⟩, rfl⟩ hR
      · linarith [min_le_left s (1 - s)]
      · linarith [min_le_right s (1 - s)]
  rw [e]
  refine MeasurableSet.iInter fun n => measurableSet_disjoint_window ?_
  have : 1 / ((n : ℝ) + 3) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

/-! ### The side test -/

/-- The center of a rational disk. -/
def ctr (b : ℚ × ℚ × ℚ) : ℂ := ((b.1 : ℝ) : ℂ) + ((b.2.1 : ℝ) : ℂ) * I

/-- The union of the open rational disks of `S`. -/
def ballsU (S : Finset (ℚ × ℚ × ℚ)) : Set ℂ := ⋃ b ∈ S, ball (ctr b) (b.2.2 : ℝ)

/-- **The side test**: `z` lies in a connected finite union of rational disks whose closures lie in
`H` and miss `R`, and which meets a rational disk at a negative real point missing `R`. -/
def ChainTest (z : Sph) (R : Curve) : Prop :=
  ∃ S : Finset (ℚ × ℚ × ℚ), ∃ x ε : ℚ, ((x : ℝ) < 0 ∧ IsPreconnected (ballsU S) ∧
    (∀ b ∈ S, closedBall (ctr b) (b.2.2 : ℝ) ⊆ H) ∧
    (ballsU S ∩ ball ((x : ℝ) : ℂ) (ε : ℝ)).Nonempty) ∧
    (∀ b ∈ S, Disjoint R.trace (pt '' closedBall (ctr b) (b.2.2 : ℝ))) ∧
    Disjoint R.trace (pt '' closedBall ((x : ℝ) : ℂ) (ε : ℝ)) ∧ z ∈ pt '' ballsU S

theorem disjoint_fin {R : Curve} {K : Set ℂ} (h : Disjoint R.trace (pt '' K)) :
    Disjoint K R.finiteTrace :=
  Set.disjoint_left.2 fun z hz hzF => Set.disjoint_left.1 h hzF ⟨z, hz, rfl⟩

/-- **The side test puts the point in the left pocket.** -/
theorem mem_dom_of_chainTest {R : Curve} (hR : N4_5I.Good R)
    (hRl : Disjoint R.realTrace Side.left.ray) {q : Pocket} (hq : q.ofChord R)
    (hqs : q.side = .left) {z : Sph} (h : ChainTest z R) : z ∈ onSphere q.dom := by
  obtain ⟨S, x, ε, ⟨hx, hS, hSH, ⟨w, hwS, hwx⟩⟩, hSR, hxR, hz⟩ := h
  have hUH : ballsU S ⊆ H \ R.finiteTrace := by
    intro v hv
    simp only [ballsU, mem_iUnion] at hv
    obtain ⟨b, hb, hvb⟩ := hv
    exact ⟨hSH b hb (ball_subset_closedBall hvb),
      Set.disjoint_left.1 (disjoint_fin (hSR b hb)) (ball_subset_closedBall hvb)⟩
  have hball : ball ((x : ℝ) : ℂ) (ε : ℝ) ∩ H ⊆ points q.dom :=
    ball_sub_pocket hR hRl hq hqs hx ((disjoint_fin hxR).mono_left ball_subset_closedBall)
  have hsub := sub_dom hq hS hUH ⟨w, hwS, hball ⟨hwx, (hUH hwS).1⟩⟩
  obtain ⟨z', hz', rfl⟩ := hz
  exact ⟨z', hsub hz', rfl⟩

theorem isOpen_ballsU (S : Finset (ℚ × ℚ × ℚ)) : IsOpen (ballsU S) :=
  isOpen_biUnion fun _ _ => isOpen_ball

/-- **The side test at the middle of the first curve is a measurable event.** -/
theorem measurableSet_chainTest :
    MeasurableSet {p : Curve × Curve | ChainTest (p.1.run (1 / 2)) p.2} := by
  have e : {p : Curve × Curve | ChainTest (p.1.run (1 / 2)) p.2} =
      ⋃ S : Finset (ℚ × ℚ × ℚ), ⋃ x : ℚ, ⋃ ε : ℚ,
        {p : Curve × Curve | (((x : ℝ) < 0 ∧ IsPreconnected (ballsU S) ∧
          (∀ b ∈ S, closedBall (ctr b) (b.2.2 : ℝ) ⊆ H) ∧
          (ballsU S ∩ ball ((x : ℝ) : ℂ) (ε : ℝ)).Nonempty))} ∩
        ((⋂ b ∈ S, {p : Curve × Curve | Disjoint p.2.trace (pt '' closedBall (ctr b) (b.2.2 : ℝ))}) ∩
        ({p : Curve × Curve | Disjoint p.2.trace (pt '' closedBall ((x : ℝ) : ℂ) (ε : ℝ))} ∩
        {p : Curve × Curve | p.1.run (1 / 2) ∈ pt '' ballsU S})) := by
    ext p
    simp only [ChainTest, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
  rw [e]
  have hK : ∀ (c : ℂ) (r : ℝ), IsCompact (pt '' closedBall c r) := fun c r =>
    (isCompact_closedBall c r).image OnePoint.continuous_coe
  have hR : ∀ (c : ℂ) (r : ℝ),
      MeasurableSet {p : Curve × Curve | Disjoint p.2.trace (pt '' closedBall c r)} := fun c r =>
    measurable_snd (N15_3P.measurableSet_disjoint (hK c r))
  refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun ε => ?_
  refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_ (MeasurableSet.inter
    (hR _ _) ?_))
  · exact MeasurableSet.biInter (Finset.countable_toSet S) fun b _ => hR _ _
  · exact (N1_1.measurable_run _).comp measurable_fst
      (OnePoint.isOpenMap_coe _ (isOpen_ballsU S)).measurableSet

/-! ### Touching the left ray, and the joint test -/

theorem measurableSet_touch :
    MeasurableSet {c : Curve | ¬ Disjoint c.trace Side.left.physicalRay} := by
  have e : {c : Curve | ¬ Disjoint c.trace Side.left.physicalRay} =
      ⋃ n : ℕ, {c : Curve | Disjoint c.trace (realPt '' Icc (-((n : ℝ) + 1)) (-(1 / ((n : ℝ) + 1))))}ᶜ := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff, Set.not_disjoint_iff]
    constructor
    · rintro ⟨_, hy, x, hx, rfl⟩
      have hx' : 0 < -x := by have : 0 < -1 * x := hx; linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
      obtain ⟨m, hm⟩ := exists_nat_gt (-x)
      refine ⟨max n m, _, hy, x, ⟨?_, ?_⟩, rfl⟩
      · have : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
        linarith
      · have : 1 / ((max n m : ℕ) + 1 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ max n m + 1))
        linarith
    · rintro ⟨n, _, hy, x, hx, rfl⟩
      refine ⟨_, hy, x, ?_, rfl⟩
      show 0 < -1 * x
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith [hx.2]
  rw [e]
  refine MeasurableSet.iUnion fun n => (N15_3P.measurableSet_disjoint ?_).compl
  exact isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

/-- The joint test. -/
def PairTest (p : Curve × Curve) : Prop :=
  Disjoint p.1.openTrace p.2.trace ∧
    (ChainTest (p.1.run (1 / 2)) p.2 ∨ ¬ Disjoint p.1.trace Side.left.physicalRay)

/-- **The joint test is measurable.** -/
theorem measurableSet_pairTest : MeasurableSet {p : Curve × Curve | PairTest p} :=
  measurableSet_disjoint_openTrace.inter
    (measurableSet_chainTest.union (measurable_fst measurableSet_touch))

/-- **The joint test and the marginal facts give an ordered pair.** -/
theorem orderedPair_of_test {L R : Curve} (hL : N4_5I.Good L)
    (hLr : Disjoint L.realTrace Side.right.ray) (hR : N4_5I.Good R)
    (hRl : Disjoint R.realTrace Side.left.ray) (hone : OnePocket R .left)
    (ht : PairTest (L, R)) : OrderedPair L R := by
  obtain ⟨q, hq, hqs⟩ := hone.1
  obtain ⟨hdis, htest⟩ := ht
  have hmeet : (L.openTrace ∩ (onSphere q.dom ∪ Side.left.physicalRay)).Nonempty := by
    rcases htest with h | h
    · exact ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩,
        Or.inl (mem_dom_of_chainTest hR hRl hq hqs h)⟩
    · obtain ⟨y, hy, hyl⟩ := Set.not_disjoint_iff.1 h
      refine ⟨y, ?_, Or.inr hyl⟩
      rcases N6_3.trace_sub L hy with h1 | h1
      · exact h1
      · exfalso
        obtain ⟨x, hx, rfl⟩ := hyl
        have hx' : x ≠ 0 := fun h0 => by
          have : 0 < -1 * x := hx
          rw [h0] at this; simp at this
        rcases h1 with h1 | h1
        · have : realPt x = pt 0 := h1.trans hL.2.1
          exact hx' (Complex.ofReal_injective (OnePoint.coe_injective this))
        · have : realPt x = pole := (mem_singleton_iff.1 h1).trans hL.2.2.1
          exact OnePoint.coe_ne_infty _ this
  exact orderedPair_of hL hLr hR hRl hq hqs (trace_in_pocket hL hLr hR hRl hq hqs hdis hmeet) hdis

end IGBlueprint.Lib.N14_1
