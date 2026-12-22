import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N7_3Geometry
import IGBlueprint.Lib.CurveBorel

/-! Wall part of node 8.2 card 36: walls given by a list of steps, and the decoding of the remaining
wall of an arc from its chart on the left ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (remCode posRat posRat_pos exists_decodeWall)

/-- The sum of the jumps at positions `≤ s`. -/
def stepSum (L : List (ℝ × ℝ)) (s : ℝ) : ℝ := (L.map fun p => if p.1 ≤ s then p.2 else 0).sum

theorem val_eq_stepSum (b : ℝ) (L : List (ℝ × ℝ)) (s : ℝ) :
    (⟨b, L⟩ : Wall).val s = b + stepSum L s := by
  show b + ∑ i : Fin L.length, (if (L.get i).1 ≤ s then (L.get i).2 else 0) = _
  congr 1
  exact Fin.sum_univ_fun_getElem L (fun p => if p.1 ≤ s then p.2 else 0)

theorem stepSum_nil (s : ℝ) : stepSum [] s = 0 := rfl

theorem stepSum_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (s : ℝ) :
    stepSum (p :: L) s = (if p.1 ≤ s then p.2 else 0) + stepSum L s := by
  simp [stepSum]

theorem stepSum_append (L M : List (ℝ × ℝ)) (s : ℝ) :
    stepSum (L ++ M) s = stepSum L s + stepSum M s := by
  simp [stepSum]

/-- Moving the positions along an order preserving correspondence. -/
theorem stepSum_map (L : List (ℝ × ℝ)) (g : ℝ → ℝ) {r s : ℝ}
    (h : ∀ p ∈ L, (g p.1 ≤ r ↔ p.1 ≤ s)) :
    stepSum (L.map fun p => (g p.1, p.2)) r = stepSum L s := by
  unfold stepSum
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp, h p hp]

theorem stepSum_eq_zero (L : List (ℝ × ℝ)) {s : ℝ} (h : ∀ p ∈ L, s < p.1) : stepSum L s = 0 := by
  unfold stepSum
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact if_neg (not_le.2 (h p hp))

theorem stepSum_congr (L : List (ℝ × ℝ)) {s s' : ℝ} (h : ∀ p ∈ L, (p.1 ≤ s ↔ p.1 ≤ s')) :
    stepSum L s = stepSum L s' := by
  unfold stepSum
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [h p hp]

theorem wall_valid_of_list (b : ℝ) {L : List (ℝ × ℝ)} (h : L.Pairwise fun p q => p.1 < q.1)
    (h0 : ∀ p ∈ L, 0 < p.1) : (⟨b, L⟩ : Wall).valid :=
  ⟨fun _ _ hij => List.pairwise_iff_get.1 h _ _ hij, fun i => h0 _ (List.get_mem L i)⟩

theorem wall_diff_of_list (b : ℝ) {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, p.2 ≠ 0) :
    ∀ i, (⟨b, L⟩ : Wall).diff i ≠ 0 := fun i => h _ (List.get_mem L i)

/-- A wall is constant just to the right of each point. -/
theorem wall_val_right (v : Wall) (r : ℝ) : ∀ᶠ t in 𝓝[>] r, v.val t = v.val r := by
  have h : ∀ i : v.Idx, ∀ᶠ t in 𝓝[>] r, (v.pos i ≤ t ↔ v.pos i ≤ r) := by
    intro i
    rcases le_or_gt (v.pos i) r with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_true (hi.trans (le_of_lt ht)) hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hi)] with t ht
      exact iff_of_false (not_le.2 ht) (not_le.2 hi)
  filter_upwards [eventually_all.2 h] with t ht
  unfold Wall.val
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ht i]

/-- A property that holds along an injective interval of parameters holds locally somewhere. -/
theorem exists_eventually_of_mapsTo {f : ℝ → ℝ} {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hne : f a ≠ f b) (hP : ∀ x ∈ Icc a b, P (f x)) :
    ∃ u ∈ Ioo (min (f a) (f b)) (max (f a) (f b)), ∀ᶠ v in 𝓝 u, P v := by
  have hlt : min (f a) (f b) < max (f a) (f b) := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  refine ⟨u, ⟨hu1, hu2⟩, ?_⟩
  filter_upwards [Ioo_mem_nhds hu1 hu2] with v hv
  have h := intermediate_value_uIcc (a := a) (b := b) (f := f) (by rwa [uIcc_of_le hab])
  obtain ⟨x, hx, hxv⟩ := h (show v ∈ uIcc (f a) (f b) from Ioo_subset_Icc_self hv)
  rw [uIcc_of_le hab] at hx
  exact hxv ▸ hP x hx

open Classical in
/-- The remaining wall of an arc is read from its chart on the left ray. -/
theorem remOf_eq_of_exposed {u v : Wall} {c : Curve} (hv : v.valid) (hd : ∀ i, v.diff i ≠ 0)
    {G : ℝ → Sph} (hG : ∀ a, N7_3Pocket.wallChartAt .right 1 c
      ⟨realPt (-a), N4_5J.realPt_mem_closure _⟩ = G a)
    (hGc : Continuous G) (hpole : ∀ a, G a ≠ pole) (S : Finset ℝ)
    (h : ∀ r, 0 < r → r ∉ S →
      (if (∀ᶠ a in 𝓝 r, G a ∈ Side.left.physicalRay) then u.val |(value (G r)).re| else 0) =
        v.val r) :
    remOf u c = v := by
  have hsign : Side.left.sign = (-1 : ℝ) := rfl
  have hF : ∀ a : ℝ, N7_3Pocket.wallChartAt Side.left.opp Side.left.opp.sign c
      ⟨realPt (Side.left.sign * a), N4_5J.realPt_mem_closure _⟩ = G a := by
    intro a
    have e : (⟨realPt (Side.left.sign * a), N4_5J.realPt_mem_closure _⟩ : N42_1ChartRead.K) =
        ⟨realPt (-a), N4_5J.realPt_mem_closure _⟩ := by
      apply Subtype.ext
      show realPt (Side.left.sign * a) = realPt (-a)
      rw [hsign, neg_one_mul]
    rw [e]
    exact hG a
  have hray : ∀ z : Sph, z ∈ Side.left.physicalRay ↔
      z ≠ pole ∧ (value z).im = 0 ∧ (value z).re < 0 := by
    intro z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x < 0 := by
        have h0 : 0 < Side.left.sign * x := hx
        rw [hsign] at h0
        linarith
      exact ⟨OnePoint.coe_ne_infty _, by simp [realPt, value, pt], by simpa [realPt, value, pt]⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(value z).re, ?_, ?_⟩
      · show 0 < Side.left.sign * (value z).re
        rw [hsign]
        linarith
      · have e : value z = ((value z).re : ℂ) := Complex.ext rfl (by simp [h2])
        exact (congrArg pt e).symm.trans (N17_2Chart.pt_value h1)
  have horig : ∀ r : ℝ, (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
        G (q : ℝ) ≠ pole ∧ (value (G (q : ℝ))).im = 0 ∧
          1 / ((k : ℝ) + 1) ≤ Side.left.sign * (value (G (q : ℝ))).re) ↔
      ∀ᶠ a in 𝓝 r, G a ∈ Side.left.physicalRay := by
    intro r
    have hvc : ∀ a : ℝ, ContinuousAt (fun a => value (G a)) a := fun a =>
      (N4_5.continuousAt_value (hpole a)).comp hGc.continuousAt
    constructor
    · rintro ⟨m, k, hmk⟩
      refine Metric.eventually_nhds_iff.2 ⟨1 / ((m : ℝ) + 1), by positivity, fun a ha => ?_⟩
      have ha' : |a - r| < 1 / ((m : ℝ) + 1) := by rwa [Real.dist_eq] at ha
      have hmem : a ∈ closure {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ |x - r| < 1 / ((m : ℝ) + 1)} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hδm⟩ := exists_between (lt_min hε (sub_pos.2 ha'))
        have hδ1 : δ < ε := hδm.trans_le (min_le_left _ _)
        have hδ2 : δ < 1 / ((m : ℝ) + 1) - |a - r| := hδm.trans_le (min_le_right _ _)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
        have hqa : |(q : ℝ) - a| < δ := by rw [abs_of_pos (by linarith)]; linarith
        refine ⟨(q : ℝ), ⟨q, rfl, ?_⟩, ?_⟩
        · have h3 : |(q : ℝ) - r| ≤ |(q : ℝ) - a| + |a - r| := abs_sub_le _ _ _
          linarith
        · rw [Real.dist_eq, abs_sub_comm]; linarith
      obtain ⟨qs, hqm, hqt⟩ := mem_closure_iff_seq_limit.1 hmem
      have hlim : Tendsto (fun n => value (G (qs n))) atTop (𝓝 (value (G a))) :=
        (hvc a).tendsto.comp hqt
      have him : (value (G a)).im = 0 :=
        tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
          (tendsto_const_nhds.congr fun n => by
            obtain ⟨q, hq, hqb⟩ := hqm n
            have := (hmk q (by rw [hq]; exact hqb)).2.1
            rw [hq] at this
            exact this.symm)
      have hre : 1 / ((k : ℝ) + 1) ≤ Side.left.sign * (value (G a)).re :=
        ge_of_tendsto ((continuous_const.mul Complex.continuous_re).tendsto _ |>.comp hlim)
          (Eventually.of_forall fun n => by
            obtain ⟨q, hq, hqb⟩ := hqm n
            have := (hmk q (by rw [hq]; exact hqb)).2.2
            rw [hq] at this
            exact this)
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [hsign] at hre
      exact (hray _).2 ⟨hpole a, him, by linarith⟩
    · intro hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have h0 := (hray _).1 (hball (Metric.mem_ball_self hδ))
      have hc : ContinuousAt (fun a => Side.left.sign * (value (G a)).re) r :=
        continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (hvc r))
      have hpos : 0 < Side.left.sign * (value (G r)).re := by
        rw [hsign]; linarith [h0.2.2]
      obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.mem_nhds_iff.1
        (hc.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hpos)))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ hδ₁)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hpos)
      refine ⟨m, k, fun q hq => ?_⟩
      have hqd : dist (q : ℝ) r < min δ δ₁ := by rw [Real.dist_eq]; exact hq.trans hm
      have h1 := (hray _).1 (hball (hqd.trans_le (min_le_left _ _)))
      have h2 : Side.left.sign * (value (G r)).re / 2 < Side.left.sign * (value (G (q : ℝ))).re :=
        hb1 (hqd.trans_le (min_le_right _ _))
      exact ⟨h1.1, h1.2.1, (hk.trans h2).le⟩
  have hlim : ∀ n : ℕ, (limUnder atTop fun j : ℕ =>
      (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - (posRat n + 1 / ((j : ℝ) + 1)))| < 1 / ((m : ℝ) + 1) →
        let z := N7_3Pocket.wallChartAt Side.left.opp Side.left.opp.sign c
          ⟨realPt (Side.left.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ Side.left.sign * (value z).re)
      then u.val |(value (N7_3Pocket.wallChartAt Side.left.opp Side.left.opp.sign c
        ⟨realPt (Side.left.sign * (posRat n + 1 / ((j : ℝ) + 1))),
          N4_5J.realPt_mem_closure _⟩)).re|
      else 0)) = v.val (posRat n) := by
    intro n
    simp only [hF, horig]
    set r0 := posRat n with hr0
    have hseq : Tendsto (fun j : ℕ => r0 + 1 / ((j : ℝ) + 1)) atTop (𝓝[>] r0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ?_⟩
      · have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using h1.const_add r0
      · show r0 < r0 + 1 / ((j : ℝ) + 1)
        have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        linarith
    have hS : ∀ᶠ t in 𝓝[>] r0, t ∉ S := by
      have h1 : ∀ s ∈ S, ∀ᶠ t in 𝓝[>] r0, t ≠ s := by
        intro s _
        rcases le_or_gt s r0 with hs | hs
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hs.trans_lt ht).ne'
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with t ht
          exact ne_of_lt ht
      filter_upwards [(S.eventually_all).2 h1] with t ht hmem
      exact ht t hmem rfl
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [hseq.eventually hS, hseq.eventually (wall_val_right v r0)] with j hj1 hj2
    have hp : 0 < r0 + 1 / ((j : ℝ) + 1) := by
      have h1 := posRat_pos n
      have h2 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    rw [h _ hp hj1, hj2]
  show remCode .left u (fun _ => (c, default, true, id)) = v
  unfold remCode
  simp only []
  rw [show (fun n => limUnder atTop fun j : ℕ =>
      (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - (posRat n + 1 / ((j : ℝ) + 1)))| < 1 / ((m : ℝ) + 1) →
        let z := N7_3Pocket.wallChartAt Side.left.opp Side.left.opp.sign c
          ⟨realPt (Side.left.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ Side.left.sign * (value z).re)
      then u.val |(value (N7_3Pocket.wallChartAt Side.left.opp Side.left.opp.sign c
        ⟨realPt (Side.left.sign * (posRat n + 1 / ((j : ℝ) + 1))),
          N4_5J.realPt_mem_closure _⟩)).re|
      else 0)) = fun n => v.val (posRat n) from funext hlim]
  exact exists_decodeWall.choose_spec.2 v hv hd

theorem val_of_le_positions (β : ℝ) {L : List (ℝ × ℝ)} {r : ℝ} (h : ∀ q ∈ L, q.1 ≤ r) :
    (⟨β, L⟩ : Wall).val r = (⟨β, L⟩ : Wall).top := by
  unfold Wall.val Wall.top
  congr 1
  exact Finset.sum_congr rfl fun i _ => if_pos (h _ (List.get_mem L i))

/-! ## Steps of a wall and monotone changes of variable -/

/-- Just to the left of a jump the wall is smaller by that jump. -/
theorem wall_val_left {v : Wall} (hv : v.valid) (i : v.Idx) :
    ∀ᶠ t in 𝓝[<] v.pos i, v.val t = v.val (v.pos i) - v.diff i := by
  have h : ∀ j : v.Idx, ∀ᶠ t in 𝓝[<] v.pos i,
      (v.pos j ≤ t ↔ v.pos j ≤ v.pos i ∧ j ≠ i) := by
    intro j
    rcases lt_trichotomy j i with hj | hj | hj
    · have h2 : v.pos j < v.pos i := hv.1 hj
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2)] with t ht
      exact iff_of_true (le_of_lt ht) ⟨h2.le, hj.ne⟩
    · subst hj
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_false (not_le.2 ht) fun h => h.2 rfl
    · have h2 : v.pos i < v.pos j := hv.1 hj
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_false (not_le.2 (lt_trans ht h2)) fun h => (not_le.2 h2) h.1
  filter_upwards [eventually_all.2 h] with t ht
  unfold Wall.val
  have e : ∀ j : v.Idx, (if v.pos j ≤ t then v.diff j else 0) =
      (if v.pos j ≤ v.pos i then v.diff j else 0) - (if j = i then v.diff j else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [if_neg (fun a => ((ht j).1 a).2 rfl), if_pos le_rfl, if_pos rfl, sub_self]
    · rw [if_neg hj, sub_zero]
      exact if_congr ((ht j).trans (and_iff_left hj)) rfl rfl
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
  ring

/-- A wall that is constant beyond `B` has no jump beyond `B`. -/
theorem steps_le_of_eventually_const {v : Wall} (hv : v.valid) (hd : ∀ i, v.diff i ≠ 0)
    {B c : ℝ} (S : Finset ℝ) (h : ∀ r, B < r → r ∉ S → v.val r = c) :
    (∀ e ∈ v.steps, e.1 ≤ B) ∧ v.top = c := by
  have hS : ∀ r : ℝ, ∀ᶠ t in 𝓝[≠] r, t ∉ S := by
    intro r
    have h1 : ∀ᶠ t in 𝓝 r, t ∉ (S.erase r : Set ℝ) :=
      (S.erase r).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t a a' hm
    exact a (Finset.mem_erase.2 ⟨a', hm⟩)
  refine ⟨fun e he => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 he
    have hB : B < v.pos i := by
      show B < (v.steps.get i).1
      rw [hi]
      exact hcon
    have r1 : ∀ᶠ t in 𝓝[>] v.pos i, B < t ∧ t ∉ S ∧ v.val t = v.val (v.pos i) := by
      have x1 : ∀ᶠ t in 𝓝[>] v.pos i, B < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hB)
      have x2 : ∀ᶠ t in 𝓝[>] v.pos i, t ∉ S :=
        nhdsWithin_mono _ (fun t (ht : v.pos i < t) => ne_of_gt ht) (hS (v.pos i))
      filter_upwards [x1, x2, wall_val_right v (v.pos i)] with t y1 y2 y3
      exact ⟨y1, y2, y3⟩
    have l1 : ∀ᶠ t in 𝓝[<] v.pos i, B < t ∧ t ∉ S ∧ v.val t = v.val (v.pos i) - v.diff i := by
      have x1 : ∀ᶠ t in 𝓝[<] v.pos i, B < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hB)
      have x2 : ∀ᶠ t in 𝓝[<] v.pos i, t ∉ S :=
        nhdsWithin_mono _ (fun t (ht : t < v.pos i) => ne_of_lt ht) (hS (v.pos i))
      filter_upwards [x1, x2, wall_val_left hv i] with t y1 y2 y3
      exact ⟨y1, y2, y3⟩
    obtain ⟨t, a1, a2, a3⟩ := r1.exists
    obtain ⟨s, b1, b2, b3⟩ := l1.exists
    have e1 := h t a1 a2
    have e2 := h s b1 b2
    exact hd i (by linarith)
  · obtain ⟨M, hM⟩ := (v.steps.map Prod.fst).toFinset.bddAbove
    obtain ⟨r, hr, hrS⟩ := (Set.Ioi_infinite (max B M)).exists_notMem_finset S
    have hr' : max B M < r := hr
    have h2 : v.val r = v.top := by
      refine val_of_le_positions v.bottom fun e he => ?_
      have h3 : e.1 ≤ M := hM (List.mem_toFinset.2 (List.mem_map_of_mem he))
      exact h3.trans ((le_max_right _ _).trans hr'.le)
    rw [← h2]
    exact h r ((le_max_left _ _).trans_lt hr') hrS

/-- Local properties are preserved by an increasing continuous change of variable. -/
theorem eventually_comp_iff {κ : ℝ → ℝ} {a0 a1 r : ℝ} (hm : StrictMonoOn κ (Icc a0 a1))
    (hc : ContinuousOn κ (Icc a0 a1)) (hr : r ∈ Ioo a0 a1) (P : ℝ → Prop) :
    (∀ᶠ a in 𝓝 r, P (κ a)) ↔ ∀ᶠ s in 𝓝 (κ r), P s := by
  constructor
  · intro h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨d, hd0, hd⟩ : ∃ d, 0 < d ∧ d < min ε (min (r - a0) (a1 - r)) :=
      exists_between (lt_min hε (lt_min (sub_pos.2 hr.1) (sub_pos.2 hr.2)))
    have hd1 : d < ε := hd.trans_le (min_le_left _ _)
    have hd2 : d < r - a0 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : d < a1 - r := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hl : r - d ∈ Icc a0 a1 := ⟨by linarith, by linarith [hr.2]⟩
    have hu : r + d ∈ Icc a0 a1 := ⟨by linarith [hr.1], by linarith⟩
    have hr' : r ∈ Icc a0 a1 := Ioo_subset_Icc_self hr
    have h1 : κ (r - d) < κ r := hm hl hr' (by linarith)
    have h2 : κ r < κ (r + d) := hm hr' hu (by linarith)
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    have h3 := intermediate_value_Icc (show r - d ≤ r + d by linarith)
      (hc.mono (Icc_subset_Icc hl.1 hu.2))
    obtain ⟨a, ha, rfl⟩ := h3 (Ioo_subset_Icc_self hs)
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, ha.2]
  · intro h
    exact (hc.continuousAt (Icc_mem_nhds hr.1 hr.2)).eventually h

end IGBlueprint.Lib.N8_2Arc
