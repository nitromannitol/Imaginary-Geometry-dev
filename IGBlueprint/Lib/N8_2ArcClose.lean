import IGBlueprint.Lib.N8_2ArcCloseSet

/-! Node 8.2 card 36: closeness of the two finished arcs on a set of past charts of large measure,
deduced from the two statements about the charts (cards 34 and 35). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

theorem left_mem_physicalRay {s : ℝ} (hs : 0 < s) : realPt (-s) ∈ Side.left.physicalRay := by
  refine ⟨-s, ?_, rfl⟩
  show 0 < Side.left.sign * (-s)
  rw [show Side.left.sign = (-1 : ℝ) from rfl]
  linarith

theorem re_value_realPt (x : ℝ) : (value (realPt x)).re = x := rfl

/-! ## The wall of the changed arc -/

open Classical in
/-- The remaining wall of the changed arc is the remaining wall of the unchanged arc read through an
increasing change of variable, followed by one far jump. -/
theorem changed_rem {w v0 : Wall} {c p1 : ℝ} {arc : Curve} {G0 G1 : ℝ → Sph} {κ : ℝ → ℝ}
    (S : Finset ℝ) (hv0 : v0.valid) (hd0 : ∀ i, v0.diff i ≠ 0) (htop : w.top < 0)
    (hv0top : v0.top = w.top) (hp1 : 0 < p1) (hκm : StrictMonoOn κ (Icc 0 p1))
    (hκc : ContinuousOn κ (Icc 0 p1)) (hκ0 : κ 0 = 0) (hpos : ∀ e ∈ v0.steps, e.1 < κ p1)
    (hG1 : ∀ a, N7_3Pocket.wallChartAt .right 1 arc
      ⟨realPt (-a), N4_5J.realPt_mem_closure _⟩ = G1 a)
    (hG1c : Continuous G1) (hpole : ∀ a, G1 a ≠ pole) (heq : ∀ a ∈ Ioo 0 p1, G1 a = G0 (κ a))
    (hE0 : ∀ s, 0 < s → s ∉ S → (if ∀ᶠ a in 𝓝 s, G0 a ∈ Side.left.physicalRay
      then w.val |(value (G0 s)).re| else 0) = v0.val s)
    (hlt : ∀ r ∈ Ioo 0 p1, G1 r ∈ Side.left.physicalRay → |(value (G1 r)).re| < c)
    (hfar : ∀ r, p1 < r → ¬ ∀ᶠ a in 𝓝 r, G1 a ∈ Side.left.physicalRay) :
    ∃ v' : Wall, remOf (w.changeTop c) arc = v' ∧ v'.valid ∧ v'.bottom = v0.bottom ∧
      v'.steps = v0.steps.map (fun e => (Function.invFunOn κ (Icc 0 p1) e.1, e.2)) ++
        [(p1, -w.top)] ∧
      ∀ e ∈ v0.steps, Function.invFunOn κ (Icc 0 p1) e.1 ∈ Ioo 0 p1 ∧
        κ (Function.invFunOn κ (Icc 0 p1) e.1) = e.1 := by
  set τ : ℝ → ℝ := Function.invFunOn κ (Icc 0 p1) with hτdef
  have h00 : (0 : ℝ) ∈ Icc 0 p1 := ⟨le_rfl, hp1.le⟩
  have h11 : p1 ∈ Icc 0 p1 := ⟨hp1.le, le_rfl⟩
  have hstep : ∀ e ∈ v0.steps, 0 < e.1 ∧ e.2 ≠ 0 := by
    intro e he
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 he
    exact ⟨hi ▸ hv0.2 i, hi ▸ hd0 i⟩
  have hτ : ∀ e ∈ v0.steps, τ e.1 ∈ Ioo 0 p1 ∧ κ (τ e.1) = e.1 := by
    intro e he
    have h2 : e.1 ∈ κ '' Icc 0 p1 := by
      have h3 := intermediate_value_Icc hp1.le hκc
      rw [hκ0] at h3
      exact h3 ⟨(hstep e he).1.le, (hpos e he).le⟩
    have a1 : τ e.1 ∈ Icc 0 p1 := Function.invFunOn_mem h2
    have a2 : κ (τ e.1) = e.1 := Function.invFunOn_eq h2
    refine ⟨⟨lt_of_le_of_ne a1.1 fun h => ?_, lt_of_le_of_ne a1.2 fun h => ?_⟩, a2⟩
    · rw [← h, hκ0] at a2
      exact (hstep e he).1.ne a2
    · rw [h] at a2
      exact (hpos e he).ne a2.symm
  have hτκ : ∀ r ∈ Icc 0 p1, ∀ e ∈ v0.steps, (τ e.1 ≤ r ↔ e.1 ≤ κ r) := by
    intro r hr e he
    obtain ⟨a1, a2⟩ := hτ e he
    have h := hκm.le_iff_le (Ioo_subset_Icc_self a1) hr
    rw [a2] at h
    exact h.symm
  set v' : Wall := ⟨v0.bottom, v0.steps.map (fun e => (τ e.1, e.2)) ++ [(p1, -w.top)]⟩ with hv'
  have hv'val : ∀ r, v'.val r = v0.bottom + stepSum (v0.steps.map fun e => (τ e.1, e.2)) r +
      (if p1 ≤ r then -w.top else 0) := by
    intro r
    rw [hv', val_eq_stepSum, stepSum_append, stepSum_cons, stepSum_nil, add_zero, add_assoc]
  have hwpair : v0.steps.Pairwise fun a a' => a.1 < a'.1 :=
    List.pairwise_iff_get.2 fun i j hij => hv0.1 hij
  have hvalid : v'.valid := by
    refine wall_valid_of_list _ (List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, ?_⟩) ?_
    · refine List.pairwise_map.2 (hwpair.imp_of_mem fun {a a'} ha ha' haa => ?_)
      obtain ⟨a1, a2⟩ := hτ a ha
      obtain ⟨a3, a4⟩ := hτ a' ha'
      exact (hκm.lt_iff_lt (Ioo_subset_Icc_self a1) (Ioo_subset_Icc_self a3)).1
        (by rw [a2, a4]; exact haa)
    · intro a ha a' ha'
      rw [List.mem_singleton.1 ha']
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact (hτ e he).1.2
    · intro q hq
      rcases List.mem_append.1 hq with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
        exact (hτ e he).1.1
      · rw [List.mem_singleton.1 h]
        exact hp1
  have hne : ∀ q ∈ v0.steps.map (fun e => (τ e.1, e.2)) ++ [(p1, -w.top)], q.2 ≠ 0 := by
    intro q hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact (hstep e he).2
    · rw [List.mem_singleton.1 h]
      exact (neg_pos.2 htop).ne'
  refine ⟨v', ?_, hvalid, rfl, rfl, hτ⟩
  refine remOf_eq_of_exposed hvalid (wall_diff_of_list _ hne) hG1 hG1c hpole
    (insert p1 (S.image τ)) (fun r hr0 hrS => ?_)
  rw [Finset.mem_insert, not_or] at hrS
  rcases lt_or_gt_of_ne hrS.1 with hr | hr
  · have hrI : r ∈ Ioo 0 p1 := ⟨hr0, hr⟩
    have hrc : r ∈ Icc 0 p1 := Ioo_subset_Icc_self hrI
    have hκr : 0 < κ r := hκ0 ▸ hκm h00 hrc hr0
    have hκrS : κ r ∉ S := fun h => hrS.2 (Finset.mem_image.2 ⟨κ r, h,
      hκm.injOn.leftInvOn_invFunOn hrc⟩)
    have hiff : (∀ᶠ a in 𝓝 r, G1 a ∈ Side.left.physicalRay) ↔
        ∀ᶠ s in 𝓝 (κ r), G0 s ∈ Side.left.physicalRay := by
      rw [← eventually_comp_iff hκm hκc hrI (fun s => G0 s ∈ Side.left.physicalRay)]
      refine eventually_congr ?_
      filter_upwards [Ioo_mem_nhds hr0 hr] with a ha
      rw [heq a ha]
    have hv : v'.val r = v0.val (κ r) := by
      rw [hv'val, if_neg (not_le.2 hr), add_zero,
        stepSum_map v0.steps τ (fun e he => hτκ r hrc e he)]
      exact (val_eq_stepSum _ _ _).symm
    have hE := hE0 (κ r) hκr hκrS
    rw [← heq r hrI] at hE
    rw [hv, ← hE]
    by_cases h : ∀ᶠ a in 𝓝 r, G1 a ∈ Side.left.physicalRay
    · rw [if_pos h, if_pos (hiff.1 h)]
      have h2 := hlt r hrI h.self_of_nhds
      rw [show (w.changeTop c).val |(value (G1 r)).re| =
          w.bottom + stepSum (w.steps ++ [(c, -2 * w.top)]) |(value (G1 r)).re| from
        val_eq_stepSum _ _ _, stepSum_append, stepSum_cons, stepSum_nil, if_neg (not_le.2 h2),
        add_zero, add_zero]
      exact (val_eq_stepSum _ _ _).symm
    · rw [if_neg h, if_neg (mt hiff.2 h)]
  · rw [if_neg (hfar r hr), hv'val, if_pos hr.le,
      stepSum_map v0.steps τ (s := κ p1)
        (fun e he => iff_of_true ((hτ e he).1.2.trans hr).le (hpos e he).le)]
    have h2 : v0.bottom + stepSum v0.steps (κ p1) = v0.top := by
      rw [← val_eq_stepSum]
      exact val_of_le_positions v0.bottom fun e he => (hpos e he).le
    rw [h2, hv0top]
    ring

/-! ## The two estimates -/

/-- The position of a jump of the changed wall is close to that of the unchanged one. -/
theorem pos_close {l m y b x P η θ δ n : ℝ} (hl : 0 < l) (hm : 0 < m) (hθ : 0 < θ) (hδ : 0 < δ)
    (hn : 0 ≤ n) (h1 : |x - P| ≤ η) (h2 : |b - y| ≤ η) (h3 : |m - l| ≤ 2 * η) (h4 : 0 ≤ P + y)
    (h5 : P + y ≤ 2 * (n + 1)) (h6 : l ≤ n + 1) (h7 : δ / 2 ≤ m) (h8 : δ ≤ l)
    (h9 : 12 * η * (n + 1) < θ * δ ^ 2) : |(x + b) / m - (P + y) / l| < θ := by
  have hη : 0 ≤ η := (abs_nonneg _).trans h1
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  set e1 := x - P + b - y with he1
  set e2 := l - m with he2
  have b1 : |e1| ≤ 2 * η := by
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have b2 : |e2| ≤ 2 * η := by rwa [he2, abs_sub_comm]
  have e3 : (x + b) / m - (P + y) / l = (l * e1 + e2 * (P + y)) / (m * l) := by
    rw [he1, he2]
    field_simp
    ring
  have b5 : |l * e1 + e2 * (P + y)| ≤ 6 * η * (n + 1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg h4]
    have c1 : l * |e1| ≤ (n + 1) * (2 * η) :=
      mul_le_mul h6 b1 (abs_nonneg _) (by linarith)
    have c2 : |e2| * (P + y) ≤ 2 * η * (2 * (n + 1)) := mul_le_mul b2 h5 h4 (by linarith)
    linarith
  have b6 : δ ^ 2 / 2 ≤ m * l := by
    have c1 : δ / 2 * δ ≤ m * l := mul_le_mul h7 h8 hδ.le hm.le
    linarith [show δ ^ 2 / 2 = δ / 2 * δ by ring]
  rw [e3, abs_div, abs_of_pos (mul_pos hm hl), div_lt_iff₀ (mul_pos hm hl)]
  have c1 := mul_le_mul_of_nonneg_left b6 hθ.le
  linarith

/-- The chart parts of the two finished arcs are close. -/
theorem chart_close {F : C(K,Sph)} {u w : Wall} {c0 c1 : Curve} {H : Sph → Sph}
    {l y m b δ θ : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hch0 : ∀ x : K, N7_3Pocket.wallChartAt .right 1 c0 x =
      N42_1ChartRead.eval F (affSph l y x))
    (hch1 : ∀ x : K, N7_3Pocket.wallChartAt .right 1 c1 x =
      N42_1ChartRead.eval F (H (affSph m b x)))
    (hmaps : MapsTo H (closure half) (closure half))
    (h2 : ∀ z ∈ closure half, sdist (H (affSph m b z)) (affSph l y z) ≤ δ)
    (hC : ∀ a b : K, sdist a.1 b.1 ≤ δ → sdist (F a) (F b) ≤ θ / 2) (hθ : 0 < θ) (x : K) :
    sdist ((obs u c1).1 x) ((obs w c0).1 x) < θ := by
  have hex : exchange (x : Sph) ∈ closure half := N7_3Pocket.exchange_mem_closure_half x.2
  have e1 : (obs u c1).1 x = N42_1ChartRead.eval F (H (affSph m b (exchange x))) := by
    refine (N42_1RecordOperations.compCode_eq (F := N7_3Pocket.wallChartAt .right 1 c1)
      (G := N8_2From73.exCode) (fun x => N7_3Pocket.exchange_mem_closure_half x.2) x).trans ?_
    exact hch1 ⟨exchange x, hex⟩
  have e2 : (obs w c0).1 x = N42_1ChartRead.eval F (affSph l y (exchange x)) := by
    refine (N42_1RecordOperations.compCode_eq (F := N7_3Pocket.wallChartAt .right 1 c0)
      (G := N8_2From73.exCode) (fun x => N7_3Pocket.exchange_mem_closure_half x.2) x).trans ?_
    exact hch0 ⟨exchange x, hex⟩
  rw [e1, e2]
  have hw1 : affSph m b (exchange x) ∈ closure half := affSph_mem hm hex
  have hw0 : affSph l y (exchange x) ∈ closure half := affSph_mem hl hex
  have hHw : H (affSph m b (exchange x)) ∈ closure half := hmaps hw1
  have h3 := hC ⟨_, hHw⟩ ⟨_, hw0⟩ (h2 _ hex)
  rw [show N42_1ChartRead.eval F (H (affSph m b (exchange x))) = F ⟨_, hHw⟩ from dif_pos hHw,
    show N42_1ChartRead.eval F (affSph l y (exchange x)) = F ⟨_, hw0⟩ from dif_pos hw0]
  linarith

/-! ## Closeness -/

set_option maxHeartbeats 800000 in
theorem obs_close_of (hC : ∃ C : ℝ, 1 ≤ C ∧ FarChartData C) {k : ℝ} {w : Wall} (hw : w.valid)
    (htop : w.top < 0) {θ : ℝ} (hθ : 0 < θ)
    (hL : ∀ z : CodedCursor, CodeGeom k w z → lastConn z → LastChartData w z) :
    ∃ T : ℕ → Set C(K,Sph), (∀ N, MeasurableSet (T N)) ∧ Monotone T ∧
      (∀ z : CodedCursor, CodeGeom k w z → lastConn z → ∃ N, z.1 ∈ T N) ∧
      ∀ N, ∃ R : ℝ, 0 < R ∧ ∀ (z : CodedCursor) (c ξ : ℝ) (q : Curve), CodeGeom k w z → lastConn z →
        z.1 ∈ T N → 0 < c → (∀ i, w.pos i < c) → FarCurve R ξ q →
        N42_1ChartRead.eval z.1 (realPt ξ) = realPt (-c) →
        Close θ (obs (w.changeTop c) (z.2.2.2.join (mapCurve z.1 q)))
          (obs w (z.2.2.2.join (mapCurve z.1 (alongRay .left)))) := by
  obtain ⟨C, hC1, hFar⟩ := hC
  refine ⟨chartSet w θ, measurableSet_chartSet w θ, monotone_chartSet w θ,
    fun z hz hl => exists_mem_chartSet w hθ (hL z hz hl), fun N => ?_⟩
  set n : ℝ := (N : ℝ) with hn
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  set δ : ℝ := 1 / (n + 1) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  obtain ⟨η1, hη1, huni⟩ := affSph_uniform (m1 := δ / 2) (M := n + 1) (ε := δ / 2)
    (by positivity) (by positivity)
  set η : ℝ := min (min (1 / 2) (δ / 4)) (min (θ * δ ^ 2 / (13 * (n + 1))) (η1 / 3)) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη2 : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hηθ : η ≤ θ * δ ^ 2 / (13 * (n + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hηu : η ≤ η1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hηn : 12 * η * (n + 1) < θ * δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hηθ
    have : 0 < θ * δ ^ 2 := by positivity
    linarith
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  set R : ℝ := C * ((n + 1) * (n + 2) / η) + C * (n + 2) + C * ((n + 1) / θ) + C * (2 / δ) +
    C + n + 1 with hR
  have p1' : 0 ≤ C * ((n + 1) * (n + 2) / η) := by positivity
  have p2 : 0 ≤ C * (n + 2) := by positivity
  have p3 : 0 ≤ C * ((n + 1) / θ) := by positivity
  have p4 : 0 ≤ C * (2 / δ) := by positivity
  have hR0 : 0 < R := by rw [hR]; linarith
  have hCR : C ≤ R := by rw [hR]; linarith
  have hnR : n < R := by rw [hR]; linarith
  have hRη : C * (n + 1) * (n + 2) / R ≤ η := by
    have h1 : C * ((n + 1) * (n + 2) / η) ≤ R := by rw [hR]; linarith
    have h2 : C * (n + 1) * (n + 2) ≤ R * η := by
      have h3 := mul_le_mul_of_nonneg_right h1 hη0.le
      have e : C * ((n + 1) * (n + 2) / η) * η = C * (n + 1) * (n + 2) := by
        field_simp
      rwa [e] at h3
    rw [div_le_iff₀ hR0]
    linarith
  have hRn : n + 2 ≤ R / C := by
    have h1 : C * (n + 2) ≤ R := by rw [hR]; linarith
    rw [le_div_iff₀ hC0]
    linarith
  have hRθ : (n + 1) / θ < R / C := by
    have h1 : C * ((n + 1) / θ) < R := by rw [hR]; linarith
    rw [lt_div_iff₀ hC0]
    linarith
  have hRδ : C / R ≤ δ / 2 := by
    have h1 : C * (2 / δ) ≤ R := by rw [hR]; linarith
    have h2 : C * 2 ≤ R * δ := by
      have h3 := mul_le_mul_of_nonneg_right h1 hδ0.le
      have e : C * (2 / δ) * δ = C * 2 := by field_simp
      rwa [e] at h3
    rw [div_le_iff₀ hR0]
    linarith
  refine ⟨R, hR0, fun z c ξ q hz hlc hzT hc hwc hq hξc => ?_⟩
  obtain ⟨l, y, σ, hl, hy, h0, h1, hpole, hfin, hreal, hσm, hσc, hσt, hσ0, hσ, hpast, hch0,
    ⟨v0, hv0, hd0, S, hE0'⟩, hch⟩ := hL z hz hlc
  obtain ⟨m, b, hm, hb, hHb, hHmb, hch1⟩ := hch R ξ q hR0 hq
  obtain ⟨hmaps, hclose, hHfin, ⟨h, hhm, hhc, hHh, hhb⟩, φ, r1, hr1, hφm, hφc, hφ0, hφ1, hHφ,
    hφb, hae⟩ := hFar R ξ q hCR hq
  obtain ⟨hzA, hzB, hzC, hzE⟩ := hzT
  set F := z.1 with hF
  set f : Sph → Sph := N42_1ChartRead.eval F with hf
  set H : Sph → Sph := (incident q 1).chart with hH
  have hξR : ξ < -R := hq.1
  have hnξ : n < -ξ := by linarith
  have hξ0 : 0 ≤ -ξ := by linarith
  -- bounds on the data of the past chart
  have hyn : y < n := by
    by_contra hcon
    have h2 := (hzA y (not_lt.1 hcon)).1
    rw [h0, CurveBorel.sdist_self] at h2
    linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have hlyn : l + y < n := by
    by_contra hcon
    have h2 := (hzA (l + y) (not_lt.1 hcon)).2
    rw [h1, CurveBorel.sdist_self] at h2
    linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have hln : l < n := by linarith
  have hδl : δ < l := by
    by_contra hcon
    have h2 := hzB (l + y) y (by rw [add_sub_cancel_right, abs_of_pos hl]; exact not_lt.1 hcon)
    rw [h0, h1, CurveBorel.sdist_self, CurveBorel.sdist_self, add_zero] at h2
    linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have hposle : ∀ e ∈ w.steps, e.1 ≤ posSum w := by
    intro e he
    refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem he)
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 he'
    exact hj ▸ (hw.2 j).le
  have hσn : posSum w + 1 ≤ σ n := by
    have h2 := hzE n le_rfl
    change f (realPt (-n)) ∈ farSet (posSum w + 1) at h2
    rw [hσ n hn0] at h2
    obtain ⟨x, hx, e⟩ := eq_realPt_of_mem_farSet h2 (realPt_ne_pole _)
    have := realPt_injective' e
    linarith
  have hσ_nonneg : ∀ t, 0 ≤ t → 0 ≤ σ t := fun t ht =>
    hσ0.trans (hσm.monotoneOn self_mem_Ici (mem_Ici.2 ht) ht)
  have hσξ : σ (-ξ) = c := by
    have h2 := hσ (-ξ) hξ0
    rw [neg_neg] at h2
    have h3 := realPt_injective' (hξc.symm.trans h2)
    linarith
  -- bounds on the data of the far chart
  have hh0 : h 0 = 0 := by
    have h2 := hhb 0 le_rfl (by linarith)
    simpa using h2
  have hhby : h b = y := realPt_injective' ((hHh b hb).symm.trans hHb)
  have hhmb : h (m + b) = l + y := realPt_injective' ((hHh (m + b) (by linarith)).symm.trans hHmb)
  have hbig : ∀ x : ℝ, 0 ≤ x → x ≤ n + 1 → C * x * (1 + x) / R ≤ η := by
    intro x hx hxn
    refine le_trans ?_ hRη
    refine div_le_div_of_nonneg_right ?_ hR0.le
    have h2 : x * (1 + x) ≤ (n + 1) * (n + 2) :=
      mul_le_mul hxn (by linarith) (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hC0.le
    linarith
  have hhn : n < h (n + 1) := by
    have h2 := (hhb (n + 1) (by linarith) (by linarith)).trans (hbig _ (by linarith) le_rfl)
    rw [abs_le] at h2
    linarith [h2.1]
  have hhlt : ∀ x : ℝ, 0 ≤ x → h x < n → x < n + 1 := by
    intro x hx hxn
    by_contra hcon
    have h2 := hhm.monotoneOn (mem_Ici.2 (by linarith : (0 : ℝ) ≤ n + 1)) (mem_Ici.2 hx)
      (not_lt.1 hcon)
    linarith
  have hbn : b < n + 1 := hhlt b hb (by rw [hhby]; exact hyn)
  have hmbn : m + b < n + 1 := hhlt (m + b) (by linarith) (by rw [hhmb]; exact hlyn)
  have hby : |b - y| ≤ η := by
    rw [← hhby, abs_sub_comm]
    exact (hhb b hb (by linarith)).trans (hbig b hb hbn.le)
  have hmbly : |m + b - (l + y)| ≤ η := by
    rw [← hhmb, abs_sub_comm]
    exact (hhb (m + b) (by linarith) (by linarith)).trans (hbig _ (by linarith) hmbn.le)
  have hml : |m - l| ≤ 2 * η := by
    have h2 := abs_le.1 hby
    have h3 := abs_le.1 hmbly
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hmδ : δ / 2 ≤ m := by linarith [(abs_le.1 hml).1]
  have hmn : m ≤ n + 1 := by linarith
  have hr1pos : 0 < r1 := lt_of_lt_of_le (by linarith : (0 : ℝ) < R / C) hr1
  have hn1r : n + 1 ≤ r1 := by linarith
  -- the two charts of the far map joined at the origin
  set Φ : ℝ → ℝ := fun x => φ (max x 0) - h (max (-x) 0) with hΦ
  have hΦpos : ∀ x, 0 ≤ x → Φ x = φ x := by
    intro x hx
    show φ (max x 0) - h (max (-x) 0) = φ x
    rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), hh0, sub_zero]
  have hΦneg : ∀ x, x ≤ 0 → Φ x = -(h (-x)) := by
    intro x hx
    show φ (max x 0) - h (max (-x) 0) = -(h (-x))
    rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), hφ0, zero_sub]
  have hHΦ : ∀ x, x ≤ r1 → H (realPt (-x)) = realPt (-(Φ x)) := by
    intro x hx
    rcases le_or_gt 0 x with h2 | h2
    · rw [hΦpos x h2]
      exact hHφ x ⟨h2, hx⟩
    · rw [hΦneg x h2.le, neg_neg]
      exact hHh (-x) (by linarith)
  have hΦm : StrictMonoOn Φ (Iic r1) := by
    intro x hx x' hx' hxx
    rcases le_or_gt x' 0 with h2 | h2
    · rw [hΦneg x (hxx.le.trans h2), hΦneg x' h2]
      exact neg_lt_neg (hhm (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) (by linarith))
    · rw [hΦpos x' h2.le]
      have h3 : 0 < φ x' := by
        have h4 := hφm ⟨le_rfl, hr1pos.le⟩ ⟨h2.le, hx'⟩ h2
        rwa [hφ0] at h4
      rcases le_or_gt 0 x with h5 | h5
      · rw [hΦpos x h5]
        exact hφm ⟨h5, hx⟩ ⟨h2.le, hx'⟩ hxx
      · rw [hΦneg x h5.le]
        have h6 := hhm (self_mem_Ici (a := (0 : ℝ))) (mem_Ici.2 (by linarith : (0 : ℝ) ≤ -x))
          (by linarith)
        rw [hh0] at h6
        linarith
  have hΦc : ContinuousOn Φ (Iic r1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact hφc.comp (continuous_id.max continuous_const).continuousOn
        (fun x hx => ⟨le_max_right _ _, max_le hx hr1pos.le⟩)
    · exact hhc.comp (continuous_neg.max continuous_const).continuousOn
        (fun x _ => mem_Ici.2 (le_max_right _ _))
  have hΦb : Φ (-b) = -y := by
    rw [hΦneg (-b) (neg_nonpos.2 hb), neg_neg, hhby]
  have hΦr1 : Φ r1 = -ξ := (hΦpos r1 hr1pos.le).trans hφ1
  set p1 : ℝ := (r1 + b) / m with hp1
  have hp1pos : 0 < p1 := div_pos (by linarith) hm
  set κ : ℝ → ℝ := fun a => (Φ (m * a - b) + y) / l with hκ
  have hmap : ∀ a, a ≤ p1 → m * a - b ≤ r1 := by
    intro a ha
    have h2 := mul_le_mul_of_nonneg_left ha hm.le
    have h3 : m * p1 = r1 + b := by rw [hp1]; field_simp
    linarith
  have hκm : StrictMonoOn κ (Icc 0 p1) := by
    intro a ha a' ha' haa
    have h2 := hΦm (hmap a ha.2) (hmap a' ha'.2)
      (sub_lt_sub_right (mul_lt_mul_of_pos_left haa hm) b)
    exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le h2 le_rfl) hl
  have hκc : ContinuousOn κ (Icc 0 p1) := by
    refine ContinuousOn.div_const (ContinuousOn.add ?_ continuousOn_const) _
    exact hΦc.comp (by fun_prop : Continuous fun a => m * a - b).continuousOn
      (fun a ha => hmap a ha.2)
  have hκ0 : κ 0 = 0 := by
    show (Φ (m * 0 - b) + y) / l = 0
    rw [mul_zero, zero_sub, hΦb, neg_add_cancel, zero_div]
  have hκp1 : κ p1 = (-ξ + y) / l := by
    show (Φ (m * p1 - b) + y) / l = _
    rw [show m * p1 - b = r1 by rw [hp1]; field_simp; ring, hΦr1]
  have hκl : ∀ a, l * κ a - y = Φ (m * a - b) := by
    intro a
    show l * ((Φ (m * a - b) + y) / l) - y = _
    field_simp
    ring
  -- the two charts on the left side
  set G0 : ℝ → Sph := fun a => f (realPt (-(l * a - y))) with hG0
  set G1 : ℝ → Sph := fun a => f (H (realPt (-(m * a - b)))) with hG1
  have hE0 : ∀ r, 0 < r → r ∉ S → open Classical in
      (if ∀ᶠ a in 𝓝 r, G0 a ∈ Side.left.physicalRay then w.val |(value (G0 r)).re| else 0) =
        v0.val r := hE0'
  have hrpc : Continuous fun a : ℝ =>
      (⟨realPt (-a), N4_5J.realPt_mem_closure _⟩ : K) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp continuous_neg)).subtype_mk _
  have hG1c : ∀ a, N7_3Pocket.wallChartAt .right 1
      (z.2.2.2.join (mapCurve F q)) ⟨realPt (-a), N4_5J.realPt_mem_closure _⟩ = G1 a := by
    intro a
    refine (hch1 ⟨realPt (-a), N4_5J.realPt_mem_closure _⟩).trans ?_
    show f (H (affSph m b (realPt (-a)))) = f (H (realPt (-(m * a - b))))
    rw [affSph_realPt, show m * -a + b = -(m * a - b) by ring]
  -- the far part of the unchanged wall
  have hfarval : ∀ r, (n + y) / l < r → r ∉ S → v0.val r = w.top := by
    intro r hr hrS
    have hr0 : 0 < r := lt_of_le_of_lt (div_nonneg (by linarith) hl.le) hr
    have hbig' : ∀ a, (n + y) / l < a → n < l * a - y := by
      intro a ha
      rw [div_lt_iff₀ hl, mul_comm a l] at ha
      linarith
    have hG0r : ∀ a, (n + y) / l < a → G0 a = realPt (-(σ (l * a - y))) ∧
        posSum w + 1 ≤ σ (l * a - y) := by
      intro a ha
      have h2 := hbig' a ha
      have h3 : 0 ≤ l * a - y := by linarith
      exact ⟨hσ _ h3, hσn.trans (hσm.monotoneOn (mem_Ici.2 hn0) (mem_Ici.2 h3) h2.le)⟩
    have hsum0 : 0 ≤ posSum w := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 he
      exact hj ▸ (hw.2 j).le
    have hyes : ∀ᶠ a in 𝓝 r, G0 a ∈ Side.left.physicalRay := by
      filter_upwards [Ioi_mem_nhds hr] with a ha
      obtain ⟨e1, e2⟩ := hG0r a ha
      rw [e1]
      exact left_mem_physicalRay (by linarith)
    have h2 := hE0 r hr0 hrS
    rw [if_pos hyes] at h2
    obtain ⟨e1, e2⟩ := hG0r r hr
    rw [← h2, e1, re_value_realPt, abs_neg, abs_of_nonneg (by linarith)]
    refine val_of_le_positions w.bottom fun e he => ?_
    linarith [hposle e he]
  obtain ⟨hv0pos, hv0top⟩ := steps_le_of_eventually_const hv0 hd0 S hfarval
  have hpos : ∀ e ∈ v0.steps, e.1 < κ p1 := by
    intro e he
    rw [hκp1]
    exact (hv0pos e he).trans_lt (div_lt_div_of_pos_right (by linarith) hl)
  have heq : ∀ a ∈ Ioo 0 p1, G1 a = G0 (κ a) := by
    intro a ha
    show f (H (realPt (-(m * a - b)))) = f (realPt (-(l * κ a - y)))
    rw [hκl, hHΦ _ (hmap a ha.2.le)]
  have hlt : ∀ r ∈ Ioo 0 p1, G1 r ∈ Side.left.physicalRay → |(value (G1 r)).re| < c := by
    intro r hr hray
    have hx1 : m * r - b < r1 := by
      have h2 := mul_lt_mul_of_pos_left hr.2 hm
      have h3 : m * p1 = r1 + b := by rw [hp1]; field_simp
      linarith
    have hPξ : Φ (m * r - b) < -ξ := hΦr1 ▸ hΦm hx1.le self_mem_Iic hx1
    have e : G1 r = f (realPt (-(Φ (m * r - b)))) := by
      show f (H (realPt (-(m * r - b)))) = _
      rw [hHΦ _ hx1.le]
    rcases le_or_gt 0 (Φ (m * r - b)) with h2 | h2
    · have h3 : G1 r = realPt (-(σ (Φ (m * r - b)))) := e.trans (hσ _ h2)
      rw [h3, re_value_realPt, abs_neg, abs_of_nonneg (hσ_nonneg _ h2), ← hσξ]
      exact hσm (mem_Ici.2 h2) (mem_Ici.2 hξ0) hPξ
    · rw [e] at hray ⊢
      refine (hpast _ h2 hray).trans_lt ?_
      rw [← hσξ]
      exact hσm self_mem_Ici (mem_Ici.2 hξ0) (by linarith)
  have hfar : ∀ r, p1 < r → ¬ ∀ᶠ a in 𝓝 r, G1 a ∈ Side.left.physicalRay := by
    intro r hr hev
    have hur1 : r1 < m * r - b := by
      have h2 := mul_lt_mul_of_pos_left hr hm
      have h3 : m * p1 = r1 + b := by rw [hp1]; field_simp
      linarith
    have h2 : ∀ᶠ a in 𝓝 r, H (realPt (-(m * a - b))) ∈ range realPt := by
      filter_upwards [hev] with a ha
      refine hreal _ (hmaps (N4_5J.realPt_mem_closure _)) ?_
      obtain ⟨x, -, e⟩ := ha
      exact ⟨x, e⟩
    have h3 : Tendsto (fun x : ℝ => (x + b) / m) (𝓝 (m * r - b)) (𝓝 r) := by
      have h4 : Tendsto (fun x : ℝ => (x + b) / m) (𝓝 (m * r - b))
          (𝓝 ((m * r - b + b) / m)) :=
        ((continuous_id.add continuous_const).div_const m).tendsto _
      rwa [show (m * r - b + b) / m = r by field_simp; ring] at h4
    have h4 : ∀ᶠ x in 𝓝 (m * r - b), H (realPt (-x)) ∈ range realPt := by
      refine (h3.eventually h2).mono fun x hx => ?_
      rwa [show m * ((x + b) / m) - b = x by field_simp; ring] at hx
    have h5 : ∀ᶠ x in 𝓝 (m * r - b), r1 < x ∧ ∀ᶠ y' in 𝓝 x,
        H (realPt (-y')) ∈ range realPt :=
      (show ∀ᶠ x in 𝓝 (m * r - b), r1 < x from Ioi_mem_nhds hur1).and h4.eventually_nhds
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h5
    have h6 := (ae_restrict_iff' measurableSet_Ioi).1 hae
    have h7 : volume U = 0 :=
      measure_mono_null (fun x (hx : x ∈ U) => show x ∈ {x | ¬ (x ∈ Ioi r1 →
        ¬ ∀ᶠ y' in 𝓝 x, H (realPt (-y')) ∈ range realPt)} from
        fun h8 => h8 (hU x hx).1 (hU x hx).2) (ae_iff.1 h6)
    exact (hUo.measure_pos volume ⟨_, hxU⟩).ne' h7
  have hG1cont : Continuous G1 :=
    ((N7_3Pocket.wallChartAt .right 1
      (z.2.2.2.join (mapCurve F q))).continuous.comp hrpc).congr hG1c
  have hG1pole : ∀ a, G1 a ≠ pole := fun a =>
    hfin _ (hmaps (N4_5J.realPt_mem_closure _)) (hHfin _)
  -- the two remaining walls
  have hrem : remOf w (z.2.2.2.join (mapCurve F (alongRay .left))) = v0 := by
    have hG0c : ∀ a, N7_3Pocket.wallChartAt .right 1
        (z.2.2.2.join (mapCurve F (alongRay .left)))
        ⟨realPt (-a), N4_5J.realPt_mem_closure _⟩ = G0 a := by
      intro a
      refine (hch0 ⟨realPt (-a), N4_5J.realPt_mem_closure _⟩).trans ?_
      show f (affSph l y (realPt (-a))) = f (realPt (-(l * a - y)))
      rw [affSph_realPt, show l * -a + y = -(l * a - y) by ring]
    refine remOf_eq_of_exposed hv0 hd0 hG0c ?_ (fun a => ?_) S hE0
    · exact ((N7_3Pocket.wallChartAt .right 1
        (z.2.2.2.join (mapCurve F (alongRay .left)))).continuous.comp hrpc).congr hG0c
    · exact hfin _ (N4_5J.realPt_mem_closure _) (realPt_ne_pole _)
  obtain ⟨v', hrem', hv'valid, hv'bot, hv'steps, hτ⟩ :=
    changed_rem (c := c) S hv0 hd0 htop hv0top hp1pos hκm hκc hκ0 hpos hG1c hG1cont hG1pole heq
      hE0 hlt hfar
  set τ : ℝ → ℝ := Function.invFunOn κ (Icc 0 p1) with hτdef
  -- the jumps are close
  have hjump : ∀ e ∈ v0.steps, |τ e.1 - e.1| < θ := by
    intro e he
    obtain ⟨a1, a2⟩ := hτ e he
    set t := τ e.1 with ht
    set x := m * t - b with hx
    have hx1 : x ≤ r1 := hmap t a1.2.le
    have hxb : -b ≤ x := by
      have := mul_pos hm a1.1
      linarith
    have hs : e.1 = (Φ x + y) / l := a2.symm
    have he0 : 0 ≤ e.1 := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 he
      exact (hi ▸ hv0.2 i : (0 : ℝ) < e.1).le
    have hPl : Φ x + y = l * e.1 := by rw [hs]; field_simp
    have hPn : Φ x + y ≤ n + y := by
      rw [hPl]
      have h2 := hv0pos e he
      rw [le_div_iff₀ hl] at h2
      linarith
    have hPy : 0 ≤ Φ x + y := by
      rw [hPl]
      exact mul_nonneg hl.le he0
    have hxn : x ≤ n + 1 := by
      by_contra hcon
      push Not at hcon
      have h2 := hΦm (mem_Iic.2 hn1r) (mem_Iic.2 hx1) hcon
      rw [hΦpos (n + 1) (by linarith)] at h2
      have h3 := (hφb (n + 1) (by linarith) (by linarith)).trans (hbig _ (by linarith) le_rfl)
      rw [abs_le] at h3
      linarith [h3.1]
    have hxP : |x - Φ x| ≤ η := by
      rcases le_or_gt 0 x with h2 | h2
      · rw [hΦpos x h2, abs_sub_comm]
        exact (hφb x h2 (by linarith)).trans (hbig x h2 hxn)
      · rw [hΦneg x h2.le, sub_neg_eq_add, add_comm,
          show h (-x) + x = h (-x) - -x by ring]
        have h3 : 0 ≤ -x := by linarith
        have h4 : -x ≤ n + 1 := by linarith
        exact (hhb (-x) h3 (by linarith)).trans (hbig _ h3 h4)
    have h2 := pos_close (l := l) (m := m) (y := y) (b := b) (x := x) (P := Φ x) hl hm hθ hδ0 hn0
      hxP hby hml hPy (by linarith) (by linarith) hmδ hδl.le hηn
    rw [show (x + b) / m = t by rw [hx]; field_simp; ring, ← hs] at h2
    exact h2
  refine ⟨?_, ?_⟩
  · refine fun x => chart_close (F := F) (H := H) (l := l) (y := y) (m := m) (b := b) (δ := δ)
      hl.le hm.le hch0 hch1 hmaps (fun w' hw' => ?_) (fun a a' haa => hzC a a' haa) hθ x
    refine (CurveBorel.sdist_triangle _ (affSph m b w') _).trans ?_
    have h3 : sdist (H (affSph m b w')) (affSph m b w') ≤ δ / 2 :=
      (hclose _ (affSph_mem hm.le hw')).trans hRδ
    have h4 : sdist (affSph m b w') (affSph l y w') ≤ δ / 2 := by
      refine huni m b l y _ ⟨hmδ, hmn⟩ ⟨hb, hbn.le⟩ ⟨by linarith, by linarith⟩
        ⟨hy, by linarith⟩ ?_ ?_
      · linarith
      · linarith
    linarith
  · show WallClose θ (remOf (w.changeTop c) (z.2.2.2.join (mapCurve F q)))
      (remOf w (z.2.2.2.join (mapCurve F (alongRay .left))))
    rw [hrem, hrem']
    have hlen : (v0.steps.map fun e => (τ e.1, e.2)).length = v0.steps.length :=
      List.length_map _
    have hlast : v'.steps.getD v0.steps.length (0, 0) = (p1, -w.top) := by
      rw [hv'steps, List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self]
      rfl
    have hv0ne : ∀ e ∈ v0.steps, e.2 ≠ 0 := by
      intro e he
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 he
      exact hi ▸ hd0 i
    refine ⟨hv'valid, hv0, hv0top.trans_lt htop, hv0ne, ?_, hv'bot, fun j hj => ?_, ?_, ?_⟩
    · rw [hv'steps, List.length_append, hlen]
      rfl
    · have a1 : v0.steps.getD j (0, 0) = v0.steps[j] := List.getD_eq_getElem _ _ hj
      have a2 : v'.steps.getD j (0, 0) = (τ (v0.steps[j]).1, (v0.steps[j]).2) := by
        rw [hv'steps, List.getD_append _ _ _ _ (by rwa [hlen]),
          List.getD_eq_getElem _ _ (by rwa [hlen]), List.getElem_map]
      rw [a1, a2]
      exact ⟨rfl, hjump _ (List.getElem_mem hj)⟩
    · rw [hlast, hv0top]
    · rw [hlast]
      show θ⁻¹ < (r1 + b) / m
      rw [lt_div_iff₀ hm]
      have h2 : (n + 1) / θ < r1 := lt_of_lt_of_le hRθ hr1
      have h3 : θ⁻¹ * m ≤ (n + 1) / θ := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hmn (inv_nonneg.2 hθ.le)
      linarith

end IGBlueprint.Lib.N8_2Arc
