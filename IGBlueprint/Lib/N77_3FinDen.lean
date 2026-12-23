import IGBlueprint.Lib.N77_3FinCov
import IGBlueprint.Lib.N77_3FinPas
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N5_4FirstVisit
import IGBlueprint.Lib.N42_4FinStr

/-!
# Node 77.3: the stopped chord is a path of the setting

`ae_way`: almost every chord, stopped at its first visit of a closed set, is a `Way`: its points on the line are limits of its
points in the half-plane. `ae_miss`: the chord does not hit a given point of the line above the critical weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem realPt_inj finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N42_1Fin (Reg)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => Icc (0 : ℝ) 1

variable {f : SphereMap} {U : Region} {c : Curve} {a : Stage} {w : Word} {k : ℝ}

theorem eta_cont (h : Reg w a) : Continuous fun t : ℝ≥0 => pt (a.η t) := OnePoint.continuous_coe.comp h.cont

/-- Times in the half-plane near every time. -/
theorem times_dense (h : Reg w a) {T u : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) (hu : u ≤ T) :
    u ∈ closure {r : ℝ≥0 | r ≤ T ∧ a.η r ∈ IGBlueprint.H} := by
  refine mem_closure_iff.2 fun O hO huO => ?_
  have h3 : u ∈ closure (Ioo 0 T) := by rw [closure_Ioo h0.ne]; exact ⟨zero_le, hu⟩
  obtain ⟨s, hs, hs'⟩ := mem_closure_iff.1 h3 O hO huO
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds ((hO.inter isOpen_Ioo).mem_nhds ⟨hs, hs'⟩) ⟨0, hs'.1⟩
  obtain ⟨v, hv, hv'⟩ := N42_4Fin.strand_int h hl ((ENNReal.coe_le_coe.2 hs'.2.le).trans hT)
  have h4 := hl' ⟨hv.1, hv.2.le⟩
  exact ⟨v, h4.1, h4.2.2.le, hv'⟩

/-- A set of points of the path with all earlier points is dense near the line. -/
theorem den_of (h : Reg w a) {S : Set Sph} {T u : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) (hu : u ≤ T)
    (hS : ∀ r ≤ T, pt (a.η r) ∈ S) : pt (a.η u) ∈ closure (S ∩ half) := by
  refine closure_mono ?_ (image_closure_subset_closure_image (eta_cont h) (mem_image_of_mem _ (times_dense h h0 hT hu)))
  rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩
  exact ⟨hS r h1, mem_half.2 h2⟩

theorem den_seg (h : Reg w a) {T : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) : Den (a.segment T) := by
  intro p hp _ _
  obtain ⟨u, hu, rfl⟩ := (N10_7Fin.mem_seg h.gen).1 hp
  exact den_of h h0 hT hu fun r hr => (N10_7Fin.mem_seg h.gen).2 ⟨r, hr, rfl⟩

theorem den_path (h : Reg w a) (hl : a.life = ⊤) : Den a.path := by
  intro p hp _ hpp
  rcases N42_1Fin.path_pt h.gen hl hp with h1 | ⟨u, rfl⟩
  · exact absurd h1 hpp
  · exact den_of (T := u + 1) h (by positivity) (by rw [hl]; exact le_top) (by simp) fun r _ => N42_1Fin.mem_path h.gen r

/-- A path which visits `∞` ends there. -/
theorem life_pole (hg : a.generated) (h : pole ∈ a.path.trace) : a.life = ⊤ ∧ a.path.finish = pole := by
  have hl : a.life = ⊤ := by
    by_contra hl
    rw [N9_2Path.trace_path hg] at h
    obtain ⟨u, -, e⟩ := h
    unfold Stage.fromTime at e
    split_ifs at e
    · exact OnePoint.coe_ne_infty _ e
    · unfold Stage.endPoint at e
      rw [ite_eq_right hl] at e
      exact OnePoint.coe_ne_infty _ e
  refine ⟨hl, ?_⟩
  rw [N6_3Fin.path_finish_eq hg]; unfold Stage.endPoint; exact ite_eq_left hl

theorem through_clock (c : Curve) (V : Set Sph) : ∃ φ : ℝ → ℝ, MapsTo φ 𝕀 𝕀 ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t ∈ 𝕀, ∃ s ∈ 𝕀, φ s = t) ∧
    ∀ s ∈ 𝕀, (c.through V).run (φ s) = c.run (c.firstTime V * s) := by
  have hF : ContinuousOn (fun s => c.run (0 + (c.firstTime V - 0) * s)) 𝕀 :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, -, -, h1, h2, h3, h4, h5⟩ := N11_1FinFin.clock_exists hF
  refine ⟨φ, h1, h2, h3, h4, fun s hs => ?_⟩
  have h6 := h5 s hs
  have e : c.firstTime V * s = 0 + (c.firstTime V - 0) * s := by ring
  rw [e]; exact h6

theorem through_fin (c : Curve) (V : Set Sph) : (c.through V).finish = c.run (c.firstTime V) := by
  obtain ⟨φ, -, -, h1, -, h2⟩ := through_clock c V
  have := h2 1 ⟨zero_le_one, le_rfl⟩
  rwa [h1, mul_one] at this

theorem through_st (c : Curve) (V : Set Sph) : (c.through V).start = c.start := by
  obtain ⟨φ, -, h1, -, -, h2⟩ := through_clock c V
  have := h2 0 ⟨le_rfl, zero_le_one⟩
  rwa [h1, mul_zero] at this

theorem through_bef {V : Set Sph} (h0 : c.start ∉ V) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : (c.through V).run t ∉ V := by
  obtain ⟨φ, h1, -, h2, h3, h4⟩ := through_clock c V
  obtain ⟨s, hs, rfl⟩ := h3 t ⟨ht.1, ht.2.le⟩
  rw [h4 s hs]
  have hT := N15_3G1Cut.firstTime_mem c V
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => by rw [e, h2] at ht; exact lt_irrefl _ ht.2
  rcases hT.1.eq_or_lt with h5 | h5
  · rw [← h5, zero_mul]; exact h0
  · exact not_before ⟨mul_nonneg hT.1 hs.1, (mul_le_of_le_one_right hT.1 hs.2).trans hT.2⟩ (mul_lt_of_lt_one_right h5 hs1)

/-- **Almost every stopped chord is a path of the setting.** -/
theorem ae_way (hk : ordinary k) (hw : w.ready) (hf : ContinuousOn f (closure half)) (hU : IsClosed U)
    (h0 : f (pt 0) ∉ U) : ∀ᵐ X ∂chordal k w, f (X.through (closure half ∩ f ⁻¹' U)).finish ∈ U →
      Way f U (X.through (closure half ∩ f ⁻¹' U)) := by
  have hV := pre_closed hf hU
  set V := closure half ∩ f ⁻¹' U with hVd
  have h0V : pt 0 ∉ V := fun h => h0 h.2
  filter_upwards [stage_path hk hw (ok_ae hk hw hV h0V), N3_2.ae_trace hk.1 hw.1] with X hX hXc hfin
  obtain ⟨c, rfl, hc⟩ := hX
  have hsub : (c.path.through V).trace ⊆ closure half := (thr_sub _ _).trans hXc
  have hfV : (c.path.through V).finish ∈ V := ⟨hsub (finish_mem _), hfin⟩
  have hst : c.path.start ∉ V := by rw [hc.start]; exact h0V
  refine ⟨hsub, by rw [through_st, hc.start], ?_, hfin, fun t ht h => through_bef hst ht
    ⟨hsub ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, h⟩⟩
  by_cases hp : (c.path.through V).finish = pole
  · have h1 : pole ∈ c.path.trace := thr_sub _ V (hp ▸ finish_mem _)
    obtain ⟨hl, h2⟩ := life_pole hc.facts.gen h1
    have hT := N15_3G1Cut.firstTime_mem c.path V
    have h3 : c.path.firstTime V = 1 := hc.simple hT ⟨zero_le_one, le_rfl⟩ (by
      rw [← through_fin, hp]; exact h2.symm)
    have h4 : c.path.through V = c.path := by
      unfold Curve.through; rw [h3]; exact N1_1.part_zero_one _
    rw [h4]; exact den_path hc.reg hl
  · obtain ⟨T, h1, h2, h3, -⟩ := hc.visit hV h0V hfV hp
    rw [← h3]; exact den_seg hc.reg h1 h2

/-- A mark above the critical weight is not hit, not even at the end. -/
theorem ae_miss_site (hk : ordinary k) (hw : w.ready) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hs : x ∈ w.sites s)
    (hc : crit k < w.cum s |x|) : ∀ᵐ X ∂chordal k w, realPt x ∉ X.trace := by
  have h1 := stage_path hk hw ((N4_4.n4_4 k w s x hk hw hs hx hc).and (ok_ae hk hw isClosed_empty (notMem_empty _)))
  filter_upwards [h1] with X hX hmem
  obtain ⟨a, rfl, h4, ha⟩ := hX
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
  obtain ⟨t, ht, he⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = x := by
    by_cases hf : a.path.finish = realPt x
    · rw [N6_3Fin.path_finish_eq ha.facts.gen] at hf
      unfold Stage.endPoint at hf
      split_ifs at hf with hl
      · exact absurd hf.symm (OnePoint.coe_ne_infty _)
      · exact ⟨_, (ENNReal.coe_toNNReal hl).le, OnePoint.coe_injective hf⟩
    · obtain ⟨t, h1, h2⟩ := N8_1Fin.mem_trace_path ha.facts.gen hmem hf
      exact ⟨t, h1.le, OnePoint.coe_injective h2⟩
  have hc' : Continuous a.W := ha.facts.frozen.1
  have hg := ha.facts.gen
  have ht0 : 0 < t := pos_iff_ne_zero.2 fun h => hx0 (by
    rw [h, hg.1.1] at he; exact_mod_cast he.symm)
  obtain ⟨t', h5, h6⟩ := N5_2Fin.swallow_before hc' ha.facts.zero hx ht
    (N5_4.real_visit_not_exposed hg hc' ha.facts.zero ht0 ht he)
  rcases h5.eq_or_lt with rfl | h5
  · exact h4 _ h6 he
  · obtain ⟨h7, h8⟩ := N2_8.swallow_record hg.1 hc' ha.facts.zero ha.reg.inj hx h6
    obtain ⟨s', h9⟩ := N2_8.exists_record hg.1 hc' ha.facts.zero ha.reg.inj ht0 ht (by rw [he]; simp)
    have hss : s' = s := N8_1Fin.mem_ray_unique (by simpa [he] using h9.2.1) hx
    subst hss
    have h10 := h9.2.2 t' h5 h7.1
    rw [he, Complex.ofReal_re, ← N8_1Fin.abs_of_ray hx, ← N8_1Fin.abs_of_ray h7.2.1] at h10
    linarith

/-- **The chord does not hit a given point above the critical weight.** -/
theorem ae_miss (hk : ordinary k) (hw : w.ready) {s : Side} {r : ℝ} (hr : 0 < r) (hc : crit k < w.cum s r) :
    ∀ᵐ X ∂chordal k w, realPt (s.sign * r) ∉ X.trace := by
  obtain ⟨ho, h2⟩ := N42_1Fin.ready_iff.1 hw
  cases s with
  | left =>
    have hx : -r < 0 := by linarith
    have e : Side.left.sign * r = -r := by simp [Side.sign]
    obtain ⟨n, hn, hlo, hhi⟩ := N15_3.exists_split (f := fun i => -w.xL i) (fun i j hij => neg_le_neg (ho.1 hij)) r
    have ha : ∀ i : Fin w.left.length, (i : ℕ) < n → -r ≤ w.xL i := fun i hi => by linarith [hlo i hi]
    have hb : ∀ i : Fin w.left.length, n ≤ (i : ℕ) → w.xL i ≤ -r := fun i hi => by linarith [hhi i hi]
    have h3 := N15_3.ordered_insL ho hn hx.le ha hb
    rw [← N15_3.chordal_insL hk.1 ho hn hx.le ha hb, e]
    refine ae_miss_site (s := .left) hk (N42_1Fin.ready_iff.2 ⟨h3, fun s => by rw [N15_3.cum_insL w hn]; exact h2 s⟩)
      (by simp [Side.ray, Side.sign]; exact hr) ⟨0, ?_⟩ (by rw [N15_3.cum_insL w hn, abs_neg, abs_of_pos hr]; exact hc)
    show (-r, (0 : ℝ)) ∈ (N15_3.insL w n (-r)).left
    exact (List.mem_insertIdx hn).2 (.inl rfl)
  | right =>
    have e : Side.right.sign * r = r := by simp [Side.sign]
    obtain ⟨n, hn, hlo, hhi⟩ := N15_3.exists_split ho.2.2.1 r
    have hb : ∀ i : Fin w.right.length, n ≤ (i : ℕ) → r ≤ w.xR i := fun i hi => (hhi i hi).le
    have h3 := N15_3.ordered_insR ho hn hr.le hlo hb
    rw [← N15_3.chordal_insR hk.1 ho hn hr.le hlo hb, e]
    refine ae_miss_site (s := .right) hk (N42_1Fin.ready_iff.2 ⟨h3, fun s => by rw [N15_3.cum_insR w hn]; exact h2 s⟩)
      (by simp [Side.ray, Side.sign]; exact hr) ⟨0, ?_⟩ (by rw [N15_3.cum_insR w hn, abs_of_pos hr]; exact hc)
    show (r, (0 : ℝ)) ∈ (N15_3.insR w n r).right
    exact (List.mem_insertIdx hn).2 (.inl rfl)

end IGBlueprint.Lib.N77_3Fin.Sup
