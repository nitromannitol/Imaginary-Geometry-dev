import IGBlueprint.Lib.N10_9FinGate

/-!
# Node 10.9: open patterns of three ordered times

`Occ f O`: at three ordered times the values of `f` are in the open set `O`. The property does not depend on
the clock (`occ_map`), and is read off the times of a stage, also after a cut (`occ_stage`, `occ_rest`).
`measurableSet_occ`: measurability on the stages.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open InteractingSLE (IsGeneratingTrace)
open IGBlueprint.Lib.StrongMarkov (rpathAt rpathAt_eq_rpath ctrace_eq)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N10_6Fin (Gd measurableSet_Gd)
open IGBlueprint.Lib.N10_8Fin (Full)
open IGBlueprint.Lib.N8_2Fin (Pre rpath_cuts)
open IGBlueprint.Lib.N4_3Rep (Phi Phi_mono Phi_surj eq_of_clock_eq clock_nonneg clock_zero clock_mono)

local notation "I" => unitInterval

/-- Three points of the sphere. -/
abbrev Tr := Sph × Sph × Sph

/-- The pattern `O` occurs at three ordered times. -/
def Occ (f : I → Sph) (O : Set Tr) : Prop := ∃ s u t : I, s ≤ u ∧ u ≤ t ∧ (f s, f u, f t) ∈ O

theorem occ_time {f g : I → Sph} {φ : I → I} (hm : Monotone φ) (hs : Function.Surjective φ)
    (h : ∀ x, g (φ x) = f x) (O : Set Tr) : Occ g O ↔ Occ f O := by
  constructor
  · rintro ⟨s, u, t, h1, h2, h3⟩
    choose σ hσ using hs
    have hσm : Monotone σ := fun a b hab => by
      by_contra hn
      have h4 := hm (not_le.1 hn).le
      rw [hσ, hσ] at h4
      have := le_antisymm hab h4
      subst this
      exact hn le_rfl
    refine ⟨σ s, σ u, σ t, hσm h1, hσm h2, ?_⟩
    rw [← h, ← h, ← h, hσ, hσ, hσ]; exact h3
  · rintro ⟨s, u, t, h1, h2, h3⟩
    exact ⟨φ s, φ u, φ t, hm h1, hm h2, by rw [h, h, h]; exact h3⟩

/-- **The clock of a raw curve.** -/
theorem raw_time (p : RawCurve) : ∃ φ : I → I, Monotone φ ∧ Function.Surjective φ ∧
    ∀ x, (Curve.ofRaw p).rep (φ x) = p x := by
  rcases (clock_nonneg p 1).lt_or_eq with h | h
  · refine ⟨Phi p, Phi_mono p, Phi_surj p h, fun x => ?_⟩
    have := N15_1.run_ofRaw_Phi h x
    rwa [N17_2Chart.run_coe] at this
  · refine ⟨id, monotone_id, Function.surjective_id, fun x => ?_⟩
    have hc : ∀ y, p y = p 0 := fun y => by
      refine (eq_of_clock_eq p (show (0 : I) ≤ y from y.2.1) ?_).symm
      rw [clock_zero]
      exact le_antisymm (clock_nonneg p y) ((clock_mono p (show y ≤ (1 : I) from y.2.2)).trans h.symm.le)
    have h1 := N17_2Chart.rep_mem_trace (Curve.ofRaw p) x
    rw [N4_1.trace_ofRaw] at h1
    obtain ⟨y, hy⟩ := h1
    show (Curve.ofRaw p).rep x = p x
    rw [← hy, hc y, hc x]

theorem occ_raw (p : RawCurve) (O : Set Tr) : Occ (Curve.ofRaw p).rep O ↔ Occ p O := by
  obtain ⟨φ, h1, h2, h3⟩ := raw_time p
  exact occ_time h1 h2 h3 O

/-- **Patterns of an image curve.** -/
theorem occ_map {c : Curve} (hc : c.trace ⊆ closure half) {f : SphereMap} (hf : ContinuousOn f (closure half))
    (O : Set Tr) : Occ (c.map f).rep O ↔ Occ (f ∘ c.rep) O := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf, occ_raw]
  rfl

theorem occ_congr {f g : I → Sph} (h : ∀ x, f x = g x) (O : Set Tr) : Occ f O ↔ Occ g O := by
  rw [show f = g from funext h]

/-! ### The times of a stage -/

theorem raw_lt {d : Stage} (hg : d.generated) {u : I} (hu : (u : ℝ) < 1) :
    PathMeasurable.raw d u = pt (d.η ((u : ℝ) / (1 - u)).toNNReal) := by
  rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated hg)]
  unfold Stage.fromTime
  rw [ite_eq_left hu]

/-- **Patterns of the path of a complete stage.** -/
theorem occ_stage {d : Stage} (hg : d.generated) {O : Set Tr} (hO : IsOpen O) :
    Occ d.path.rep O ↔ ∃ s u t : ℝ≥0, s ≤ u ∧ u ≤ t ∧ (pt (d.η s), pt (d.η u), pt (d.η t)) ∈ O := by
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg), occ_raw]
  constructor
  · rintro ⟨s, u, t, h1, h2, h3⟩
    set p := PathMeasurable.raw d with hp
    have hc : Continuous fun r : I => (p (min s r), p (min u r), p (min t r)) := by fun_prop
    have h4 : Tendsto (fun r : I => (p (min s r), p (min u r), p (min t r))) (𝓝 1) (𝓝 (p s, p u, p t)) := by
      have := hc.tendsto 1
      rwa [min_eq_left (show s ≤ 1 from s.2.2), min_eq_left (show u ≤ 1 from u.2.2),
        min_eq_left (show t ≤ 1 from t.2.2)] at this
    have hne : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    obtain ⟨r, h5, h6⟩ := (((h4.eventually (hO.mem_nhds h3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio (1 : I) ∈ 𝓝[<] 1)).exists
    have hr1 : (r : ℝ) < 1 := h6
    have hlt : ∀ x : I, ((min x r : I) : ℝ) < 1 := fun x =>
      lt_of_le_of_lt (show ((min x r : I) : ℝ) ≤ r from min_le_right x r) hr1
    rw [raw_lt hg (hlt s), raw_lt hg (hlt u), raw_lt hg (hlt t)] at h5
    have hm : ∀ x y : I, x ≤ y → (((min x r : I) : ℝ) / (1 - (min x r : I))).toNNReal ≤
        (((min y r : I) : ℝ) / (1 - (min y r : I))).toNNReal := fun x y hxy => by
      have h7 : ((min x r : I) : ℝ) ≤ (min y r : I) := min_le_min_right r hxy
      refine Real.toNNReal_le_toNNReal ?_
      exact div_le_div₀ (min y r).2.1 h7 (by linarith [hlt y]) (by linarith)
    exact ⟨_, _, _, hm s u h1, hm u t h2, h5⟩
  · rintro ⟨s, u, t, h1, h2, h3⟩
    have key : ∀ x : ℝ≥0, PathMeasurable.raw d (N4_5ZF.par x) = pt (d.η x) := fun x => by
      rw [raw_lt hg (N4_5ZF.par_lt x)]
      congr 2
      show (((x : ℝ) / (1 + x)) / (1 - (x : ℝ) / (1 + x))).toNNReal = x
      have h0 : (0 : ℝ) < 1 + x := by positivity
      rw [show ((x : ℝ) / (1 + x)) / (1 - (x : ℝ) / (1 + x)) = x by field_simp; ring, Real.toNNReal_coe]
    have hm : ∀ x y : ℝ≥0, x ≤ y → N4_5ZF.par x ≤ N4_5ZF.par y := fun x y hxy => by
      show (x : ℝ) / (1 + x) ≤ (y : ℝ) / (1 + y)
      have h4 : (x : ℝ) ≤ y := hxy
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact ⟨_, _, _, hm s u h1, hm u t h2, by rw [key, key, key]; exact h3⟩

/-- A pattern in the values of a map is an open pattern on the closed half-plane. -/
theorem pull {Φ : SphereMap} (hΦ : ContinuousOn Φ (closure half)) {O : Set Tr} (hO : IsOpen O) :
    ∃ O' : Set Tr, IsOpen O' ∧ ∀ p ∈ closure half, ∀ q ∈ closure half, ∀ r ∈ closure half,
      ((p, q, r) ∈ O' ↔ (Φ p, Φ q, Φ r) ∈ O) := by
  have h1 : ContinuousOn (fun x : Tr => (Φ x.1, Φ x.2.1, Φ x.2.2)) (closure half ×ˢ closure half ×ˢ closure half) :=
    (hΦ.comp continuousOn_fst fun x hx => hx.1).prodMk
      ((hΦ.comp (continuousOn_fst.comp continuousOn_snd fun _ _ => mem_univ _) fun x hx => hx.2.1).prodMk
        (hΦ.comp (continuousOn_snd.comp continuousOn_snd fun _ _ => mem_univ _) fun x hx => hx.2.2))
  obtain ⟨O', hO', h2⟩ := _root_.continuousOn_iff'.1 h1 O hO
  refine ⟨O', hO', fun p hp q hq r hr => ?_⟩
  have h3 := Set.ext_iff.1 h2 (p, q, r)
  simp only [mem_inter_iff, mem_preimage, mem_prod, hp, hq, hr, and_self, and_true] at h3
  exact h3.symm

/-- **Patterns after a cut**, in the chart of the cut. -/
theorem occ_rest {w : Word} {a : Stage} (hF : Full w a) {T : ℝ≥0} (hT0 : 0 < T) {O : Set Tr} (hO : IsOpen O) :
    Occ (a.zipChart T ∘ (rpathAt w (fun _ => T) a).rep) O ↔
      ∃ s u t : ℝ≥0, T < s ∧ s ≤ u ∧ u ≤ t ∧ (pt (a.η s), pt (a.η u), pt (a.η t)) ∈ O := by
  have hP := Pre.of_facts hF.facts
  have hT := hF.lt T
  obtain ⟨d, hd⟩ := hP.exists_cuts hT0 hT
  have e1 : rpathAt w (fun _ => T) a = d.path := by
    rw [rpathAt_eq_rpath w T (Gd.cont hF.gd)]; exact rpath_cuts hF.facts hd
  obtain ⟨c, hc, hcW, hcη⟩ := hP.exists_full
  obtain ⟨c', hc', hcW', hcη'⟩ := hd.pre.exists_full
  obtain ⟨e, he, heW, heη⟩ := N8_2Fin.exists_rest hc hT0
  have hce : c'.η = e.η := by
    have hW : c'.W = e.W := by rw [hcW', hd.drv, heW, hcW]
    have h1 : IsGeneratingTrace c'.W ⊤ c'.η := hc'.2.1 ▸ hc'.1.1
    have h2 : IsGeneratingTrace e.W ⊤ e.η := he.2.1 ▸ he.1.1
    rw [← ctrace_eq (b := ⟨e.W, fun _ _ _ => 0, ⊤⟩) he.2.2.1.1 he.2.2.2 h2 rfl rfl,
      ← ctrace_eq (b := ⟨e.W, fun _ _ _ => 0, ⊤⟩) hc'.2.2.1.1 hc'.2.2.2 h1 hW.symm rfl]
  have hdl : d.life = ⊤ := by rw [hd.life, hF.life]; rfl
  have hkey : ∀ v : ℝ≥0, pt (a.η (T + v)) = a.zipChart T (pt (d.η v)) := by
    intro v
    rw [← hcη _ (hF.lt _).le, heη, ← hcη' v (by rw [hdl]; exact le_top), hce, N8_2Fin.zip_W hcW]
  have hm : ∀ v : ℝ≥0, pt (d.η v) ∈ closure half := fun v => hd.tail.1 (N4_5Q.mem_finiteTrace hd.pre.gen v)
  obtain ⟨O', hO', hOO⟩ := pull hd.cont hO
  have hr : ∀ x, d.path.rep x ∈ closure half := fun x => hd.tail.1 (N17_2Chart.rep_mem_trace _ x)
  have e2 : Occ (a.zipChart T ∘ d.path.rep) O ↔ Occ d.path.rep O' :=
    exists_congr fun s => exists_congr fun u => exists_congr fun t =>
      and_congr_right fun _ => and_congr_right fun _ => (hOO _ (hr s) _ (hr u) _ (hr t)).symm
  rw [e1, e2, occ_stage hd.pre.gen hO']
  constructor
  · rintro ⟨s, u, t, h1, h2, h3⟩
    rw [hOO _ (hm s) _ (hm u) _ (hm t), ← hkey, ← hkey, ← hkey] at h3
    -- the time `T` itself is approximated from above
    have hη : Continuous a.η := N2_5.continuous_eta_of_generated hF.facts.gen
    have h8 : Continuous fun r : ℝ≥0 => (pt (a.η (T + s + r)), pt (a.η (T + u + r)), pt (a.η (T + t + r))) := by
      have h9 : Continuous fun x : ℝ≥0 => pt (a.η x) := OnePoint.continuous_coe.comp hη
      exact (h9.comp (continuous_const.add continuous_id)).prodMk ((h9.comp (continuous_const.add continuous_id)).prodMk
        (h9.comp (continuous_const.add continuous_id)))
    have h9 := h8.tendsto 0
    simp only [add_zero] at h9
    obtain ⟨r, h10, h11⟩ := (((h9.eventually (hO.mem_nhds h3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[>] 0)).exists
    have h11 : 0 < r := h11
    exact ⟨_, _, _, lt_of_le_of_lt (le_add_of_nonneg_right zero_le) (lt_add_of_pos_right (T + s) h11),
      by gcongr, by gcongr, h10⟩
  · rintro ⟨s, u, t, h0, h1, h2, h3⟩
    have hu := h0.le.trans h1
    refine ⟨s - T, u - T, t - T, tsub_le_tsub_right h1 T, tsub_le_tsub_right h2 T, ?_⟩
    rw [hOO _ (hm _) _ (hm _) _ (hm _), ← hkey, ← hkey, ← hkey, add_tsub_cancel_of_le h0.le,
      add_tsub_cancel_of_le hu, add_tsub_cancel_of_le (hu.trans h2)]
    exact h3

/-- **Patterns between two times are measurable.** -/
theorem measurableSet_occ {T T' : Stage → ℝ≥0∞} (hT : Measurable T) (hT' : Measurable T') {O : Set Tr}
    (hO : IsOpen O) : MeasurableSet {a : Stage | a ∈ Gd ∧ ∃ s u t : ℝ≥0, T a < s ∧ s ≤ u ∧ u ≤ t ∧
      (t : ℝ≥0∞) < T' a ∧ (pt (a.η s), pt (a.η u), pt (a.η t)) ∈ O} := by
  have hAe : {a : Stage | a ∈ Gd ∧ ∃ s u t : ℝ≥0, T a < s ∧ s ≤ u ∧ u ≤ t ∧
      (t : ℝ≥0∞) < T' a ∧ (pt (a.η s), pt (a.η u), pt (a.η t)) ∈ O} =
      Gd ∩ ⋃ q : {q : ℚ × ℚ × ℚ // q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2},
        {a | T a < (((q.1.1 : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ∧ (((q.1.2.2 : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < T' a ∧
          (pt (a.η (q.1.1 : ℝ).toNNReal), pt (a.η (q.1.2.1 : ℝ).toNNReal), pt (a.η (q.1.2.2 : ℝ).toNNReal)) ∈ O} := by
    ext a
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    refine and_congr_right fun hG => ⟨?_, fun ⟨q, h1, h2, h3⟩ => ⟨_, _, _, h1,
      Real.toNNReal_le_toNNReal (Rat.cast_le.2 q.2.1), Real.toNNReal_le_toNNReal (Rat.cast_le.2 q.2.2), h2, h3⟩⟩
    rintro ⟨s, u, t, h0, h1, h2, h3, h4⟩
    have hη : Continuous a.η := N2_5.continuous_eta_of_generated (Gd.gst hG).1
    have hp : Continuous fun x : ℝ => pt (a.η x.toNNReal) :=
      OnePoint.continuous_coe.comp (hη.comp continuous_real_toNNReal)
    have hev : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 ((s : ℝ), (u : ℝ), (t : ℝ)), T a < ((x.1.toNNReal : ℝ≥0) : ℝ≥0∞) ∧
        ((x.2.2.toNNReal : ℝ≥0) : ℝ≥0∞) < T' a ∧
        (pt (a.η x.1.toNNReal), pt (a.η x.2.1.toNNReal), pt (a.η x.2.2.toNNReal)) ∈ O := by
      have c1 : Continuous fun x : ℝ × ℝ × ℝ => ((x.1.toNNReal : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_fst)
      have c2 : Continuous fun x : ℝ × ℝ × ℝ => ((x.2.2.toNNReal : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.continuous_coe.comp (continuous_real_toNNReal.comp (continuous_snd.comp continuous_snd))
      have c3 : Continuous fun x : ℝ × ℝ × ℝ =>
          (pt (a.η x.1.toNNReal), pt (a.η x.2.1.toNNReal), pt (a.η x.2.2.toNNReal)) :=
        (hp.comp continuous_fst).prodMk ((hp.comp (continuous_fst.comp continuous_snd)).prodMk
          (hp.comp (continuous_snd.comp continuous_snd)))
      refine (c1.continuousAt.eventually (lt_mem_nhds (by simpa using h0))).and
        ((c2.continuousAt.eventually (gt_mem_nhds (by simpa using h3))).and
          (c3.continuousAt.eventually (hO.mem_nhds (by simpa using h4))))
    obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q₁, a1, a2⟩ := exists_rat_btwn (show (s : ℝ) < s + δ / 3 by linarith)
    obtain ⟨q₂, b1, b2⟩ := exists_rat_btwn (show (u : ℝ) + δ / 3 < u + 2 * δ / 3 by linarith)
    obtain ⟨q₃, d1, d2⟩ := exists_rat_btwn (show (t : ℝ) + 2 * δ / 3 < t + δ by linarith)
    have h1' : (s : ℝ) ≤ u := h1
    have h2' : (u : ℝ) ≤ t := h2
    refine ⟨⟨(q₁, q₂, q₃), by exact_mod_cast (show (q₁ : ℝ) ≤ q₂ by linarith), by exact_mod_cast (show (q₂ : ℝ) ≤ q₃ by linarith)⟩, ?_⟩
    refine h6 (y := ((q₁ : ℝ), (q₂ : ℝ), (q₃ : ℝ))) ?_
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  rw [hAe]
  refine measurableSet_Gd.inter (MeasurableSet.iUnion fun q => ?_)
  refine (measurableSet_lt hT measurable_const).inter ((measurableSet_lt measurable_const hT').inter ?_)
  have hm : ∀ x : ℝ≥0, Measurable fun a : Stage => pt (a.η x) := fun x =>
    PathMeasurable.measurable_pt.comp (PathMeasurable.measurable_eta_at _)
  have := PathMeasurable.sph_borel
  have := CurveBorel.sph_secondCountable
  exact ((hm _).prodMk ((hm _).prodMk (hm _))) hO.measurableSet

end IGBlueprint.Lib.N10_9Fin
