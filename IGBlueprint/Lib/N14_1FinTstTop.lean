import IGBlueprint.Lib.N10_9FinRes
import IGBlueprint.Lib.N10_6FinHit
import IGBlueprint.Lib.N10_9FinMd

/-!
# Node 14.1, uniqueness: a pattern far away, for a general word

`top_pat`: up to a small error the probability of a pattern which does not start in a large ball is bounded by the
probabilities of the pattern for the chords with two force points, in the charts after a cut in the ball.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N10_9Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N10_8Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ}

/-- The path of a rest lies in the closed half-plane. -/
theorem rest_half {w : Word} {a : Stage} (hF : Full w a) {T : Stage → ℝ≥0} (hT : 0 < T a) :
    (rpathAt w T a).trace ⊆ closure half := by
  have hP := N8_2Fin.Pre.of_facts hF.facts
  obtain ⟨d, hd⟩ := hP.exists_cuts hT (hF.lt _)
  have e1 : rpathAt w (fun _ => T a) a = d.path := by
    rw [rpathAt_eq_rpath w (T a) (Gd.cont hF.gd)]; exact N8_2Fin.rpath_cuts hF.facts hd
  rw [← rpathAt_congr w (T := fun _ => T a) (T' := T) rfl, e1]
  exact hd.tail.1

/-- **A pattern far away, for a general word.** -/
theorem top_pat (hk : ordinary k) {l r : List ℝ} (hl : -2 < l.sum) (hr : -2 < r.sum) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {w : Word}, w.hasWeights l r → w.legal → ∀ {η : ℝ}, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {Φ : SphereMap}, ContinuousOn Φ (closure half) → ∀ {O : Set Tr}, IsOpen O →
      ∀ {G : Curve → Prop}, (∀ᵐ c ∂chordal k w, G c) →
      (∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ → ∀ x ∈ O, x.1 ≠ Φ (pt z)) → ∀ {p : ℝ≥0∞},
      (∀ (a : Stage) (T : ℝ≥0), Full w a → G a.path → 0 < T → (∀ s ≤ T, ‖a.η s‖ ≤ ρ) →
        ∀ x y, comparableGaps ε x y →
          chordal k (.two l.sum r.sum x y) {c | Occ (Φ ∘ a.zipChart T ∘ c.rep) O} ≤ p) →
      chordal k w {c | Occ (Φ ∘ c.rep) O} ≤ p + ENNReal.ofReal η := by
  obtain ⟨ε, C₁, hε, hε8, hC₁, hcut⟩ := exists_cut hk.1 hl hr
  obtain ⟨C₂, c₂, hC₂, hc₂, htv⟩ := tv_two hk hl hr hε
  refine ⟨ε, hε, fun {w} hw hwl {η} hη => ?_⟩
  -- the scales
  obtain ⟨b, hb, hmarks⟩ : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ w.marks, |x| ≤ b := by
    obtain ⟨b, hb⟩ := ((N5_2Fin.finite_marks w).image fun x => |x|).bddAbove
    exact ⟨max b 1, by positivity, fun x hx => (hb ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨R, hR, hR1, hR2⟩ : ∃ R : ℝ, 2 ≤ R ∧ C₁ * R ^ (-(1 / 4 : ℝ)) ≤ η / 2 ∧ C₂ * R ^ (-c₂) ≤ η / 2 := by
    have h1 : Tendsto (fun R : ℝ => C₁ * R ^ (-(1 / 4 : ℝ))) atTop (𝓝 (C₁ * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num)).const_mul _
    have h2 : Tendsto (fun R : ℝ => C₂ * R ^ (-c₂)) atTop (𝓝 (C₂ * 0)) :=
      (tendsto_rpow_neg_atTop hc₂).const_mul _
    rw [mul_zero] at h1 h2
    obtain ⟨R, h3, h4, h5⟩ := ((eventually_ge_atTop 2).and ((h1.eventually_le_const (by positivity : 0 < η / 2)).and
      (h2.eventually_le_const (by positivity : 0 < η / 2)))).exists
    exact ⟨R, h3, h4, h5⟩
  have hR0 : 0 < R := by linarith
  refine ⟨R * b, by positivity, fun {Φ} hΦ {O} hO {G} hG hfar {p} H => ?_⟩
  obtain ⟨S, hS, hgood, hmiss⟩ := hcut w hw hwl.1 b R hb hmarks hR
  have hprob := isProbabilityMeasure_stageLaw' hk.1 hwl.1
  set μ := stageLaw k w with hμ
  have hesm := measurableSet_ES hS
  have hspec : ∀ a ∈ ES S, 0 < Tm S a ∧ (sI w b (Tm S a) a).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2) := fun a ha => by
    obtain ⟨h1, h2, h3, -⟩ := ES_spec hS ha
    exact hgood a ha.1 _ h1 h2 h3
  have hpos : ∀ a ∈ ES S, 0 < Tm S a := fun a ha => (hspec a ha).1
  have hbs : 0 < b * Real.sqrt R := mul_pos hb (Real.sqrt_pos.2 hR0)
  obtain ⟨O', hO', hOe⟩ := pull hΦ hO
  have hocc : ∀ {c : Curve}, c.trace ⊆ closure half → (Occ (Φ ∘ c.rep) O ↔ Occ c.rep O') := fun {c} hc =>
    exists_congr fun s => exists_congr fun u => exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
      (hOe _ (rep_mem hc s) _ (rep_mem hc u) _ (rep_mem hc t)).symm
  -- the event of the rest
  have hTm : Measurable fun a => ((Tm S a : ℝ≥0) : ℝ≥0∞) := (measurable_Tm hS).coe_nnreal_ennreal
  set A : Set Stage := {a : Stage | a ∈ N10_6Fin.Gd ∧ Oc (Tm S a) ⊤ O' a} with hAd
  have hA : MeasurableSet A := measurableSet_oc hTm measurable_const hO'
  have hcz : ∀ (a : Stage), a ∈ ES S → ∀ c : Curve, c.trace ⊆ closure half →
      (Occ (cz (cutM S a) ∘ c.rep) O' ↔ Occ (a.zipChart (Tm S a) ∘ c.rep) O') := fun a haE c hc => by
    have h1 := ES_spec hS haE
    rw [show cutM S a = a.segment (Tm S a) by rw [cutM_eq haE.1, h1.2.2.1]]
    exact occ_congr (fun x => cz_eq (Gd.gst haE.1) (hpos a haE) h1.1 (rep_mem hc x)) O'
  have hGa : ∀ᵐ a ∂μ, G a.path := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hwl.1) hG
  have hη0 : ∀ a, Full w a → ∀ t, pt (a.η t) ∈ closure half := fun a ha t => mem_closed.2 (ha.im t)
  have key : μ (ES S ∩ A) ≤ p + ENNReal.ofReal (η / 2) := by
    refine restart_le hk.1 hwl.1 hS hpos hA
      (P := fun x c => c.trace ⊆ closure half ∧ Occ (cz x ∘ c.rep) O') ?_ ?_
    · filter_upwards [ae_full hk hwl] with a hF haE
      have hc := rest_half hF (T := Tm S) (hpos a haE)
      have h1 := occ_rest hF (hpos a haE) hO'
      rw [rpathAt_congr w (T := fun _ => Tm S a) (T' := Tm S) rfl] at h1
      show (a ∈ N10_6Fin.Gd ∧ _) ↔ _
      rw [hcz a haE _ hc, h1, and_iff_right hc, and_iff_right haE.1]
      refine exists_congr fun s => exists_congr fun u => exists_congr fun t => ?_
      rw [ENNReal.coe_lt_coe]
      simp [ENNReal.coe_lt_top]
    · filter_upwards [ae_full hk hwl, hGa, ae_st hk.1 hwl.1 b] with a hF hGa hst haE
      obtain ⟨h1, h2, h3, -⟩ := ES_spec hS haE
      obtain ⟨hT0, hgp⟩ := hspec a haE
      have hb1 : ∀ s ≤ Tm S a, ‖a.η s‖ ≤ R * b := fun s hs => by
        have h5 := trace_cut haE.1 hb h1 hgp
        rw [show 2 * (R * b / 2) = R * b by ring] at h5
        have h6 := h5 (show a.η s ∈ (a.segment (Tm S a)).finiteTrace from (mem_seg hF.facts.gen).2 ⟨s, hs, rfl⟩)
        exact (mem_ball_zero_iff.1 h6).le
      obtain ⟨g1, g2, g3, g4⟩ := gaps_cut hε hbs hgp
      have hz := zp_stage (Gd.gst haE.1) hT0 h1
      have hΨ : ContinuousOn (Φ ∘ a.zipChart (Tm S a)) (closure half) := hΦ.comp hz.1.cont hz.1.maps
      obtain ⟨O'', hO'', hOe'⟩ := pull hΨ hO
      have hB : MeasurableSet {c : Curve | Occ c.rep O''} := measurableSet_occ_rep hO''
      have e1 : a.reword w (Tm S a) = wd w (sI w b (Tm S a) a).1 := by rw [reword_eq_wd, hst _ h1]
      have hsub : {c : Curve | c.trace ⊆ closure half ∧ Occ (cz (cutM S a) ∘ c.rep) O'} ⊆ {c : Curve | Occ c.rep O''} := by
        rintro c ⟨hc, h7⟩
        rw [hcz a haE c hc] at h7
        obtain ⟨s, u, t, h8, h9, h10⟩ := h7
        refine ⟨s, u, t, h8, h9, (hOe' _ (rep_mem hc s) _ (rep_mem hc u) _ (rep_mem hc t)).2 ?_⟩
        exact (hOe _ (hz.1.maps (rep_mem hc s)) _ (hz.1.maps (rep_mem hc u)) _ (hz.1.maps (rep_mem hc t))).1 h10
      refine (measure_mono hsub).trans ?_
      rw [e1]
      refine (htv _ (wd_weights hw _) (wd_ordered (sI_ordered hwl.1 b _ a)) b R _ _ hb hR hgp.1.le g3 g4
        (wd_left haE.1 hwl.1 hmarks _) (wd_right haE.1 hwl.1 hmarks _) _ hB).trans ?_
      refine add_le_add (le_trans (measure_mono_ae ?_) (H a _ hF hGa hT0 hb1 _ _ ⟨g1, g2, g3, g4⟩))
        (ENNReal.ofReal_le_ofReal hR2)
      filter_upwards [N3_2.ae_trace hk.1 (two_ordered g1 g2)] with c hc
      rintro ⟨s, u, t, h8, h9, h10⟩
      exact ⟨s, u, t, h8, h9, (hOe' _ (rep_mem hc s) _ (rep_mem hc u) _ (rep_mem hc t)).1 h10⟩
  -- the whole pattern
  have hm : MeasurableSet {c : Curve | Occ c.rep O'} := measurableSet_occ_rep hO'
  have h1 : chordal k w {c | Occ (Φ ∘ c.rep) O} ≤ μ {a | Occ a.path.rep O'} := by
    refine (measure_mono_ae (t := {c : Curve | Occ c.rep O'}) ?_).trans
      (le_of_eq (Measure.map_apply_of_aemeasurable (PathMeasurable.aemeasurable_path hk.1 hwl.1) hm))
    filter_upwards [N3_2.ae_trace hk.1 hwl.1] with c hc h
    exact (hocc hc).1 h
  have h2 : μ {a | Occ a.path.rep O'} ≤ μ ((ES S ∩ A) ∪ {a | a.life = ⊤ ∧ ¬ aliveHitE S a < a.life}) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_full hk hwl] with a hF h
    by_cases haE : a ∈ ES S
    · refine Or.inl ⟨haE, hF.gd, ?_⟩
      obtain ⟨s, u, t, h3, h4, h5⟩ := (occ_stage hF.facts.gen hO').1 h
      have h6 := (hOe _ (hη0 a hF s) _ (hη0 a hF u) _ (hη0 a hF t)).1 h5
      refine ⟨s, u, t, ?_, h3, h4, ENNReal.coe_lt_top, h5⟩
      refine ENNReal.coe_lt_coe.2 (lt_of_not_ge fun hs => ?_)
      obtain ⟨hT0, hgp⟩ := hspec a haE
      have h7 := trace_cut haE.1 hb (ES_spec hS haE).1 hgp
      rw [show 2 * (R * b / 2) = R * b by ring] at h7
      have h8 := h7 (show a.η s ∈ (a.segment (Tm S a)).finiteTrace from (mem_seg hF.facts.gen).2 ⟨s, hs, rfl⟩)
      exact hfar (a.η s) (hF.im s) (mem_ball_zero_iff.1 h8).le _ h6 rfl
    · exact Or.inr ⟨hF.life, fun h3 => haE ⟨hF.gd, h3⟩⟩
  refine h1.trans (h2.trans ((measure_union_le _ _).trans ((add_le_add key
    (hmiss.trans (ENNReal.ofReal_le_ofReal hR1))).trans (le_of_eq ?_))))
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end IGBlueprint.Lib.N14_1FinTst
