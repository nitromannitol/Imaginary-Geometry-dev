import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N8_2FinCutL
import IGBlueprint.Lib.N8_2FinOrg

/-!
# Node 10.3: the restart at a small time

`path_near`: when the driver is small up to a small time `t`, the path is close to the path after `t`.
`restart`: the mean at `y` and the mean over the positions of the marks at a small time `t` are close, up to
the probability that the driver is large before `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin (U ordered_U legal_U UC Pre Cuts Sm stt)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.StageMarkov (rpath)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k l r : ℝ} {y : ℝ × ℝ}

theorem path_near {Φ : Curve → ℝ≥0∞} (hΦ : UC Φ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
    ∀ {a d : Stage} {t : ℝ≥0}, Pre a → 0 < t → (t : ℝ≥0∞) < a.life → √(t : ℝ) ≤ r₀ →
      (∀ u : ℝ≥0, u ≤ t → |a.W u| ≤ r₀) → Cuts a t d → d.path.Simple →
      Φ a.path ≤ Φ d.path + ε ∧ Φ d.path ≤ Φ a.path + ε := by
  obtain ⟨δ, hδ, hΦδ⟩ := hΦ ε hε
  have hpi := Real.pi_pos
  set r₀ := min (1 / 2) (δ / (16 * Real.pi ^ 2)) with hr₀
  have hr0 : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hδr : 16 * Real.pi ^ 2 * r₀ ≤ δ := by
    have := min_le_right (1 / 2) (δ / (16 * Real.pi ^ 2))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨r₀, hr0, (min_le_left _ _).trans_lt (by norm_num), fun {a d t} ha ht htl htr hW hc hs => ?_⟩
  have h0 : d.path.start = pt 0 := hc.tail.2
  have e1 : d.path = (Curve.const (pt 0)).join (d.path.map (id : SphereMap)) := by
    rw [N61_1.map_id_curve, ← h0]
    exact (N7_3Fin.const_join hs).symm
  have h1 := N7_3Fin.map_facts hc.tail.1 hc.cont
  have hA : dist (a.segment t) (.const (pt 0)) ≤ Real.pi / 2 * (Real.pi * (32 * r₀)) := by
    refine N8_2Fin.dist_const_le (by positivity) fun q hq => ?_
    rw [N8_2Fin.segment_raw (N2_5.continuous_eta_of_generated ha.gen), N19_2.trace_ofRaw] at hq
    obtain ⟨u, rfl⟩ := hq
    refine (N8_2Fin.dist_pt_le _ 0).trans (mul_le_mul_of_nonneg_left ?_ hpi.le)
    rw [sub_zero]
    refine (N5_4.norm_eta_le ha.gen ha.cont ha.zero htl hW ?_).trans (by linarith)
    refine Real.toNNReal_le_iff_le_coe.2 ?_
    exact mul_le_of_le_one_right t.2 u.2.2
  have hB : dist (d.path.map (a.zipChart t)) (d.path.map (id : SphereMap)) ≤
      Real.pi / 2 * (Real.pi * (32 * r₀)) := by
    refine N8_2Fin.dist_map_le hc.cont continuousOn_id hc.tail.1 (by positivity) fun p hp => ?_
    exact (N8_2Fin.zip_near ha ht hW hp).trans (mul_le_mul_of_nonneg_left (by linarith) hpi.le)
  have hD : dist a.path d.path ≤ δ := by
    rw [hc.path, show dist ((a.segment t).join (d.path.map (a.zipChart t))) d.path =
      dist ((a.segment t).join (d.path.map (a.zipChart t)))
        ((Curve.const (pt 0)).join (d.path.map (id : SphereMap))) from congrArg _ e1]
    refine (CurveMeas.dist_join_le ?_ ?_).trans (max_le (hA.trans ?_) (hB.trans ?_))
    · rw [h1.1, h0]; exact hc.tip
    · rw [N61_1.map_id_curve, h0]; exact N42_1Fin.finish_const _
    · nlinarith
    · nlinarith
  exact ⟨hΦδ _ _ hD, hΦδ _ _ (by rw [dist_comm]; exact hD)⟩

theorem ae_stt (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {t : ℝ≥0}
    (ht : 0 < t) : ∀ᵐ a ∂stageLaw k (U l r y), 0 ≤ (stt t a).1 ∧ 0 ≤ (stt t a).2 := by
  filter_upwards [N8_2Fin.ae_QK hk.1 hl hr h1 h2 ht] with a ha using ⟨ha.1, ha.2.1⟩

/-- Means of the path after `t`. -/
theorem markov_both (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hy1 : 0 ≤ y.1) (hy2 : 0 ≤ y.2)
    {t : ℝ≥0} (ht : 0 < t) {F : Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, F (rpath (U l r y) t a) ∂stageLaw k (U l r y) =
      ∫⁻ a, V k l r F (stt t a) ∂stageLaw k (U l r y) ∧
    AEMeasurable (fun a => V k l r F (stt t a)) (stageLaw k (U l r y)) := by
  set w := U l r y with hw
  have hL : w.legal := legal_U hl hr hy1 hy2
  have hR := N5_2.ready_of_legal hL
  set L : Set Stage := {a | (t : ℝ≥0∞) < a.life} with hLd
  have hLae : ∀ᵐ a ∂stageLaw k w, a ∈ L := by
    filter_upwards [N7_2Fin.ae_facts hk hR] with a ha
    show (t : ℝ≥0∞) < a.life
    rw [ha.2.2.2.2.2 hL]; exact ENNReal.coe_lt_top
  have hres : (stageLaw k w).restrict L = stageLaw k w := Measure.restrict_eq_self_of_ae_mem hLae
  obtain ⟨hmk, hme⟩ := N8_2Fin.markov_lint hk.1 hL.1 ht (X := Unit) (Φ := fun _ => ())
    (fun S _ => by
      by_cases h : () ∈ S
      · rw [show (fun _ : Stage => ()) ⁻¹' S = univ from eq_univ_of_forall fun _ => h]
        exact @MeasurableSet.univ _ (N6_3.pastσ w t)
      · rw [show (fun _ : Stage => ()) ⁻¹' S = ∅ from eq_empty_of_forall_notMem fun _ => h]
        exact @MeasurableSet.empty _ (N6_3.pastσ w t)) measurable_const
    (ψ := fun p => F p.2) (hF.comp measurable_snd).aemeasurable
  rw [show (stageLaw k w).restrict {a | (t : ℝ≥0∞) < a.life} = stageLaw k w from hres] at hmk hme
  have key : ∀ᵐ a ∂stageLaw k w, ∫⁻ c, F c ∂N6_3.rker hk.1 w t a = V k l r F (stt t a) := by
    filter_upwards [N6_3.ae_rker hk.1 hL.1 ht, hLae] with a ha haL
    show ∫⁻ c, F c ∂_ = ∫⁻ c, F c ∂_
    rw [← ha haL, ← N8_2Fin.wd_U (y := y) t a]
    rfl
  exact ⟨hmk.trans (lintegral_congr_ae key), hme.congr key⟩

theorem markov0 (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hy1 : 0 ≤ y.1) (hy2 : 0 ≤ y.2)
    {t : ℝ≥0} (ht : 0 < t) {F : Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, F (rpath (U l r y) t a) ∂stageLaw k (U l r y) =
      ∫⁻ a, V k l r F (stt t a) ∂stageLaw k (U l r y) := (markov_both hk hl hr hy1 hy2 ht hF).1

theorem ae_rsimple (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hy1 : 0 ≤ y.1) (hy2 : 0 ≤ y.2)
    {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ a ∂stageLaw k (U l r y), (rpath (U l r y) t a).Simple := by
  have hm : MeasurableSet {c : Curve | ¬ c.Simple} := N4_5I.measurableSet_simple.compl
  have h1 := markov0 hk hl hr hy1 hy2 ht (F := {c : Curve | ¬ c.Simple}.indicator fun _ => 1)
    (measurable_const.indicator hm)
  have h2 : ∫⁻ a, V k l r ({c : Curve | ¬ c.Simple}.indicator fun _ => 1) (stt t a)
      ∂stageLaw k (U l r y) = 0 := by
    rw [← lintegral_zero (μ := stageLaw k (U l r y))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_stt hk hl hr hy1 hy2 ht] with a ha
    show ∫⁻ c, _ ∂_ = _
    rw [lintegral_indicator_const hm, one_mul]
    exact (ae_chord hk (legal_U hl hr ha.1 ha.2)).mono fun c hc => hc.2
  have hm' : Measurable fun a : Stage =>
      ({c : Curve | ¬ c.Simple}.indicator (fun _ => (1 : ℝ≥0∞))) (rpath (U l r y) t a) :=
    (measurable_const.indicator hm).comp (N6_3.measurable_rpath _ t)
  rw [h2, lintegral_eq_zero_iff hm'] at h1
  filter_upwards [h1] with a ha
  by_contra hn
  have h3 : ({c : Curve | ¬ c.Simple}.indicator (fun _ => (1 : ℝ≥0∞))) (rpath (U l r y) t a) = 0 := ha
  rw [indicator_of_mem (by exact hn)] at h3
  exact one_ne_zero h3

/-- **The restart at a small time.** -/
theorem restart (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞}
    (T : Test Φ M) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
    ∀ {y : ℝ × ℝ} {t : ℝ≥0}, 0 ≤ y.1 → 0 ≤ y.2 → 0 < t → √(t : ℝ) ≤ r₀ →
      V k l r Φ y ≤ ∫⁻ a, V k l r Φ (stt t a) ∂stageLaw k (U l r y) +
        (ε + M * stageLaw k (U l r y) (Sm r₀ t)ᶜ) ∧
      ∫⁻ a, V k l r Φ (stt t a) ∂stageLaw k (U l r y) ≤ V k l r Φ y +
        (ε + M * stageLaw k (U l r y) (Sm r₀ t)ᶜ) := by
  obtain ⟨r₀, h0, h1, hn⟩ := path_near T.uc hε
  refine ⟨r₀, h0, h1, fun {y t} hy1 hy2 ht htr => ?_⟩
  set w := U l r y with hw
  have hL : w.legal := legal_U hl hr hy1 hy2
  have hR := N5_2.ready_of_legal hL
  have hprob := N8_2Fin.isProb_stage hk.1 hL.1
  have hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤ := by
    filter_upwards [N7_2Fin.ae_facts hk hR] with a ha using ha.2.2.2.2.2 hL
  have h2 := markov0 hk hl hr hy1 hy2 ht T.meas
  have h3 : V k l r Φ y = ∫⁻ a, Φ a.path ∂stageLaw k w := by
    show ∫⁻ c, Φ c ∂(stageLaw k w).map Stage.path = _
    exact lintegral_map' T.meas.aemeasurable (PathMeasurable.aemeasurable_path hk.1 hL.1)
  have hrm : Measurable fun a => Φ (rpath w t a) := T.meas.comp (N6_3.measurable_rpath w t)
  have hpm : AEMeasurable (fun a : Stage => Φ a.path) (stageLaw k w) :=
    T.meas.comp_aemeasurable (PathMeasurable.aemeasurable_path hk.1 hL.1)
  have hS : MeasurableSet (Sm r₀ t)ᶜ := (N8_2Fin.measurableSet_sm r₀ t).compl
  have hi : ∫⁻ a, (ε + (Sm r₀ t)ᶜ.indicator (fun _ => M) a) ∂stageLaw k w =
      ε + M * stageLaw k w (Sm r₀ t)ᶜ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_const hS]
  have hmi : Measurable fun a => ε + (Sm r₀ t)ᶜ.indicator (fun _ => M) a :=
    measurable_const.add (measurable_const.indicator hS)
  -- pointwise
  have key : ∀ᵐ a ∂stageLaw k w,
      Φ a.path ≤ Φ (rpath w t a) + (ε + (Sm r₀ t)ᶜ.indicator (fun _ => M) a) ∧
      Φ (rpath w t a) ≤ Φ a.path + (ε + (Sm r₀ t)ᶜ.indicator (fun _ => M) a) := by
    filter_upwards [N8_2Fin.ae_stage hk hR, hlife, ae_rsimple hk hl hr hy1 hy2 ht] with a hF hal hsm
    have haL : (t : ℝ≥0∞) < a.life := by rw [hal]; exact ENNReal.coe_lt_top
    by_cases haS : a ∈ Sm r₀ t
    · obtain ⟨d, hd⟩ := (Pre.of_facts hF).exists_cuts ht haL
      have hds : d.path.Simple := N8_2Fin.rpath_cuts hF hd ▸ hsm
      rw [N8_2Fin.rpath_cuts hF hd, indicator_of_notMem (by simpa using haS), add_zero]
      exact hn (Pre.of_facts hF) ht haL htr (N8_2Fin.sm_bound h1 (Pre.of_facts hF).cont haS) hd hds
    · rw [indicator_of_mem (by simpa using haS)]
      exact ⟨(T.bdd _).trans (le_add_self.trans le_add_self), (T.bdd _).trans (le_add_self.trans le_add_self)⟩
  rw [h3, ← h2, ← hi]
  constructor
  · rw [← lintegral_add_left hrm]
    exact lintegral_mono_ae (key.mono fun a h => h.1)
  · rw [← lintegral_add_left' hpm]
    exact lintegral_mono_ae (key.mono fun a h => h.2)

end IGBlueprint.Lib.N10_3Fin
