import IGBlueprint.Lib.N53_3FinKnC
import IGBlueprint.Lib.N53_3FinKnD
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N46_3FinJnt

/-!
# Node 53.3: the mean is read from the record

`knownStep_of : ArmEnd → KnownStep`. On a full set the mean is determined by the target, the time and the two marks of the view and the field outside:
on the target it is the harmonic function read from the view, outside it is the field, and the edge is thin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

theorem patch_apply {B B' : Window} {S T : PlaneField} (h : (⟨B, restrictField B S⟩ : Patch) = ⟨B', restrictField B' T⟩) {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points B) : S φ = T φ := by
  have e1 : B = B' := congrArg Patch.dom h
  subst e1
  have e2 : restrictField B S = restrictField B T := by injection h
  have e3 : asTest (⊤ : Window) (asTest B φ) = φ := by
    ext z
    rw [N2_3.asTest_val _ (subset_univ _), N2_3.asTest_val φ hφ]
  have h1 := N37_3.restrictField_apply (V := B) (U := ⊤) le_top S (asTest B φ)
  have h2 := N37_3.restrictField_apply (V := B) (U := ⊤) le_top T (asTest B φ)
  rw [e3] at h1 h2
  rw [← h1, ← h2, e2]

/-- Two charts of one domain agree, and so do their coordinate terms. -/
theorem chart_eq {U : Window} {o o' : OuterView} (h : normalizedDisk U o.time o.f) (h' : normalizedDisk U o'.time o'.f) {p : Seed} {ζ : ℂ} (hζ : ζ ∈ D) :
    localCoord o.f ζ = localCoord o'.f ζ ∧ tw o p ζ = tw o' p ζ := by
  obtain ⟨H, -, hH⟩ := N46_3Fin.exists_reads ζ hζ
  have e := (hH _ _ _ h).symm.trans (hH _ _ _ h')
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, e1, e2, e3⟩ := e
  refine ⟨e1, ?_⟩
  unfold tw
  rw [e2, e3]

/-- Two harmonic distributions with the same values are equal inside. -/
theorem inside_eq {U : Window} {S T : PlaneField} (hS : HarmonicDist S (points U)) (hT : HarmonicDist T (points U))
    (h : ∀ w ∈ points U, hvalue S w = hvalue T w) {φ : PlaneTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ points U) : S φ = T φ := by
  obtain ⟨f, f1, f2⟩ := hS
  obtain ⟨g, g1, g2⟩ := hT
  rw [f2 φ hφ, g2 φ hφ]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ points U
  · have h1 := h w hw
    rw [N26_2.hvalue_eq U.isOpen (subset_univ _) f1 f2 hw, N26_2.hvalue_eq U.isOpen (subset_univ _) g1 g2 hw] at h1
    simp only [h1]
  · have h0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h' => hw (hφ h')
    simp [h0]

/-- **The mean is read from the record.** -/
theorem knownStep_of (hA : ArmEnd) : KnownStep := by
  intro K G p z E i o M ho hM hd hr
  have := N42_4Fin.prob_wp E.sector
  set Q := (lowVisits K G p z).event (wpField p.r) i with hQ
  have hfQ : IsFiniteMeasure Q := by rw [hQ]; unfold ConeVisits.event; infer_instance
  set d := lowVisits K G p z with hdd
  let F : WPField p.r → (ℝ × ℝ × ℝ) × (N2_3.DiskIdx → Bool) × N2_3.PCode := fun h =>
    (((o h).time, (o h).w, (o h).v), N2_3.wcode (d.target h i), N2_3.pcode ⟨d.outside h i, restrictField (d.outside h i) (d.realField i h)⟩)
  have h1 : Recovers Q (record' d i) fun h => ((o h).time, (o h).w, (o h).v) := by
    refine Recovers.trans hd (rec_map (f := fun x : ℝ × ℝ × ℝ × (Sph → Sph) => (x.1, x.2.1, x.2.2.1)) (N34_5Fin.Recovers.meas hd) ?_)
    exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h2 := Recovers.trans (read_target hM) (rec_map (N34_5Fin.Recovers.meas (read_target hM)) N2_3.measurable_wcode)
  have h3 : Recovers Q (record' d i) fun h => N2_3.pcode ⟨d.outside h i, restrictField (d.outside h i) (d.realField i h)⟩ :=
    Recovers.trans hM.read (rec_map (N34_5Fin.Recovers.meas hM.read)
      (N2_3.measurable_pcode.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have h4 : Recovers Q (record' d i) F := Recovers.pair h1 (Recovers.pair h2 h3)
  refine Recovers.trans h4 ?_
  have hD := (disk_ae E ho).and ((edge_dim hA E i).and ((mean_sob E ho hM).and ((mean_outside E ho hM).and (hM.grow.and hr))))
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have : Nonempty PlaneField := ⟨0⟩
  refine N32_3Fin.recovers_std (N46_3Fin.std_wp (N42_4Fin.r_pos E.sector) _) (N34_5Fin.Recovers.meas h4) hM.green.1 hD ?_
  rintro x ⟨a1, a2, a3, a4, a5, a6⟩ y ⟨b1, -, b3, b4, b5, b6⟩ e
  have e1 : (o x).w = (o y).w := congrArg (fun q => q.1.2.1) e
  have e2 : (o x).v = (o y).v := congrArg (fun q => q.1.2.2) e
  have e3 : d.target x i = d.target y i := by
    have := congrArg (fun q => N2_3.wdec q.2.1) e
    simpa only [F, N2_3.wdec_wcode] using this
  have e4 : (⟨d.outside x i, restrictField (d.outside x i) (d.realField i x)⟩ : Patch) = ⟨d.outside y i, restrictField (d.outside y i) (d.realField i y)⟩ := by
    have := congrArg (fun q => N2_3.pdec q.2.2) e
    simpa only [F, N2_3.pdec_pcode] using this
  rw [← e3] at b1 b4 b5
  refine glue (d.target x i).isOpen a2 a3 b3 (fun φ hφ => ?_) fun φ hφ => ?_
  · refine inside_eq a5.1 b5.1 (fun w hw => ?_) hφ
    have c1 := (read_iff a1 a5.1 (mean_cont _)).1 a6
    have c2 := (read_iff b1 b5.1 (mean_cont _)).1 b6
    obtain ⟨ζ, hζ, rfl⟩ := (N46_3Fin.chart_conf a1).2.surjOn hw
    obtain ⟨c3, c4⟩ := chart_eq (p := p) a1 b1 hζ
    have c5 := c1 ζ hζ
    have c6 := c2 ζ hζ
    have c7 : (o x).mean (p.exteriorSeed K) ζ = (o y).mean (p.exteriorSeed K) ζ := by unfold OuterView.mean; rw [e1, e2]
    rw [← c3, ← c4, ← c7, ← c5] at c6
    linarith
  · rw [a4 φ hφ, b4 φ hφ]
    exact patch_apply e4 hφ

end IGBlueprint.Lib.N53_3Fin
