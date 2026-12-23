import IGBlueprint.Lib.ExtYuPocketLaw
import IGBlueprint.Lib.ExtWangWuLevelArc

/-!
# The path of the driver is the branch of the right chord in the pocket
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region IGBlueprint.Lib.N15_1
open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C

/-- The capacity reparametrization of an unbounded simple driven curve. -/
theorem proper_capTrace {γ : ℝ → ℂ} (hs : IsSegCurve γ) (hL : capLife γ = ⊤) :
    Supp9B.IsProperCurve (capTrace γ) := by
  have hγ := isDrivenCurve_of_isSegCurve hs
  have hlt : ∀ s : ℝ, ENNReal.ofReal s < capLife γ := fun s => by rw [hL]; exact ENNReal.ofReal_lt_top
  refine ⟨continuous_iff_continuousAt.2 fun s => hγ.continuousAt_capTrace (by rw [hL]; exact ENNReal.coe_lt_top),
    fun s t h => ?_, fun s => hs.2.2.1 (capInv_nonneg γ s), ?_⟩
  · have h1 := hs.2.1 (capInv_nonneg γ s) (capInv_nonneg γ t) h
    have h2 := (hγ.capInv_spec s.coe_nonneg (hlt s)).2
    rw [h1, (hγ.capInv_spec t.coe_nonneg (hlt t)).2] at h2
    exact (NNReal.coe_injective h2).symm
  · refine tendsto_atTop.2 fun M => ?_
    obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hs.2.2.2.2.1 M)
    filter_upwards [eventually_gt_atTop (capClock γ (max u₀ 0)).toNNReal] with s h1
    have h2 : capClock γ (max u₀ 0) < s := (Real.toNNReal_lt_iff_lt_coe (hγ.capClock_nonneg (le_max_right _ _))).1 h1
    have h3 := hγ.capInv_lt_capInv (hγ.capClock_nonneg (le_max_right _ _)) h2 (hlt s)
    rw [hγ.capInv_eq (le_max_right _ _)] at h3
    exact hu₀ _ ((le_max_left _ _).trans h3.le)

theorem range_capTrace {γ : ℝ → ℂ} (hs : IsSegCurve γ) : range (capTrace γ) = γ '' Ici 0 := by
  have hγ := isDrivenCurve_of_isSegCurve hs
  ext z
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨_, capInv_nonneg γ s, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨capClock γ u, hγ.capClock_nonneg hu⟩, ?_⟩
    show γ (capInv γ (capClock γ u)) = γ u
    rw [hγ.capInv_eq hu]

/-- **The path of the driver.** -/
theorem drvPath_eq {γ : ℝ → ℂ} (hs : IsSegCurve γ) (hL : capLife γ = ⊤) :
    FlowLineLaw.drvPath (segDriver γ) ⊤ = chordOf (proper_capTrace hs hL) := by
  have hγ := isDrivenCurve_of_isSegCurve hs
  have hp := proper_capTrace hs hL
  let a : Stage := { W := segDriver γ, V := fun _ _ _ => 0, life := ⊤, η := capTrace γ }
  have hg : a.generated := by
    have h1 := fun T : ℝ≥0 => hγ.isGeneratingTrace_of_capLife_eq_top hL T
    refine ⟨⟨(h1 0).1, hp.1.continuousOn, fun t _ => (h1 (t + 1)).2.2 t (ENNReal.coe_lt_coe.2 (lt_add_one t))⟩,
      fun t _ => hp.2.2.1 t, fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top), fun _ => ?_⟩
    exact OnePoint.tendsto_coe_infty.comp (by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.1 hp.2.2.2)
  have hc := hγ.continuous_segDriver_of_capLife_eq_top hL
  have h2 := N61_1.pathOf_killed ⟨[], []⟩ hg hc hγ.segDriver_spec.1
  rw [← ct_eq_chordOf, ← N5_2.path_eq_completedTrace (a := a) rfl, ← h2]
  refine StageMarkov.pathOf_congr ?_ rfl
  funext t
  show (if (t : ℝ≥0∞) < ⊤ then _ else (0:ℝ)) = if (t : ℝ≥0∞) < ⊤ then _ else (0:ℝ)
  simp only [ENNReal.coe_lt_top, ite_true]
  show StageLaw.frzPath 0 ⊤ (segDriver γ) t = segDriver γ t
  have hf : StageLaw.frzVal 0 ⊤ (segDriver γ) = segDriver γ := by
    funext r
    simp [StageLaw.frzVal]
  rw [StageLaw.frzPath_eq (by rw [hf]; exact hc), hf]

theorem range_path (γ : ℝ → ℂ) : range (fun t : ℝ≥0 => γ t) = γ '' Ici 0 := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s, s.coe_nonneg, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩

/-- A simple driven curve, read at the times in `[0,∞)`. -/
theorem proper_path {γ : ℝ → ℂ} (hs : IsSegCurve γ) : Supp9B.IsProperCurve (fun t : ℝ≥0 => γ t) := by
  have hγ := isDrivenCurve_of_isSegCurve hs
  refine ⟨continuousOn_univ.1 ?_, fun s t h => NNReal.coe_injective (hs.2.1 s.coe_nonneg t.coe_nonneg h),
    fun s => hs.2.2.1 s.coe_nonneg, hs.2.2.2.2.1.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)⟩
  exact hs.1.comp NNReal.continuous_coe.continuousOn fun s _ => s.coe_nonneg

/-- A chord is fixed by its range. -/
theorem chordOf_congr_range {γ γ' : ℝ≥0 → ℂ} (h : Supp9B.IsProperCurve γ) (h' : Supp9B.IsProperCurve γ')
    (h0 : γ 0 = 0) (h0' : γ' 0 = 0) (hr : range γ = range γ') : chordOf h = chordOf h' := by
  have a := chordOf_halfChord h h0
  have b := chordOf_halfChord h' h0'
  refine ExtWangWuLevel.curve_ext (chordOf_simple h) (chordOf_simple h') ?_ (a.1.trans b.1.symm)
    (a.2.1.trans b.2.1.symm)
  rw [← chordOf_finiteTrace h, ← chordOf_finiteTrace h'] at hr
  ext x
  rcases eq_or_ne x pole with rfl | hx
  · exact iff_of_true (pole_mem_chord h) (pole_mem_chord h')
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
    exact Set.ext_iff.1 hr z

/-- **The path of the driver is the curve.** -/
theorem drvPath_eq_path {γ : ℝ → ℂ} (hs : IsSegCurve γ) (hL : capLife γ = ⊤) :
    FlowLineLaw.drvPath (segDriver γ) ⊤ = chordOf (proper_path hs) := by
  rw [drvPath_eq hs hL]
  have hγ := isDrivenCurve_of_isSegCurve hs
  refine chordOf_congr_range _ _ (hγ.isGeneratingTrace_of_capLife_eq_top hL 0).1 ?_ ?_
  · simpa using hγ.zero
  · rw [range_capTrace hs, range_path]

/-- The code of a proper curve. -/
theorem codeCurve_proper {γ : ℝ≥0 → ℂ} (hγ : Supp9B.IsProperCurve γ) : codeCurve γ = chordOf hγ := by
  rw [codeCurve_eq hγ.1 hγ.2.2.2, ct_eq_chordOf]

variable {c : Curve} {L R : ℝ≥0 → ℂ} {p : Pocket}

/-- **The branch** in the pocket is the thread path. -/
theorem Pair.branch_eq (S : Pair c L R) (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞}
    (hT : Pair.Times R p e l) :
    p.branch (chordOf S.hR) = chordOf (proper_path (S.thread hp hs hT).isSegCurve) := by
  have Th := S.thread hp hs hT
  set γ := threadPath (pull p R) e l with hγ
  have hseg : IsSegCurve γ := Th.isSegCurve
  have hprop := proper_path hseg
  have hfol := S.follows hp hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := N6_6Branch.branch_geometry hp S.goodR.1 hfol
  have h0 : (fun t : ℝ≥0 => γ t) 0 = 0 := by simpa using (isDrivenCurve_of_isSegCurve hseg).zero
  have hch := chordOf_halfChord hprop h0
  refine ExtWangWuLevel.curve_ext h1 (chordOf_simple hprop) ?_ (h2.trans hch.1.symm) (h3.trans hch.2.1.symm)
  have hinj := hp.2.2.2.2.1.2
  have htr : (chordOf hprop).trace ⊆ closure half := hch.2.2
  -- the images under the chart agree
  have himg : p.chart '' (chordOf hprop).trace = ((chordOf S.hR).between p.entry p.exit).trace := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases chord_cases hprop hy with rfl | ⟨t, rfl⟩
      · exact (mem_between S.goodR.1 (S.follows_prec hT)).2
          ⟨S.follows_prec hT, (S.follows_prec hT).2.1, (S.follows_prec hT).2.1, le_rfl⟩
      · have ht : γ t ∈ γ '' Ici 0 := ⟨t, t.coe_nonneg, rfl⟩
        obtain ⟨u, hu, hut⟩ := ht
        rw [← hut]
        obtain ⟨g1, g2, -⟩ := Th.clkInv_spec (u := u)
        show p.chart (pt (pull p R (clkInv (pull p R) e l u))) ∈ _
        rw [(S.pull_spec hp hs hT g1 g2).2.1]
        exact (S.mem_between_R hT _).2 ⟨g1, g2.le⟩
    · intro hx
      have hpole : p.exit ∈ p.chart '' (chordOf hprop).trace := ⟨pole, pole_mem_chord hprop, rfl⟩
      have hx' := (mem_between S.goodR.1 (S.follows_prec hT)).1 hx
      rcases chord_cases S.hR hx'.1.2.1 with rfl | ⟨t, rfl⟩
      · rcases chord_cases S.hR (S.follows_prec hT).2.1 with h | ⟨t, h⟩
        · rwa [h] at hpole
        · rw [h] at hx'
          exact absurd hx'.2 (chord_not_precedes_pole S.hR t)
      · obtain ⟨g1, g2⟩ := (S.mem_between_R hT t).1 hx
        rcases g2.lt_or_eq with g2 | g2
        · have h6 : pull p R t ∈ range (fun t : ℝ≥0 => γ t) := by
            rw [range_path]
            exact ⟨_, ENNReal.toReal_nonneg, Th.path_eq g1 g2⟩
          obtain ⟨r, hr⟩ := h6
          exact ⟨_, pt_mem_chord hprop r, by
            rw [show γ r = pull p R t from hr]; exact (S.pull_spec hp hs hT g1 g2).2.1⟩
        · rwa [hT.exit t g2.symm] at hpole
  have hinj' := hinj.image_eq_image_iff h4 htr
  exact hinj'.1 (h5.trans himg.symm)

end IGBlueprint.Lib.ExtYu
