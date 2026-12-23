import IGBlueprint.Lib.N77_3FinSpe

/-!
# Node 77.3: the chord of a ready word lands close to a middle path

`land`: step 2, `Land`, the beginning (`start_near`) and the rest (`rest_lands`) together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N13_2Fin (split_simple)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ}

theorem far_anti {R R' : ℝ} (h : R ≤ R') : far R' ⊆ far R :=
  compl_subset_compl.2 (image_mono (closedBall_subset_closedBall h))

/-- The end of a middle path lies near infinity. -/
theorem end_far {c : Curve} (hc : Middle c) (R : ℝ) : ∃ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc t 1, c.run u ∈ far R := by
  have h1 : ∀ᶠ u in 𝓝 (1 : ℝ), c.run u ∈ far R := ((N17_2Window.continuous_run c).tendsto 1).eventually
    ((far_open R).mem_nhds (by rw [show c.run 1 = pole from hc.1.2.1]; exact pole_far R))
  obtain ⟨ζ, hζ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨max (1 / 2) (1 - ζ / 2), ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩, fun u hu => h2 ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
  linarith [(le_max_right _ _).trans hu.1]

/-- A compact part of a path and an open set around it. -/
theorem part_room {c : Curve} {t : ℝ} {O : Set Sph} (hO : IsOpen O) (h : ∀ u ∈ Icc 0 t, c.run u ∈ O) :
    ∃ δ > 0, ∀ u ∈ Icc 0 t, ∀ p, dist p (c.run u) < δ → p ∈ O := by
  obtain ⟨δ, hδ, h1⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := t)).image (N17_2Window.continuous_run c)).exists_thickening_subset_open hO
    (image_subset_iff.2 h)
  exact ⟨δ, hδ, fun u hu p hp => h1 (mem_thickening_iff.2 ⟨_, ⟨u, hu, rfl⟩, hp⟩)⟩

/-- **Step 2.** -/
theorem land (hk : flowing k) : Land k := by
  intro w c V R₀ ε hw hc hV hVp hcV hfar₀ hε hall
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hcs := hc.2.1
  -- the outer disk
  obtain ⟨R₁, hR₁, hRb⟩ := far_small (O := ball pole (ε / 2 / Real.pi)) isOpen_ball (mem_ball_self (by positivity))
  set R := max R₁ R₀ with hRd
  have hR : 0 < R := hR₁.trans_le (le_max_left _ _)
  have hfR : far R ⊆ ball pole (ε / 2 / Real.pi) := (far_anti (le_max_left _ _)).trans hRb
  have hfar : ∀ (s : Side) (r : ℝ), R < r → crit k < w.cum s r ∧ (realPt (s.sign * r) ∈ V ∨ -2 < w.cum s r) := fun s r hr =>
    hfar₀ s r ((le_max_right _ _).trans_lt hr)
  obtain ⟨tR, htR, hend⟩ := end_far hc R
  have hhalf : ∀ u ∈ Ioo (0 : ℝ) 1, c.run u ∈ half := fun u hu => hc.2.2 ⟨u, hu, rfl⟩
  have hpole : ∀ u ∈ Icc (0 : ℝ) 1, c.run u = pole → u = 1 := fun u hu h =>
    hcs hu ⟨zero_le_one, le_rfl⟩ (h.trans hc.1.2.1.symm)
  -- the inner disk
  obtain ⟨ρ₁, -, hρ₁⟩ := far_small (O := (c.run '' Icc 0 tR)ᶜ)
    (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed.isOpen_compl (by
      rintro ⟨u, hu, h⟩
      have := hpole u ⟨hu.1, hu.2.trans htR.2.le⟩ h
      linarith [hu.2, htR.2])
  set ρ := max ρ₁ R + 1 with hρd
  have hRρ : R < ρ := (le_max_right _ _).trans_lt (lt_add_one _)
  have hρ₁ρ : ρ₁ < ρ := (le_max_left _ _).trans_lt (lt_add_one _)
  have hρ : 0 < ρ := hR.trans hRρ
  have hcirc : ∀ R', R' < ρ → circ ρ ⊆ far R' := fun R' h => compl_subset_compl.2 (image_mono (closedBall_subset_ball h))
  obtain ⟨t₁, ht₁, hend₁⟩ := end_far hc ρ
  -- the room around the beginning
  obtain ⟨δ₁, hδ₁, h1⟩ := part_room (c := c) (t := t₁) (O := (V ∪ Pfr R)ᶜ) (hV.union (pfr_closed R)).isOpen_compl fun u hu => by
    rintro (h | h)
    · exact hcV u ⟨hu.1, hu.2.trans_lt ht₁.2⟩ h
    · rcases hu.1.eq_or_lt with h2 | h2
      · refine zero_circ hR ?_
        have := h.2
        rwa [← h2, show c.run 0 = pt 0 from hc.1.1] at this
      · exact h.1.2 (hhalf u ⟨h2, hu.2.trans_lt ht₁.2⟩)
  obtain ⟨δ₂, hδ₂, h2⟩ := part_room (c := c) (t := tR) (O := (circ ρ)ᶜ) (circ_closed ρ).isOpen_compl fun u hu h =>
    hρ₁ (hcirc _ hρ₁ρ h) ⟨u, hu, rfl⟩
  set δ := min (min δ₁ δ₂) (ε / 2) with hδd
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by positivity)
  -- a good stage
  set M : Set Curve := {Y | c.fd Y < ε ∧ Y.finish ∈ V} with hM
  have hMm : MeasurableSet M := (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet.inter
    (hV.preimage N17_2Ends.continuous_finish).measurableSet
  have hz := (zer_iff ho hw hV (circ_closed ρ) (zero_circ hρ) hMm).1 hall
  have hpm := PathMeasurable.aemeasurable_path hk.1 hw.1
  have hfin := ae_of_ae_map hpm (ae_finish ho hw)
  have hst := start_near hk hw hc hδ ht₁ (hend₁ t₁ ⟨le_rfl, ht₁.2.le⟩)
  have hSm : MeasurableSet {X : Curve | X.through (circ ρ) ∉ Snr c ρ t₁ δ} :=
    (N37_3.measurable_through (circ_closed ρ) (snr_meas c ρ t₁ δ)).compl
  have hst' : ¬ ∀ᵐ a ∂stageLaw k w, a.path.through (circ ρ) ∉ Snr c ρ t₁ δ := fun h => hst ((ae_map_iff hpm hSm).2 h)
  have hfr : ∃ᶠ a in ae (stageLaw k w), a.path.through (circ ρ) ∈ Snr c ρ t₁ δ := fun h => hst' h
  obtain ⟨a, ⟨⟨s, hs, hsb⟩, hac⟩, hz, hfin, ha⟩ :=
    (hfr.and_eventually (hz.and (hfin.and (ok_ae ho hw (circ_closed ρ) (zero_circ hρ))))).exists
  set b := a.path.through (circ ρ) with hb
  obtain ⟨p1, p2⟩ := fd_pts ⟨hs.1, hs.2.trans ht₁.2.le⟩ hsb
  have hbO : ∀ p ∈ b.trace, p ∉ V ∧ p ∉ Pfr R := fun p hp => by
    obtain ⟨t, ht, h3⟩ := p1 p hp
    have := h1 t ⟨ht.1, ht.2.trans hs.2⟩ p (h3.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨fun h => this (.inl h), fun h => this (.inr h)⟩
  have hsR : tR < s := by
    by_contra h
    exact h2 s ⟨hs.1, not_lt.1 h⟩ _ (p2.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hac
  have hbh : b.finish ∈ half := by
    by_contra h
    exact (hbO _ (finish_mem b)).2 ⟨⟨ha.line.sub ((thr_sub _ _) (finish_mem b)), h⟩, far_circ (hcirc R hRρ hac)⟩
  obtain ⟨d, e1, e2, e3, e4⟩ := rest_lands ho hw hV hVp hR hRρ hfar ha hfin hac hbh
    (disjoint_left.2 fun p hp => (hbO p hp).1) (disjoint_left.2 fun p hp => (hbO p hp).2) hz
  refine e4 ⟨?_, by rw [N31_6.finish_join e1]; exact e3⟩
  have hs1 : s < 1 := hs.2.trans_lt ht₁.2
  obtain ⟨j1, j2⟩ := split_simple hcs le_rfl (htR.1.trans hsR) hs1
  rw [N1_1.part_zero_one] at j2
  rw [j2]
  refine (fd_join j1 e1 (hsb.le.trans (min_le_right _ _)) ?_).trans_lt (half_lt_self hε)
  refine fd_small (by positivity) hfR ?_ fun p hp => (e2 hp).2
  rw [N15_1.trace_part c (hs.1) hs1.le le_rfl]
  rintro _ ⟨u, hu, rfl⟩
  exact hend u ⟨hsR.le.trans hu.1, hu.2⟩

end IGBlueprint.Lib.N77_3Fin.Sup
