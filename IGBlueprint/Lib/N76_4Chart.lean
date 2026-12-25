import IGBlueprint.Lib.N76_4Match
import IGBlueprint.Lib.N76_4WedgeUnique
import IGBlueprint.Lib.N76_4AeImage
import IGBlueprint.Lib.N76_4BridgeLaw
import IGBlueprint.Lib.N76_4OverlapBridge
import IGBlueprint.Lib.N76_5Seam
import IGBlueprint.Lib.SeamLaw
import IGBlueprint.Lib.N76_4LChart

/-!
# Node 76.4: a welding chart for every window of the bridge

The wedge of node 76.3, welded along its curve, has the same beads as any other wedge with the same
parameters. Hence for every window `(0,t)` of the bridge there is a welded wedge with a locally
removable seam whose beads in the window have the same times and side lengths as those of the bridge. The
conclusion of 76.3 is a premise here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Code IGBlueprint.Lib.N76_4Poisson

/-- Two quantum wedges with the same parameters have the same beads as a point measure in law. -/
theorem wedge_beadMeasure_law {γ W : ℝ} (hdisk : DiskReadings γ W) {P M : Measure BeadSequence}
    (hP : quantumWedge γ W P) (hM : quantumWedge γ W M) :
    M.map beadMeasure = P.map beadMeasure := by
  obtain ⟨N, hN, hpP⟩ := poisson_of_wedge γ W P hP
  obtain ⟨N', hN', hpM⟩ := poisson_of_wedge γ W M hM
  rw [diskHeightLaw_unique hN' hN] at hpM
  haveI := (hdisk.2.2.2 N hN).1
  haveI := hP.1
  haveI := hM.1
  exact law_unique measurable_beadMeasure measurable_beadMeasure hpM hpP

theorem goodWindow_of_wedge {γ W t : ℝ} {M : Measure BeadSequence} (hM : quantumWedge γ W M)
    (hr : wedgeReadings γ M) (ht : 0 < t) : ∀ᵐ D ∂M, GoodWindow γ (Ioo 0 t) D := by
  obtain ⟨-, N, -, hinj, -⟩ := hM
  filter_upwards [hinj, hr] with D h1 h2
  refine ⟨h1.1.injOn, fun n _ s => ?_, h2.2 t ht .left⟩
  exact (((h2.1 n).2.2.2.2.2 s).2.2.2 : _)

theorem goodWindow_of_bridge {γ W T ℓ t : ℝ} (hdisk : DiskReadings γ W) {P : Measure BeadSequence}
    (hP : quantumWedge γ W P) {q : ℝ → ℝ × ℝ → ℝ} {R : Measure BeadSequence}
    (hR : bridgeBeads γ T ℓ P q R) (ht : t ∈ Ioo 0 T) :
    ∀ᵐ D ∂ R, GoodWindow γ (Ioo 0 t) D := by
  filter_upwards [hR.2.1, marks_good γ W T ℓ hdisk P q hP R hR] with D h1 h2
  have hsub : Ioo (0:ℝ) t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  refine ⟨h1.2.mono fun n hn => hsub hn, fun n hn s => ?_, ?_⟩
  · exact (((h2 n (hsub hn)).2.2.2.2.2 s).2.2.2 : _)
  · refine lt_of_le_of_lt ?_ (show sideMass γ D .left (Ioo 0 T) < ⊤ by
      rw [h1.1]; exact ENNReal.ofReal_lt_top)
    refine ENNReal.tsum_le_tsum fun n => ?_
    by_cases hn : (D n).1 ∈ Ioo 0 t
    · rw [if_pos hn, if_pos (hsub hn)]
    · rw [if_neg hn]
      exact zero_le

/-- Every window of the bridge is, up to the order of the beads, the window of a welded wedge
with a removable seam. -/
theorem window_chart (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (R : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R)
    (hdisk : DiskReadings γ W)
    (Pc : Measure (C(ℝ, ℝ) × PlaneField)) [IsProbabilityMeasure Pc]
    (Dc : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence)
    (hDm : AEMeasurable Dc ((zipperOrientedLaw γ W).prod Pc))
    (hM : quantumWedge γ W (((zipperOrientedLaw γ W).prod Pc).map Dc))
    (hMr : wedgeReadings γ (((zipperOrientedLaw γ W).prod Pc).map Dc))
    (hweld : ∀ᵐ x ∂((zipperOrientedLaw γ W).prod Pc),
      weldedSeam γ (Dc x) x.1 ∧ ∀ n, (Dc x n).2.geometry x.1)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∀ᵐ D ∂ R, ∃ D' A, weldedSeam γ D' A ∧ (∀ n, (D' n).2.geometry A) ∧
      IGBlueprint.LocRem (pt ⁻¹' A.trace) ∧ WedgeData γ D' ∧
      GoodWindow γ (Ioo 0 t) D' ∧ Matched γ (Ioo 0 t) D D' := by
  set Rs := (zipperOrientedLaw γ W).prod Pc with hRs
  set M := Rs.map Dc with hMd
  haveI := hP.1
  haveI := hM.1
  haveI : IsFiniteMeasure Rs := by
    refine ⟨?_⟩
    have h1 : M univ = Rs univ := by
      rw [hMd, Measure.map_apply_of_aemeasurable hDm MeasurableSet.univ, preimage_univ]
    rw [← h1]
    exact measure_lt_top _ _
  obtain ⟨κ, hκ, hmatch⟩ := exists_window_code γ
  have hpm : Measurable fun D : BeadSequence => part (Ioo 0 t) D :=
    (IGBlueprint.Lib.N76_4Poisson.measurable_restrict (measurableSet_Ioo.prod MeasurableSet.univ)).comp measurable_beadMeasure
  have hcm : Measurable fun D : BeadSequence => κ (part (Ioo 0 t) D) := hκ.comp hpm
  set p : Code → Prop := fun y => ∃ D' A, weldedSeam γ D' A ∧ (∀ n, (D' n).2.geometry A) ∧
    IGBlueprint.LocRem (pt ⁻¹' A.trace) ∧ WedgeData γ D' ∧
    GoodWindow γ (Ioo 0 t) D' ∧ κ (part (Ioo 0 t) D') = y with hp
  have hdata : ∀ᵐ D ∂M, WedgeData γ D := by
    obtain ⟨-, N, -, hinj, -⟩ := hM
    filter_upwards [hinj, hMr] with D h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  -- on the sample of 76.3
  have h1 : ∀ᵐ x ∂ Rs, p (κ (part (Ioo 0 t) (hDm.mk Dc x))) := by
    have hsh : ∀ᵐ x ∂ Rs, IGBlueprint.Lib.N76_5Tail.SeamShadow (pt ⁻¹' x.1.trace) :=
      (Measure.quasiMeasurePreserving_fst (μ := zipperOrientedLaw γ W) (ν := Pc)).ae
        (IGBlueprint.Lib.N76_5Tail.seam_shadow_law γ W hγ hW)
    filter_upwards [hsh, hweld, ae_of_ae_map hDm (goodWindow_of_wedge hM hMr ht.1),
      hDm.ae_eq_mk, ae_of_ae_map hDm hdata] with x hx hw hg he hda
    exact ⟨Dc x, x.1, hw.1, hw.2, IGBlueprint.Lib.N76_5Tail.SeamShadow.locRem hx, hda, hg, by rw [he]⟩
  have h2 : ∀ᵐ y ∂(Rs.map fun x => κ (part (Ioo 0 t) (hDm.mk Dc x))), p y :=
    ae_map_of_ae_comp Rs (hcm.comp hDm.measurable_mk) h1
  have h3 : (Rs.map fun x => κ (part (Ioo 0 t) (hDm.mk Dc x))) =
      (P.map (part (Ioo 0 t))).map κ := by
    have e1 : (Rs.map fun x => κ (part (Ioo 0 t) (hDm.mk Dc x))) =
        M.map fun D => κ (part (Ioo 0 t) D) := by
      rw [hMd, Measure.map_congr hDm.ae_eq_mk, Measure.map_map hcm hDm.measurable_mk]
      rfl
    have e2 : ∀ Q : Measure BeadSequence, Q.map (fun D => κ (part (Ioo 0 t) D)) =
        ((Q.map beadMeasure).map fun m => m.restrict (Ioo 0 t ×ˢ univ)).map κ := by
      intro Q
      have hr := IGBlueprint.Lib.N76_4Poisson.measurable_restrict (α := ℝ × Fld quantumStrip)
        (S := Ioo 0 t ×ˢ univ) (measurableSet_Ioo.prod MeasurableSet.univ)
      rw [Measure.map_map hr measurable_beadMeasure, Measure.map_map hκ
        (hr.comp measurable_beadMeasure)]
      rfl
    rw [e1, e2, wedge_beadMeasure_law hdisk hP hM, ← e2, Measure.map_map hκ hpm]
    rfl
  rw [h3] at h2
  -- a measurable full set of point measures
  have h4 : ∀ᵐ m ∂(P.map (part (Ioo 0 t))), p (κ m) := ae_of_ae_map hκ.aemeasurable h2
  set bad := toMeasurable (P.map (part (Ioo 0 t))) {m | ¬p (κ m)} with hbad
  have hbm : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hb0 : (P.map (part (Ioo 0 t))) bad = 0 := by
    rw [hbad, measure_toMeasurable]
    exact ae_iff.1 h4
  have h5 : ∀ᵐ D ∂P, part (Ioo 0 t) D ∈ badᶜ := by
    have : ∀ᵐ m ∂(P.map (part (Ioo 0 t))), m ∈ badᶜ := by
      rw [ae_iff]
      simpa using hb0
    exact ae_of_ae_map hpm.aemeasurable this
  have h6 := bridge_transfer hR ht hbm.compl h5
  filter_upwards [h6, goodWindow_of_bridge hdisk hP hR ht] with D hD hg
  have hpD : p (κ (part (Ioo 0 t) D)) := by
    by_contra h
    exact hD (subset_toMeasurable _ _ h)
  obtain ⟨D', A, hw, hgeo, hrem, hda, hg', hc⟩ := hpD
  exact ⟨D', A, hw, hgeo, hrem, hda, hg', hmatch _ measurableSet_Ioo D D' hg hg' hc.symm⟩

/-- The law of a thin cone is a probability measure. -/
theorem thinCone_prob {γ W : ℝ} {Pc : Measure (C(ℝ, ℝ) × PlaneField)}
    (h : thinCone γ W Pc) : IsProbabilityMeasure Pc := by
  obtain ⟨B, X, G, hB, hX, -, -, hc, -, -⟩ := h
  haveI : IsProbabilityMeasure X := hX.1
  haveI : IsProbabilityMeasure B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have h1 := congrArg (fun μ => μ univ) hc
  have any : ∀ {Y : Type} [MeasurableSpace Y] (g : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → Y),
      ((B.prod X).map g) univ = 1 := by
    intro Y _ g
    by_cases hg : AEMeasurable g (B.prod X)
    · rw [Measure.map_apply_of_aemeasurable hg MeasurableSet.univ, preimage_univ, measure_univ]
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hg (IsProbabilityMeasure.ne_zero _),
        measure_univ]
  refine ⟨?_⟩
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, any] at h1
  exact h1

end IGBlueprint.Lib.N76_4
