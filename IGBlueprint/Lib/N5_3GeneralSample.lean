import IGBlueprint.Lib.N5_3GeneralPaste

/-! A measurable realization of the pasted path using independent
coordinates indexed by physical disks. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open CurveBorel N3_2
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

variable {side : Side} {c : Curve}

theorem measurable_pasteRun (hc : c.Simple ∧ halfChord c) (t : ℝ) :
    Measurable (fun Y : SideDisks side c → Curve => pasteRun hc Y t) := by
  unfold pasteRun
  by_cases h : t ∈ unitInterval ∧ t ∉ sideContacts side c
  · simp only [dif_pos h]
    exact (N1_1.measurable_run _).comp (measurable_pi_apply _)
  · simp only [dif_neg h]
    exact measurable_const

theorem sample_map (hc : c.Simple ∧ halfChord c) (P : Measure (SideDisks side c → Curve))
    (hP : ∀ᵐ Y ∂P, ∀ i, SidePiece side c i (Y i)) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      ∀ᵐ Y ∂P, ∃ h : ∀ i, SidePiece side c i (Y i), F Y = pastedPath (Y := Y) hc h := by
  let N := {Y : SideDisks side c → Curve | ¬ (∀ i, SidePiece side c i (Y i))}
  have hn : P N = 0 := hP
  let S := (toMeasurable P N)ᶜ
  have hs : MeasurableSet S := (measurableSet_toMeasurable P N).compl
  have hs' : ∀ᵐ Y ∂P, Y ∈ S := by
    exact measure_eq_zero_iff_ae_notMem.mp ((measure_toMeasurable (μ := P) N).trans hn)
  have hY (Y : SideDisks side c → Curve) (h : Y ∈ S) : ∀ i, SidePiece side c i (Y i) :=
    not_not.mp (fun he => h (subset_toMeasurable P N he))
  let Z := fun Y : SideDisks side c → Curve => if h : Y ∈ S then pasteRaw (Y := Y) hc (hY Y h) else default
  have hm : Measurable Z := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    have he : (fun Y => Z Y t) = fun Y =>
        if Y ∈ S then pasteRun hc Y t else (default : RawCurve) t := by
      funext Y
      by_cases h : Y ∈ S <;> simp only [Z,dif_pos,h,dif_neg,if_pos,if_neg] <;> rfl
    rw [he]
    exact Measurable.ite hs (measurable_pasteRun hc _) measurable_const
  have hg : ∀ᵐ Y ∂P, ∃ h : ∀ i, SidePiece side c i (Y i),
      Curve.ofRaw (Z Y) = pastedPath (Y := Y) hc h := by
    apply hs'.mono
    intro Y hy
    have e : Z Y = pasteRaw (Y := Y) hc (hY Y hy) := by
      unfold Z
      rw [dif_pos hy]
    exact ⟨hY Y hy,congrArg Curve.ofRaw e⟩
  exact ⟨Curve.ofRaw ∘ Z,continuous_ofRaw.measurable.comp hm,hg⟩

end IGBlueprint.Lib.N5_3
