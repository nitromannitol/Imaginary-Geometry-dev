import IGBlueprint.Lib.N3_2DiskLaw

/-! A measurable realization of the pasted path using independent
coordinates indexed by physical disks. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open CurveBorel
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

variable {k a b : ℝ} {c : Curve}

def diskProduct (k a b : ℝ) (c : Curve) := Measure.infinitePi (diskLaw (c := c) k a b)

theorem sample_good (hc : Free c) (hk : ordinary k) (ha : -2 < a) (hb : -2 < b) :
    ∀ᵐ Y ∂diskProduct k a b c, ∀ i, Piece c i (Y i) := by
  letI := countable_disks hc
  letI : ∀ i : Disks c, IsProbabilityMeasure (diskLaw k a b i) := prob_disk hk.1
  refine ae_all_iff.mpr fun i => ?_
  have h := ae_piece hk ha hb i
  rw [← Measure.infinitePi_map_eval (diskLaw (c := c) k a b) i] at h
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h

theorem measurable_pasteRun (hc : Free c) (t : ℝ) :
    Measurable (fun Y : Disks c → Curve => pasteRun hc Y t) := by
  unfold pasteRun
  by_cases h : t ∈ unitInterval ∧ t ∉ contacts c
  · simp only [dif_pos h]
    exact (N1_1.measurable_run _).comp (measurable_pi_apply _)
  · simp only [dif_neg h]
    exact measurable_const

theorem sample_map (hc : Free c) (hk : ordinary k) (ha : -2 < a) (hb : -2 < b) :
    ∃ F : (Disks c → Curve) → Curve, Measurable F ∧
      ∀ᵐ Y ∂diskProduct k a b c, ∃ h : ∀ i, Piece c i (Y i), F Y = pastedPath (Y := Y) hc h := by
  let P := diskProduct k a b c
  let N := {Y : Disks c → Curve | ¬ (∀ i, Piece c i (Y i))}
  have hn : P N = 0 := sample_good hc hk ha hb
  let S := (toMeasurable P N)ᶜ
  have hs : MeasurableSet S := (measurableSet_toMeasurable P N).compl
  have hs' : ∀ᵐ Y ∂P, Y ∈ S := by
    exact measure_eq_zero_iff_ae_notMem.mp ((measure_toMeasurable (μ := P) N).trans hn)
  have hY (Y : Disks c → Curve) (h : Y ∈ S) : ∀ i, Piece c i (Y i) :=
    not_not.mp (fun he => h (subset_toMeasurable P N he))
  let Z := fun Y : Disks c → Curve => if h : Y ∈ S then pasteRaw (Y := Y) hc (hY Y h) else default
  have hm : Measurable Z := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    have he : (fun Y => Z Y t) = fun Y =>
        if Y ∈ S then pasteRun hc Y t else (default : RawCurve) t := by
      funext Y
      by_cases h : Y ∈ S <;> simp only [Z,dif_pos,h,dif_neg,if_pos,if_neg] <;> rfl
    rw [he]
    exact Measurable.ite hs (measurable_pasteRun hc _) measurable_const
  have hg : ∀ᵐ Y ∂P, ∃ h : ∀ i, Piece c i (Y i),
      Curve.ofRaw (Z Y) = pastedPath (Y := Y) hc h := by
    apply hs'.mono
    intro Y hy
    have e : Z Y = pasteRaw (Y := Y) hc (hY Y hy) := by
      unfold Z
      rw [dif_pos hy]
    exact ⟨hY Y hy,congrArg Curve.ofRaw e⟩
  exact ⟨Curve.ofRaw ∘ Z,continuous_ofRaw.measurable.comp hm,hg⟩

end IGBlueprint.Lib.N3_2
