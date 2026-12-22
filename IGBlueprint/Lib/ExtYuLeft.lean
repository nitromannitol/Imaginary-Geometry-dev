import IGBlueprint.Lib.ExtYuUnion
import IGBlueprint.Lib.N5_2F
import IGBlueprint.Lib.N2_3Couple
import InteractingSLE.Spec.Sec7.Lemma71GFlow
import InteractingSLE.Spec.Restart.FCThresholdDriverPremises

/-!
# The complete trace of a legal flow line as a marked local set

A legal flow line of a Gaussian free field in the regime `0 < κ < 4` has a version which is continuous, starts
at `0`, stays in the closed half-plane, is measurable at each time, determined by the centred field, local at
entrance times and transient (`exists_curve_version`; the proof is that of `Lemma71G.exists_lemma62Version`,
with the transience and the infinite lifetime of legal words). Its trace in `ℍ` is a marked local set
(`markedSet_of_curve`) for the σ-algebra of its rational coordinates.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (H Hbar chiC)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Sec7 InteractingSLE.Sec6
open InteractingSLE.Sec7.Lemma71G

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tendsto_norm_atTop_of_pole {η : ℝ≥0 → ℂ} (h : Tendsto (pt ∘ η) atTop (𝓝 pole)) :
    Tendsto (fun t => ‖η t‖) atTop atTop  := by
  have h1 : Tendsto η atTop (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  exact tendsto_norm_cocompact_atTop.comp h1

/-- A legal flow line has a version with all the hypotheses of Lemma 6.2. -/
theorem exists_curve_version {κ θ : ℝ} {b : Steps} {h : Ω → DistOn upperHalfPlaneOpens} {η : Ω → ℝ≥0 → ℂ}
    {ζ : Ω → ℝ≥0∞} (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hleg : (b.word κ 0 θ).legal)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hη : IsFlowLine κ b.value b.changes 0 θ P h η ζ)
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b.value b.changes u₀) :
    ∃ η' : Ω → ℝ≥0 → ℂ, IsLemma62Curve η' (centredField h u₀) P ∧
      (∀ ω, η' ω = (fun _ => 0) ∨ Tendsto (fun t => ‖η' ω t‖) atTop atTop) ∧
      ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ ∀ t, η' ω t = η ω t := by
  classical
  have hL75 : Theorem15.Lemma75Statement.{0} :=
    Restart.FCPlumb.lemma75Statement_of_thm12_thm13 N2_3.theorem12 N2_3.theorem13
  obtain ⟨Φ, hΦm, hΦ⟩ := hL75 κ hκ hκ4 b.value b.changes hb 0 θ
  have hΦh := hΦ P h hh η ζ hη
  obtain ⟨η'', hη''m, hη''⟩ := Restart.exists_measurable_version_of_isFlowLine hη
  have hlife := N5_2.ae_life_top hκ hleg hη
  have htrans := N5_2.ae_transient hκ hleg.1 hη
  obtain ⟨𝓕, W, VL, VR, B, hev, htr⟩ := IsFlowLine.exists_evolution_angle hη
  set good : Ω → Prop := fun ω => ζ ω = ⊤ ∧ (∀ t, η'' ω t = η ω t) ∧ Continuous (η ω) ∧ η ω 0 = 0 ∧
    (∀ t, η ω t ∈ Hbar) ∧ Tendsto (fun t => ‖η ω t‖) atTop atTop ∧ ∀ t, (Φ (h ω)).2 t = η ω t with hgooddef
  have hgood : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hlife, htrans, hη'', htr, hev.2.2.2.2, hΦh] with ω hζ hlim hη'' htr hpath hΦω
    obtain ⟨hw0, -, -, hcw, -⟩ := hpath
    rw [hζ] at htr hη'' hΦω hcw
    refine ⟨hζ, fun t => hη'' t le_top, ?_, htr.1, fun t => ?_, ?_, fun t => hΦω.2 t le_top⟩
    · rw [← continuousOn_univ]
      exact htr.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top
    · exact Sec7.IsGeneratingTrace.mem_Hbar htr hcw hw0 le_top
    · exact tendsto_norm_atTop_of_pole (hlim hζ)
  set G : Set Ω := (toMeasurable P {ω | ¬ good ω})ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGg : ∀ ω ∈ G, good ω := fun ω hω => by
    by_contra hng
    exact hω (subset_toMeasurable _ _ hng)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    have e : {ω | ¬ ω ∈ G} = toMeasurable P {ω | ¬ good ω} := by ext ω; simp [hGdef]
    rw [e, measure_toMeasurable]
    exact ae_iff.1 hgood
  set η' : Ω → ℝ≥0 → ℂ := fun ω t => if ω ∈ G then η'' ω t else 0 with hη'def
  have hη'G : ∀ ω ∈ G, η' ω = η ω := fun ω hω => funext fun t => by
    simp only [hη'def, hω, ↓reduceIte]
    exact (hGg ω hω).2.1 t
  have hη'nG : ∀ ω ∉ G, η' ω = fun _ => 0 := fun ω hω => funext fun t => by
    simp only [hη'def, hω, ↓reduceIte]
  have hc : ∀ ω, Continuous (η' ω) := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hη'G ω hω]; exact (hGg ω hω).2.2.1
    · rw [hη'nG ω hω]; exact continuous_const
  have h0 : ∀ ω, η' ω 0 = 0 := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hη'G ω hω]; exact (hGg ω hω).2.2.2.1
    · rw [hη'nG ω hω]
  have hm : ∀ t, Measurable fun ω => η' ω t := fun t =>
    Measurable.ite hGm (hη''m t) measurable_const
  have hhm0 : Measurable (centredField h u₀) := measurable_centredField hh.1 u₀
  refine ⟨η', ⟨hc, h0, fun ω t => ?_, hm, fun t => ?_, ?_, ?_⟩, fun ω => ?_, ?_⟩
  · by_cases hω : ω ∈ G
    · rw [hη'G ω hω]; exact (hGg ω hω).2.2.2.2.1 t
    · rw [hη'nG ω hω]; simp
  · refine ⟨fun g => (Φ (g + SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u₀)).2 t,
      (measurable_pi_apply t).comp (measurable_snd.comp (hΦm.comp (measurable_add_dist _))), ?_⟩
    filter_upwards [hGae] with ω hω
    simp only [centredField, sub_add_cancel]
    rw [hη'G ω hω, (hGg ω hω).2.2.2.2.2.2 t]
  · have h0H : (0 : ℂ) ∉ H := fun h0' => by
      have h' : (0 : ℝ) < (0 : ℂ).im := h0'
      simp at h'
    refine isEntranceHistoryLocal_of_capAt hhm0 hc hm (fun ω => by rw [h0 ω]; exact h0H) ?_
    intro n
    refine Restart.IsEntranceKilledHistoryLocal.isEntranceHistoryLocal
      (ζ := fun ω => Restart.cutLife (ζ ω) n) ?_
    refine retainedRangeEntranceStatement κ hκ hκ4 b.value b.changes hb 0 θ P h hh η ζ hη u₀ hu₀ n
      (fun ω => capAt (η' ω) n) (fun ω => continuous_capAt (hc ω) n) (fun t => hm _) ?_
    filter_upwards [hGae] with ω hω t
    rw [(hGg ω hω).1, capTime_top]
    show η' ω (min t n) = η ω (min t n)
    rw [hη'G ω hω]
  · filter_upwards [hGae] with ω hω
    rw [hη'G ω hω, ← tendsto_norm_atTop_iff_cobounded]
    exact (hGg ω hω).2.2.2.2.2.1
  · by_cases hω : ω ∈ G
    · rw [hη'G ω hω]; exact Or.inr (hGg ω hω).2.2.2.2.2.1
    · exact Or.inl (hη'nG ω hω)
  · filter_upwards [hGae] with ω hω
    exact ⟨(hGg ω hω).1, fun t => by rw [hη'G ω hω]⟩

/-- The trace in `ℍ` of a path. -/
def traceH (η : Ω → ℝ≥0 → ℂ) (ω : Ω) : Set ℂ := range (η ω) ∩ H

/-- The rational coordinates of a path. -/
@[instance_reducible] def coordSigma (η : Ω → ℝ≥0 → ℂ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => pathCoord (η ω)) inferInstance

omit mΩ in
theorem explored_eq (η : Ω → ℝ≥0 → ℂ) (ω : Ω) :
    explored (fun _ : Fin 1 => η) (fun _ _ => ⊤) ω = traceH η ω := by
  simp only [explored, traceH, le_top, Set.ofPred_true, image_univ, iUnion_const]
  rfl

omit mΩ in
theorem coordSigma_eq (η : Ω → ℝ≥0 → ℂ) :
    stoppedHistSigma (fun _ : Fin 1 => η) (fun _ _ => ⊤) = coordSigma η := by
  apply le_antisymm
  · have h1 : (fun ω (_ : Fin 1) => histOf (pathCoord (η ω)) ⊤) =
        (fun c : ℚ≥0 → ℂ => fun _ : Fin 1 => histOf c ⊤) ∘ fun ω => pathCoord (η ω) := rfl
    unfold stoppedHistSigma coordSigma
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (Measurable.of_eval fun _ =>
      measurable_histOf.comp (measurable_const.prodMk measurable_id)))
  · have h1 : (fun ω => pathCoord (η ω)) =
        (fun x : Fin 1 → Hist => (x 0).2) ∘ fun ω (_ : Fin 1) => histOf (pathCoord (η ω)) ⊤ := by
      funext ω q
      exact (stopCoord_of_le le_top).symm
    unfold stoppedHistSigma coordSigma
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (measurable_snd.comp (measurable_pi_apply 0)))

omit mΩ in
theorem measurable_coordSigma {η : Ω → ℝ≥0 → ℂ} (hc : ∀ ω, Continuous (η ω)) (t : ℝ≥0) :
    Measurable[coordSigma η] fun ω => η ω t := by
  obtain ⟨q, hq⟩ := exists_seq_nnrat_tendsto t
  have hqm : ∀ n, Measurable[coordSigma η] fun ω => η ω (q n : ℝ≥0) := fun n =>
    (measurable_pi_apply (q n)).comp (comap_measurable (fun ω => pathCoord (η ω)))
  exact @measurable_of_tendsto_metrizable _ _ (coordSigma η) _ _ _ _ _ _ hqm
    (tendsto_pi_nhds.2 fun ω => ((hc ω).tendsto t).comp hq)

theorem coordSigma_le {η : Ω → ℝ≥0 → ℂ} (hm : ∀ t, Measurable fun ω => η ω t) : coordSigma η ≤ mΩ :=
  Measurable.comap_le (Measurable.of_eval fun q => hm (q : ℝ≥0))

omit mΩ in
theorem isOpen_H_diff_traceH {η : Ω → ℝ≥0 → ℂ} {ω : Ω} (hc : Continuous (η ω))
    (h : η ω = (fun _ => 0) ∨ Tendsto (fun t => ‖η ω t‖) atTop atTop) : IsOpen (H \ traceH η ω) := by
  rcases h with h | h
  · have e : H \ traceH η ω = H := by
      refine sdiff_eq_left.2 (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨⟨t, rfl⟩, -⟩ := hz'
      rw [h] at hz
      have : (0 : ℝ) < (0 : ℂ).im := hz
      simp at this
    rw [e]; exact QuantumZipper.isOpen_H
  · rw [← explored_eq]
    exact isOpen_H_diff_explored (fun _ => hc) fun _ => tendsto_norm_atTop_iff_cobounded.1 h

/-- **The trace of a curve with Lemma 6.2's hypotheses is a marked local set.** -/
theorem markedSet_of_curve {η : Ω → ℝ≥0 → ℂ} {X : Ω → DistOn upperHalfPlaneOpens} (hX : Measurable X)
    (hη : IsLemma62Curve η X P) 
    (htr : ∀ ω, η ω = (fun _ => 0) ∨ Tendsto (fun t => ‖η ω t‖) atTop atTop) :
    MarkedSet (coordSigma η) P X (traceH η) := by
  obtain ⟨hc, h0, him, hm, hdet, hloc, -⟩ := hη
  have e : explored (fun _ : Fin 1 => η) (fun _ _ => ⊤) = traceH η := funext (explored_eq η)
  have hτ : ∀ (j : Fin 1) (ω : Ω), (⊤ : ℝ≥0∞) = (fun (_ : Fin 1) (_ : Fin 1 → Hist) (_ : ℚ≥0 → ℂ) => (⊤ : ℝ≥0∞)) j
      (prevHist (fun _ : Fin 1 => pathCoord (η ω)) (fun _ => ⊤) j) (pathCoord (η ω)) := fun _ _ => rfl
  refine ⟨coordSigma_le hm, ?_, ?_, fun ω => ⟨inter_subset_right, isOpen_H_diff_traceH (hc ω) (htr ω)⟩, ?_, ?_⟩
  · rw [← e]
    have h1 := measurable_coordSigma hc
    clear hm hloc hdet
    let _ : MeasurableSpace Ω := coordSigma η
    exact measurable_explored (fun _ => hc) (fun _ t => h1 t) fun _ => measurable_const
  · refine Measurable.comap_le (@Measurable.of_eval _ _ _ (aeSigma (MeasurableSpace.comap X inferInstance) P) _ _
      fun q => ?_)
    obtain ⟨f, hf, he⟩ := hdet q
    exact measurable_aeSigma_of_ae_eq hf he
  · rw [← coordSigma_eq, ← e]
    exact isHistoryAvoidanceLocal_explored (S := fun _ _ _ => ⊤) (x := fun _ => 0) hX (fun _ => hc) (fun _ => h0)
      (fun _ => hm) (fun _ => hdet) (fun _ => hloc) (fun _ => measurable_const) (fun _ => isGalmarino_const ⊤) hτ
  · refine Eventually.of_forall fun ω => ?_
    rw [← explored_eq]
    exact not_isBounded_lowerUnion_explored (fun _ => hc ω) (fun _ => by rw [h0 ω]; simp) (fun _ => him ω)

end IGBlueprint.Lib.ExtYu
