import IGBlueprint.Lib.N34_5FinDefs
import IGBlueprint.Lib.N35_2FinField
import IGBlueprint.Lib.N73_1FinMix
import IGBlueprint.Lib.N21_1DiskMarginal

/-!
# Node 34.5, assembly: conditional laws which depend on a word only

`given_word`: a conditional law which is a function of a word passes from an observation to each observation which is read from it and
determines the word. `kern_diskK`, `kern_gff`: the two kernels of nodes 34.2 and 34.5 are measurable on the reciprocal words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {Ω X X' Y W : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace W]
  {P : Measure Ω}

theorem Recovers.meas {F : Ω → X} {G : Ω → X'} (h : Recovers P F G) : AEMeasurable G P := by
  obtain ⟨hF, a, ha, hae⟩ := h
  exact (ha.comp_aemeasurable hF).congr hae

/-- **A conditional law which depends on a word only.** -/
theorem given_word {F : Ω → X} {F' : Ω → X'} {G G' : Ω → Y} {K : W → Measure Y} {D : Set W} (hD : MeasurableSet D)
    (hK : ProbKernelOn D K) {w : X → W} {w' : X' → W} (hw' : Measurable w') (h : Given P F G (fun x => K (w x)))
    (hF : Recovers P F F') (hG : ∀ᵐ x ∂P, G x = G' x) (hww : ∀ᵐ x ∂P, w (F x) = w' (F' x)) (hd : ∀ᵐ x ∂P, w' (F' x) ∈ D) :
    Given P F' G' (fun x => K (w' x)) := by
  obtain ⟨⟨L, hL, hLe⟩, hKp⟩ := hK
  have hF' : AEMeasurable F' P := Recovers.meas hF
  have hd' : ∀ᵐ y ∂P.map F', w' y ∈ D := (ae_map_iff hF' (hw' hD)).2 hd
  obtain ⟨hFm, f, hf, hfe⟩ := hF
  refine RMk.given_congr (G := G) ?_ (EventuallyEq.refl _ F') hG
  refine ⟨hF', h.2.1, (hL.comp hw').aemeasurable.congr (hd'.mono fun y hy => hLe hy), hd'.mono fun y hy => hKp _ hy, ?_⟩
  intro A B hA hB
  have e1 : P {ω | F' ω ∈ A ∧ G ω ∈ B} = P {ω | F ω ∈ f ⁻¹' A ∧ G ω ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hfe] with x hx
    refine propext ?_
    show F' x ∈ A ∧ G x ∈ B ↔ f (F x) ∈ A ∧ G x ∈ B
    rw [hx]
  have e2 : (F' ⁻¹' A : Set Ω) =ᵐ[P] F ⁻¹' (f ⁻¹' A) := by
    filter_upwards [hfe] with x hx
    refine propext ?_
    show F' x ∈ A ↔ f (F x) ∈ A
    rw [hx]
  rw [e1, h.2.2.2.2 _ B (hf hA) hB, Measure.restrict_congr_set e2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hww] with x hx
  rw [hx]

/-- The reciprocal words in cut order. -/
def Rcp (ρ : ℝ) : Set CircleWord :=
  {a | a ∈ N20_0.reciprocalSet ρ ∧ RMk.headV a - a.w ∈ Icc (-(2*π)) 0}

theorem measurable_wordW : Measurable fun a : CircleWord => a.w :=
  measurable_fst.comp (comap_measurable fun a : CircleWord => (a.w, a.data))

theorem meas_rcp (ρ : ℝ) : MeasurableSet (Rcp ρ) :=
  (N20_0.measurableSet_reciprocalSet ρ).inter ((RMk.measurable_headV.sub measurable_wordW) measurableSet_Icc)

theorem mem_rcp {ρ w v : ℝ} (h : w - v ∈ Icc 0 (2*π)) : CircleWord.reciprocal w v ρ ∈ Rcp ρ := by
  refine ⟨⟨rfl, (v, ρ, 1), rfl, rfl⟩, ?_⟩
  show v - w ∈ _
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem ordered_rcp {ρ : ℝ} {a : CircleWord} (h : a ∈ Rcp ρ) : a.ordered := by
  have h1 := N29_1.eq_reciprocal_of_mem h.1
  have h2 := h.2
  rw [h1]
  generalize a.w = w at h2
  generalize RMk.headV a = v at h2
  refine N21_2Fin.recip_ordered ?_
  first
    | exact h2
    | exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

theorem kern_diskK (q b C ρ : ℝ) (hq : 0 < q) : ProbKernelOn (Rcp ρ) (diskK q b C) := by
  obtain ⟨⟨L, hL, hLe⟩, hp⟩ := (N35_2Fin.diskK_spec q b C hq).1
  exact ⟨⟨L, hL, fun a ha => hLe (ordered_rcp ha)⟩, fun a ha => hp a (ordered_rcp ha)⟩

theorem kern_gff (q C ρ : ℝ) (hq : 0 < q) : ProbKernelOn (Rcp ρ) (fun a => gffLaw dWin (a.harmonic q C)) := by
  refine ⟨⟨_, N21_1Pair.measurable_diskGffLaw q C, fun _ _ => rfl⟩, fun a ha => ?_⟩
  have h := N35_2Fin.diskK_spec q 0 C hq
  have h1 := h.1.2 a (ordered_rcp ha)
  have h2 := (h.2 a (ordered_rcp ha)).1.2
  show IsProbabilityMeasure (gffLaw dWin (a.harmonic q C))
  rw [← h2]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 h1

end IGBlueprint.Lib.N34_5Fin
