import IGBlueprint.Lib.N25_1FinWin
import IGBlueprint.Lib.N30_2Rec
import IGBlueprint.Lib.N22_1FinPlane

/-!
# Node 25.1: the σ-algebra of all known events

`Com L P` contains every set which agrees almost surely with an event of `L`. Functions agreeing
almost surely with an `L`-measurable function are `Com L P`-measurable, for any target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

variable {Ω : Type} {L L' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- All sets known from `L`. -/
@[instance_reducible] def Com {Ω : Type} (L : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' A := Known P L A
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω L, ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl _ h := by
    obtain ⟨B, hB, h⟩ := h
    exact ⟨Bᶜ, @MeasurableSet.compl Ω B L hB, h.mono fun _ hx => not_congr hx⟩
  measurableSet_iUnion f h := by
    choose B hB hAB using h
    refine ⟨⋃ i, B i, @MeasurableSet.iUnion Ω ℕ L _ B hB, ?_⟩
    filter_upwards [ae_all_iff.2 hAB] with x hx
    simp only [mem_iUnion, hx]

theorem measurableSet_com {A : Set Ω} : MeasurableSet[Com L P] A ↔ Known P L A := Iff.rfl

theorem le_com : L ≤ Com L P := fun A h => ⟨A, h, ae_of_all _ fun _ => Iff.rfl⟩

theorem com_mono (h : L ≤ L') : Com L P ≤ Com L' P := fun _ ⟨B, hB, hAB⟩ => ⟨B, h B hB, hAB⟩

theorem known_congr {A B : Set Ω} (h : ∀ᵐ x ∂P, x ∈ A ↔ x ∈ B) (hB : Known P L B) :
    Known P L A := by
  obtain ⟨C, hC, hBC⟩ := hB
  exact ⟨C, hC, by filter_upwards [h, hBC] with x h1 h2 using h1.trans h2⟩

theorem com_le_com (h : L ≤ Com L' P) : Com L P ≤ Com L' P := fun _ ⟨B, hB, hAB⟩ =>
  known_congr hAB (h B hB)

theorem cmp_le_com : cmp L P ≤ Com L P := fun _ h => h.2

theorem measurable_com_congr {E : Type} [MeasurableSpace E] {f g : Ω → E}
    (h : ∀ᵐ x ∂P, f x = g x) (hg : Measurable[Com L P] g) : Measurable[Com L P] f := fun B hB =>
  known_congr (h.mono fun x hx => by show f x ∈ B ↔ g x ∈ B; rw [hx]) (hg hB)

theorem measurable_com_of_aesm {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : Ω → E} (h : AEStronglyMeasurable[L] f P) :
    Measurable[Com L P] f := by
  obtain ⟨g, hg, hfg⟩ := h
  exact measurable_com_congr hfg (hg.measurable.mono le_com le_rfl)

theorem measurableSet_of_null {A : Set Ω} (h : ∀ᵐ x ∂P, x ∉ A) : MeasurableSet[Com L P] A :=
  ⟨∅, @MeasurableSet.empty Ω L, h.mono fun x hx => by simp [hx]⟩

theorem measurableSet_of_full {A : Set Ω} (h : ∀ᵐ x ∂P, x ∈ A) : MeasurableSet[Com L P] A :=
  ⟨univ, @MeasurableSet.univ Ω L, h.mono fun x hx => by simp [hx]⟩

/-- Pull back known events along an almost everywhere measurable map. -/
theorem com_comap {Y : Type} {G : MeasurableSpace Y} [mY : MeasurableSpace Y] {ν : Measure Y}
    {Φ : Ω → Y} (hΦ : AEMeasurable Φ P) (hν : P.map Φ = ν) {E : Type}
    [MeasurableSpace E] {f : Y → E} (hf : Measurable[Com G ν] f) :
    Measurable[Com (MeasurableSpace.comap Φ G) P] fun x => f (Φ x) := fun B hB => by
  obtain ⟨C, hC, h⟩ := hf hB
  refine ⟨Φ ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
  subst hν
  exact ae_of_ae_map hΦ h

/-- An observed variable is measurable for its known events. -/
theorem measurable_com_readSigma {H : Type} [MeasurableSpace H] {F : Ω → H}
    (hF : AEMeasurable F P) : Measurable[Com (readSigma P F) P] F := fun C hC => by
  have h1 : ∀ᵐ x ∂P, x ∈ F ⁻¹' C ↔ x ∈ hF.mk F ⁻¹' C := hF.ae_eq_mk.mono fun x hx => by
    show F x ∈ C ↔ hF.mk F x ∈ C
    rw [hx]
  refine ⟨hF.mk F ⁻¹' C, ?_, h1⟩
  rw [readSigma_eq]
  exact ⟨hF.measurable_mk hC, F ⁻¹' C, ⟨C, hC, rfl⟩, h1.mono fun x hx => hx.symm⟩

theorem measurable_coords {α : Type} [MeasurableSpace α] {f : α → PlaneRay}
    (hU : ∀ u, Measurable fun x => (f x).U u) (hX : ∀ u, Measurable fun x => (f x).X u)
    (hη : ∀ u, Measurable fun x => (f x).η u) :
    Measurable fun x => ((f x).U, (f x).X, (f x).η, true, true) :=
  (measurable_pi_iff.2 hU).prodMk ((measurable_pi_iff.2 hX).prodMk
    ((measurable_pi_iff.2 hη).prodMk measurable_const))

open scoped Classical in
/-- A path is read by its coordinates. -/
theorem measurable_ray {f : Ω → PlaneRay} (hc : ∀ᵐ x ∂P, f x ∈ N22_1Fin.Good)
    (hU : ∀ u, Measurable[Com L P] fun x => (f x).U u)
    (hX : ∀ u, Measurable[Com L P] fun x => (f x).X u)
    (hη : ∀ u, Measurable[Com L P] fun x => (f x).η u) : Measurable[Com L P] f := by
  refine @N30_2Rec.measurable_into_planeRay Ω (Com L P) f ?_
  refine measurable_com_congr ?_ (@measurable_coords Ω (Com L P) f hU hX hη)
  filter_upwards [hc] with x hx
  unfold N30_2Rec.obs
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · exact decide_eq_true ⟨hx.1, hx.2.1⟩
  · exact decide_eq_true hx.2.2

end IGBlueprint.Lib.N25_1Fin
