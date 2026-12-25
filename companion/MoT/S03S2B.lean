import MoT.S03S2A
import MoT.S03F2L
import MoT.Anc3Def

/-!
# 3.S2, part B: the class is stable under random continuous additions with any dependence (local form)

`Dom D B E A μ` contains both `DomGFF` (`D = B`, `E = id`, `A = B`) and `DomMixed` (`D` the disk, `B` the half-disk, `E` the
even part, `A` the half-disk with its diameter). `Dom.add`: if the law of `h` is dominated and `u` is a random element of
`C(A, ℝ)`, then the law of `h + u` is dominated. Proof: disintegrate the law of `(h, u)` over `h` and draw `u` from the
kernel, on the space of the dominating field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2
open MoT.Anc

/-- `μ` is dominated by the law of `E(Z) + u`, `Z` a zero boundary field on `D`, `u` random and continuous on `A`. -/
def Dom (D B : Window) (E : Fld D → Fld B) (A : Set ℂ) (μ : Measure (Fld B)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld D) (u : Ω → ℂ → ℝ),
    GFF P Z (fun _ => 0) ∧ (∀ ω, ContinuousOn (u ω) A) ∧
    AEMeasurable (fun ω => E (Z ω) + regular B (u ω)) P ∧ μ ≪ P.map fun ω => E (Z ω) + regular B (u ω)

theorem domGFF_iff {B : Window} {μ : Measure (Fld B)} : DomGFF B μ ↔ Dom B B id (points B) μ := Iff.rfl

theorem domMixed_iff {x r : ℝ} {μ : Measure (Fld (halfBallW x r))} : DomMixed x r μ ↔
    Dom (ballW x r) (halfBallW x r) (S03F1.evenFld (halfBallW x r)) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im}) μ := Iff.rfl

variable {D B : Window} {E : Fld D → Fld B} {A : Set ℂ}

theorem Dom.mono {μ ν : Measure (Fld B)} (h : Dom D B E A μ) (hν : ν ≪ μ) : Dom D B E A ν := by
  obtain ⟨Ω, m, P, Z, u, h1, h2, h3, h4⟩ := h
  exact ⟨Ω, m, P, Z, u, h1, h2, h3, hν.trans h4⟩

theorem zero_loc (U : Window) : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points U) := locallyIntegrableOn_zero

theorem gff_iff_zb {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld D} :
    GFF P Z (fun _ => 0) ↔ IsProbabilityMeasure P ∧ LQGMetric.IsZeroBoundaryGFF D Z P := by
  rw [Lib.N25_2.gff_iff (zero_loc D), Lib.N25_2.regular_zero]
  simp only [sub_zero]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.measurable, h.2⟩⟩

/-- The field read on an extension of the space. -/
theorem gff_ext {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {q : Ω' → Ω}
    (hq : MeasurePreserving q P' P) {Z : Ω → Fld D} (h : GFF P Z fun _ => 0) : GFF P' (fun ω => Z (q ω)) fun _ => 0 := by
  obtain ⟨hP, hZ⟩ := gff_iff_zb.1 h
  have hp : IsProbabilityMeasure P' := ⟨by
    rw [← preimage_univ (f := q), hq.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
  refine gff_iff_zb.2 ⟨hp, S03F2.zb_of_map_eq hZ (hZ.measurable.comp hq.measurable) ?_⟩
  rw [← hq.map_eq, Measure.map_map hZ.measurable hq.measurable]; rfl

theorem Dom.add [LocallyCompactSpace A] (hA : MeasurableSet A) (hBA : points B ⊆ A) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {h : Ω → Fld B} (hh : AEMeasurable h P) {v : Ω → C(A, ℝ)} (hv : Measurable v)
    (H : Dom D B E A (P.map h)) : Dom D B E A (P.map fun ω => h ω + regular B (fromC (v ω))) := by
  obtain ⟨Ω₀, _, P₀, Z, u, hZ, hu, hY, hac⟩ := H
  have := hZ.1
  have : PolishSpace C(A, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  set Y : Ω₀ → Fld B := fun ω => E (Z ω) + regular B (u ω) with hYd
  set Y' := hY.mk Y
  have hY'm : Measurable Y' := hY.measurable_mk
  have hYe : Y =ᵐ[P₀] Y' := hY.ae_eq_mk
  have hhv : AEMeasurable (fun ω => (h ω, v ω)) P := hh.prodMk hv.aemeasurable
  set M : Measure (Fld B × C(A, ℝ)) := P.map fun ω => (h ω, v ω)
  set M' := M.toFinite
  set κ : Kernel (Fld B) C(A, ℝ) := M'.condKernel
  have h1 : M'.fst ≪ P₀.map Y' := by
    have e1 : M.fst = P.map h := by
      rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hhv]; rfl
    rw [← Measure.map_congr hYe]
    refine Measure.AbsolutelyContinuous.trans ?_ hac
    rw [← e1]
    exact (toFinite_absolutelyContinuous M).map measurable_fst
  have h2 : M ≪ P₀.map Y' ⊗ₘ κ := by
    refine (absolutelyContinuous_toFinite M).trans ?_
    have hd : M' = M'.fst ⊗ₘ κ := (M'.disintegrate κ).symm
    exact (Measure.absolutelyContinuous_of_eq hd).trans (Measure.AbsolutelyContinuous.compProd_left h1 κ)
  set P₁ := P₀ ⊗ₘ κ.comap Y' hY'm
  have hq : MeasurePreserving (Prod.fst : Ω₀ × C(A, ℝ) → Ω₀) P₁ P₀ := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hr := meas_reg_fromC hA hBA
  have hΦ : Measurable fun p : Fld B × C(A, ℝ) => p.1 + regular B (fromC p.2) :=
    meas_add measurable_fst (hr.comp measurable_snd)
  have hae : (fun p : Ω₀ × C(A, ℝ) => E (Z p.1) + regular B (fun z => u p.1 z + fromC p.2 z)) =ᵐ[P₁]
      fun p => Y' p.1 + regular B (fromC p.2) := by
    filter_upwards [hq.quasiMeasurePreserving.ae hYe] with p hp
    rw [reg_add (loc_cont ((hu _).mono hBA)) (loc_cont ((fromC_cont _).mono hBA)), ← hp, hYd]
    exact (add_assoc _ _ _).symm
  have hm1 : Measurable fun p : Ω₀ × C(A, ℝ) => (Y' p.1, p.2) := (hY'm.comp measurable_fst).prodMk measurable_snd
  refine ⟨Ω₀ × C(A, ℝ), inferInstance, P₁, fun p => Z p.1, fun p z => u p.1 z + fromC p.2 z, gff_ext hq hZ,
    fun p => (hu _).add (fromC_cont _), (hΦ.comp hm1).aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae]
  have e2 : P₁.map (fun p => Y' p.1 + regular B (fromC p.2)) =
      (P₀.map Y' ⊗ₘ κ).map fun p => p.1 + regular B (fromC p.2) := by
    rw [← S03F2.map_ext hY'm, Measure.map_map hΦ hm1]; rfl
  have e3 : P.map (fun ω => h ω + regular B (fromC (v ω))) = M.map fun p => p.1 + regular B (fromC p.2) :=
    (AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hhv).symm
  rw [e2, e3]
  exact h2.map hΦ

end MoT.S03S2
