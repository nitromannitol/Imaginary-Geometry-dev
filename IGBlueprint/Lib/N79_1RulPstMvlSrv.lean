import IGBlueprint.Lib.N79_1RulPstSet
import IGBlueprint.Lib.N25_1FinGerm
import IGBlueprint.Lib.N27_4SingleSlitSplit

/-!
# `MoveLevel`: a mean which is recorded with the label

`srv_of_core`: the criterion `Loc.fwd` for a label `Z` in place of its window `V Z`. `mean_of_same`: if two fields which agree off a compact set in the window
of the first have the same label, then there is a mean of the field off the window, given the label and the mean. `localMean_of_same` gives only the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N79_1RulPstMvl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Loc LQGMetric N25_1Fin N25_3Fin

attribute [local instance] LQGMetric.standardBorelSpace_distOn

section Core

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background} {h : Ω → Fld b.U} {X : Type} [MeasurableSpace X]
  {Z : Ω → X} {V : X → Window}

/-- **Local labels are a survey.** -/
theorem srv_of_core (hb : b.valid) (C : Core b P h) (hZ : Measurable Z) (hV : Measurable V) (hU : b.U ≠ ⊤)
    (hfar : ∀ (T : Set ℂ) (hT : IsClosed T) (B : Set X), MeasurableSet B → (∀ c ∈ B, b.wall (V c) ⊆ T) →
      FarG b P h T hT ((Z ⁻¹' B).indicator fun _ => (1 : ℝ))) : N25_1Fin.Srv b P h Z fun x => V (Z x) := by
  have hH : observed h ≤ mΩ := C.meas.comap_le
  refine ⟨⟨hZ.aemeasurable, V, hV, ae_of_all _ fun _ => rfl⟩, fun O hO => ?_⟩
  have hw : MeasurableSet {c : X | b.wall (V c) ⊆ points O} := hV (N30_2ContainmentEvent.measurableSet_wall_subset_open b.U O.isOpen)
  have hE : ∀ B : Set X, MeasurableSet B → MeasurableSet {x | b.wall (V (Z x)) ⊆ points O ∧ Z x ∈ B} := fun B hB => hZ (hw.inter hB)
  let 𝒞 : Set (Set Ω) := {D | ∃ B : Set X, MeasurableSet B ∧ D = {x | b.wall (V (Z x)) ⊆ points O ∧ Z x ∈ B}}
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨B', hB', rfl⟩ -
    exact ⟨B ∩ B', hB.inter hB', by ext x; simp only [mem_inter_iff, mem_ofPred_eq]; tauto⟩
  refine ⟨MeasurableSpace.generateFrom 𝒞, N25_1Fin.locS_of_pi (C.le O hO) hH hpi ?_ ?_, fun B hB =>
    ⟨_, MeasurableSpace.measurableSet_generateFrom ⟨B, hB, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩⟩
  · rintro _ ⟨B, hB, rfl⟩; exact hE B hB
  suffices h1 : ∀ D ∈ 𝒞, AEStronglyMeasurable[sees b h O] (cp (observed h) P D) P from fun S hS D hD =>
    (loc_iff (C.le O hO) hH (by obtain ⟨B, hB, rfl⟩ := hD; exact hE B hB)).1 (h1 D hD) S hS
  rintro _ ⟨B, hB, rfl⟩
  have hadm : LQGMetric.ZBAdmissible (N25_1Fin.off b.U ∅ isClosed_empty) := by
    rcases hb with ⟨hG, -⟩ | ⟨hU', -⟩
    · exact InteractingSLE.GFF.zbAdmissible_mono (N25_1Fin.off_le _ _) hG.2
    · exact absurd hU' hU
  refine local_of_approx (C.le O hO) hH (hE B hB) fun ε hε => ?_
  obtain ⟨T, hT, h0T, hTO, hPT⟩ := exists_closed_wall (P := P) (A := fun x => V (Z x)) b.U (hV.comp hZ) O (T₀ := ∅) isCompact_empty (empty_subset _)
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  set B' : Set X := {c | points b.U \ points (V c) ⊆ T} ∩ ({c | b.wall (V c) ⊆ points O} ∩ B) with hB'
  have hB'm : MeasurableSet B' := (hV (measurableSet_wall_subset b.U hT)).inter (hw.inter hB)
  refine ⟨Z ⁻¹' B', fun x hx => hx.2, hZ hB'm, ?_, ?_⟩
  · have hsub : {x | b.wall (V (Z x)) ⊆ points O ∧ Z x ∈ B} \ Z ⁻¹' B' ⊆
        {x | points b.U \ points (V (Z x)) ⊆ points O ∧ ¬ points b.U \ points (V (Z x)) ⊆ T} :=
      fun x hx => ⟨hx.1.1, fun h' => hx.2 ⟨h', hx.1⟩⟩
    refine ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono hsub).trans hPT)
  · refine core_local C (hT := hT) ?_ hO (fun φ hφ =>
      core_loc_closed C hT isCompact_empty (empty_subset _) hadm (fun h' => absurd h' hU) hO hTO (empty_subset _) hφ) (measurable_const.indicator (hZ hB'm))
      (fun x => by by_cases hx : x ∈ Z ⁻¹' B' <;> simp [hx]) (hfar T hT B' hB'm fun V hV => hV.1)
    exact InteractingSLE.GFF.zbAdmissible_mono (D := N25_1Fin.off b.U ∅ isClosed_empty)
      (fun x (hx : x ∈ (b.U : Set ℂ) \ T) => ⟨hx.1, fun h' => h'⟩) hadm

end Core

variable {p : PairParameters} {I : AnnularCut}

/-- **A label which is read off the field gives a mean with this label.** -/
theorem mean_of_same (hp : p.good) (hI : I.marked) {X : Type} [MeasurableSpace X] {Z : Fld I.window → X} {V : X → Window} (hZm : AEMeasurable Z (I.gaussian p))
    (hV : Measurable V) (hle : ∀ c, V c ≤ I.window) {R : Fld I.window → Prop} (hfine : ∀ᵐ h ∂I.gaussian p, R h)
    (hsame : ∀ {K : Set ℂ}, IsCompact K → K ⊆ points I.window → ∀ {x y : Fld I.window}, R x → R y →
      restrictField (N79_1Clo.off I K) x = restrictField (N79_1Clo.off I K) y → K ⊆ points (V (Z x)) → Z y = Z x) :
    ∃ N : Fld I.window → Fld I.window, AEMeasurable N (I.gaussian p) ∧
      SplitMean (bg p I) (I.gaussian p) (readSigma (I.gaussian p) fun h => (Z h, N h)) (fun h => h) (fun h => V (Z h)) N := by
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  set P := I.gaussian p with hPd
  have hbv := bg_valid (p := p) hI
  have hG := N79_1PosSta.greenian_window hI
  have hm := N79_1PosSta.harmonic_mean p hI
  have hne : (bg p I).U ≠ ⊤ := fun e => N25_3Fin.not_adm_top (e ▸ hG.2 : LQGMetric.ZBAdmissible (⊤ : Window))
  have hmi : LocallyIntegrableOn (I.physicalMean p) (points I.window) := hm.continuousOn.locallyIntegrableOn I.window.isOpen.measurableSet
  have hg : GFF P (fun h => h) (I.physicalMean p) := N25_2.gff_gffLaw hG.2 hmi
  have fd : N25_1Fin.Fd (bg p I) P (fun h => h) 0 := N25_1Fin.fdProper (P := P) hG hm hg
  obtain ⟨C⟩ : Nonempty (N25_3Fin.Core (Background.proper I.window (I.physicalMean p)) P fun h => h) :=
    ⟨N25_3Fin.coreOf fd fun φ => ⟨fun _ => ⟨0, by simp⟩, fun _ => trivial⟩⟩
  set D := hZm.mk Z with hD
  have hDm : Measurable D := hZm.measurable_mk
  have hDZ : Z =ᵐ[P] D := hZm.ae_eq_mk
  have sv : N25_1Fin.Srv (bg p I) P (fun h => h) D fun h => V (D h) := by
    refine srv_of_core (Ω := Fld I.window) (P := P) (b := bg p I) (h := fun h => h) hbv C hDm hV hne fun T hT B hB hBT => ?_
    refine far_of_known C hT fun K hK hKT => ?_
    obtain ⟨S, hS, hae⟩ := N79_1Clo.read_off (N2_3R.measurable_restrictField (N79_1Clo.off_le (I := I) (K := K))) (hZm.nullMeasurable hB) hfine
      fun x y hx hy e hxB => by
        have hw : K ⊆ points (V (Z x)) := fun z hz => by
          by_contra hz'
          exact (hKT hz).2 (hBT _ hxB ⟨(hKT hz).1, hz'⟩)
        show Z y ∈ B
        rw [hsame hK (hKT.trans sdiff_subset) hx hy e hw]
        exact hxB
    refine ⟨S, hS, ?_⟩
    filter_upwards [hae, hDZ] with x h1 h2
    refine h1.trans ?_
    show Z x ∈ B ↔ D x ∈ B
    rw [h2]
  obtain ⟨N, hN'⟩ := N25_1Fin.exists_germMean (Ω := Fld I.window) (P := P) (b := bg p I) (h := fun h => h) (r := 0) fd
    (Or.inl ⟨rfl, rfl⟩) sv ⟨ae_of_all _ fun h => hle _, ae_of_all _ fun h => InteractingSLE.GFF.zbAdmissible_mono (hle _) hG.2⟩
  have hrec : Recovers P Z fun h => V (D h) := ⟨hZm, V, hV, hDZ.mono fun x hx => by rw [hx]⟩
  have h5 := (hN' Z hrec ⟨id, measurable_id, hDZ⟩).2
  refine ⟨N, h5.2.1, ?_⟩
  exact N27_4.splitMean_congr _ (hDZ.mono fun x hx => by simp only [hx]) (ae_eq_refl _) h5

end IGBlueprint.Lib.N79_1RulPstMvl
