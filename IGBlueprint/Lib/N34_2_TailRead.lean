import IGBlueprint.Lib.N34_2_Winner
import IGBlueprint.Lib.N34_2_VisitLevels
import IGBlueprint.Lib.N21_1PairCode

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
open IGBlueprint.Lib.N21_1Pair (encodeRadial decodeRadial decodeRadial_encode measurable_decodeRadial)
open InteractingSLE.Sec2.Assembly (enc dyad)

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- 34.2/07. -/
theorem TailRead (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (j : ℕ) :
    AEMeasurable (d.tail j) (d.law P j) := by
  have hlaw : ∀ᵐ x ∂d.law P j, x ∈ d.active j := ae_restrict_mem₀ (hd.2.2 j).1
  have hgood : ∀ᵐ x ∂d.law P j, (d.e x).chain ∧
      ∀ u ∈ (d.e x).I, ∀ v ∈ (d.e x).I, u < v →
        ∃ k, (d.e x).occurs (d.labels k) ∧ (d.e x).visit (d.labels k) ∈ Ioo u v :=
    ae_restrict_of_ae (s := d.active j) hd.2.1
  have hcoord : ∀ t : ℝ≥0, AEMeasurable (fun x => (d.tail j x).W t) (d.law P j) ∧
      ∀ m, AEMeasurable (fun x => (d.tail j x).V m t) (d.law P j) := by
    intro t
    set E : ℕ → Set Ω := fun i => {x | x ∈ d.active j ∧ x ∈ d.active i ∧ d.s j x + t < d.s i x ∧
      ∀ l ≤ i, x ∈ d.active l → d.s j x + t < d.s l x →
        d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)} with hE
    have hcover : d.law P j ≤ P.restrict (⋃ i, E i) := by
      refine Measure.restrict_mono_ae ?_
      filter_upwards [hd.2.1] with x hx hj
      have hj' : x ∈ d.active j := hj
      have h1 : ∃ i, x ∈ d.active i ∧ d.s j x + t < d.s i x := by
        obtain ⟨i, hi, hs⟩ := VisitLevels (d.e x) hx.1 d.labels hx.2
          (d.s j x + t) (d.s j x + t + 1) (by linarith)
        exact ⟨i, hi, hs.1⟩
      have h2 := Nat.find_spec h1
      refine mem_iUnion.2 ⟨Nat.find h1, hj', h2.1, h2.2, fun l hl ha hs => Or.inr ?_⟩
      have : l = Nat.find h1 := le_antisymm hl (Nat.find_min' h1 ⟨ha, hs⟩)
      subst this
      exact ⟨rfl, le_rfl⟩
    have hW : ∀ i, AEMeasurable (fun x => (d.tail j x).W t) (P.restrict (E i)) ∧
        ∀ m, AEMeasurable (fun x => (d.tail j x).V m t) (P.restrict (E i)) := by
      intro i
      obtain ⟨hZ, g, hg, hae⟩ := (Winner P d hd j t i i le_rfl).2
      have hpast : AEMeasurable (fun x => (d.tail j x).past t) (P.restrict (E i)) := by
        refine (hg.comp_aemeasurable hZ).snd.fst.congr ?_
        filter_upwards [hae] with x hx
        show (g (d.Z i x)).2.1 = _
        rw [hx]
      have hpW : Measurable (fun q : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => q.1 t) :=
        (measurable_pi_apply t).comp measurable_fst
      have hpV : ∀ m, Measurable (fun q : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => q.2.1 m t) :=
        fun m => (measurable_pi_apply t).comp
          ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd))
      refine ⟨(hpW.comp_aemeasurable hpast).congr (Eventually.of_forall fun x => ?_),
        fun m => ((hpV m).comp_aemeasurable hpast).congr (Eventually.of_forall fun x => ?_)⟩
      · show (d.tail j x).W (min t t) = _
        rw [min_self]
      · show (d.tail j x).V m (min t t) = _
        rw [min_self]
    refine ⟨?_, fun m => ?_⟩
    · exact (aemeasurable_iUnion_iff.2 fun i => (hW i).1).mono_measure hcover
    · exact (aemeasurable_iUnion_iff.2 fun i => (hW i).2 m).mono_measure hcover
  have henc : AEMeasurable (fun x => encodeRadial (d.tail j x)) (d.law P j) := by
    refine AEMeasurable.prodMk ?_ (AEMeasurable.prodMk ?_ ?_)
    · exact AEMeasurable.of_eval fun n => AEMeasurable.of_eval fun k =>
        (hcoord (dyad n k)).1
    · exact AEMeasurable.of_eval fun m => AEMeasurable.of_eval fun n =>
        AEMeasurable.of_eval fun k => (hcoord (dyad n k)).2 m
    · exact aemeasurable_const (b := (⊤ : ℝ≥0∞))
  refine (measurable_decodeRadial.comp_aemeasurable henc).congr ?_
  filter_upwards [hgood] with x hx
  refine decodeRadial_encode ⟨?_, fun m => ?_⟩
  · have hw : Continuous (d.e x).w := continuousOn_univ.1 hx.1.2.1.1
    exact (hw.comp (continuous_const.add NNReal.continuous_coe)).add continuous_const
  · have hv : Continuous (d.e x).v := continuousOn_univ.1 hx.1.2.1.2.1
    by_cases hm : m = 0
    · refine Continuous.congr (f := fun t : ℝ≥0 =>
        (d.e x).v (d.s j x + t) + d.turn j x * fullTurn) ?_ fun t => ?_
      · exact (hv.comp (continuous_const.add NNReal.continuous_coe)).add continuous_const
      · exact (if_pos hm).symm
    · refine Continuous.congr (f := fun _ : ℝ≥0 => (0:ℝ)) continuous_const fun t => ?_
      exact (if_neg hm).symm

end IGBlueprint.Lib.N34_2
