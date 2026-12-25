import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.N36_3BranchMeas
import IGBlueprint.Lib.N4_1FieldLimit
import MoT.S06O2
import MoT.S06P2B
import MoT.S03A8B

/-!
# 8h, part E: regularity of the component fields (8h2)

`Fine γ H`: the field `H` on the strip has the modes of Lemma 6.1, its area exists, has no atoms, full support and charges no vertical section.
This is a Borel event (`meas_fine`), it is unchanged by translations (`Fine.slide`), and it has probability one for the fields of an exploration
(part F).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08H

open Anc Anc6 IGBlueprint.Lib.N2_3

structure Fine (γ : ℝ) (H : Fld quantumStrip) : Prop where
  modes : S06O2.ModeGood H
  lim : QuantumZipper.IsVagueLimitOn (points quantumStrip) (areaSeq γ H) (qArea γ H)
  supp : diffuseSupport (points quantumStrip) (qArea γ H)
  sect : ∀ x : ℝ, qArea γ H {z | z.re = x} = 0

/-! ## A Borel event -/

/-- The measures on the line without atoms, as far as the finite ones are concerned. -/
def noAtom : Set (Measure ℝ) := {μ | ∀ n : ℕ, ∫⁻ c, S03A8.cutK n μ {c} ∂(S03A8.cutK n μ) = 0}

theorem meas_noAtom : MeasurableSet noAtom := by
  have h : ∀ n : ℕ, Measurable fun μ : Measure ℝ => ∫⁻ c, S03A8.cutK n μ {c} ∂(S03A8.cutK n μ) := fun n =>
    Measurable.lintegral_kernel_prod_right (κ := S03A8.cutK n) (f := fun μ c => S03A8.cutK n μ {c}) (S03A8.measurable_atom n)
  have e : noAtom = ⋂ n : ℕ, {μ | ∫⁻ c, S03A8.cutK n μ {c} ∂(S03A8.cutK n μ) = 0} := by ext μ; simp [noAtom]
  rw [e]
  exact MeasurableSet.iInter fun n => h n (measurableSet_singleton 0)

theorem noAtom_iff {μ : Measure ℝ} (hμ : μ univ < ⊤) : μ ∈ noAtom ↔ ∀ c, μ {c} = 0 := by
  constructor
  · intro h c
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hμ.ne
    have h1 := h n
    rw [show S03A8.cutK n μ = μ by rw [S03A8.cutK_apply, ite_eq_left hn.le]] at h1
    have h2 : μ {c} * μ {c} ≤ 0 := by
      rw [← h1, ← lintegral_singleton (fun c => μ {c}) c]
      exact setLIntegral_le_lintegral _ _
    exact mul_self_eq_zero.1 (le_antisymm h2 bot_le)
  · intro h n
    have e : ∀ c, S03A8.cutK n μ {c} = 0 := fun c => by
      rw [S03A8.cutK_apply]; split_ifs
      · exact h c
      · rfl
    simp only [e, lintegral_zero]

/-- A compact exhaustion of the strip. -/
def exK (n : ℕ) : Set ℂ := kSet (sn quantumStrip n)

theorem exK_cover {z : ℂ} (hz : z ∈ points quantumStrip) : ∃ n, z ∈ exK n := by
  obtain ⟨n, hn⟩ := exists_sn (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
  exact ⟨n, oSet_subset_kSet _ (hn rfl)⟩

def sectM (γ : ℝ) (n : ℕ) (H : Fld quantumStrip) : Measure ℝ := ((qArea γ H).restrict (exK n)).map Complex.re

theorem sectM_apply (γ : ℝ) (n : ℕ) (H : Fld quantumStrip) (x : ℝ) : sectM γ n H {x} = qArea γ H ({z | z.re = x} ∩ exK n) := by
  unfold sectM
  rw [Measure.map_apply Complex.measurable_re (measurableSet_singleton x),
    Measure.restrict_apply (Complex.measurable_re (measurableSet_singleton x))]
  rfl

theorem meas_restrict {A : Set ℂ} (hA : MeasurableSet A) : Measurable fun μ : Measure ℂ => μ.restrict A :=
  Measure.measurable_of_measurable_coe _ fun B hB => by
    simp only [Measure.restrict_apply hB]
    exact Measure.measurable_coe (hB.inter hA)

theorem meas_sectM (γ : ℝ) (n : ℕ) : Measurable (sectM γ n) :=
  (Measure.measurable_map _ Complex.measurable_re).comp
    ((meas_restrict (isCompact_kSet _).measurableSet).comp ((S03A2M.choice_borel γ).1 quantumStrip).1)

theorem sectM_fin (γ : ℝ) (n : ℕ) (H : Fld quantumStrip) : sectM γ n H univ < ⊤ := by
  unfold sectM
  rw [Measure.map_apply Complex.measurable_re MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  exact S03A8.area_fin γ H (isCompact_kSet _) (kSet_sn_subset _ n)

theorem sect_iff {γ : ℝ} {H : Fld quantumStrip} (h : QuantumZipper.IsVagueLimitOn (points quantumStrip) (areaSeq γ H) (qArea γ H)) :
    (∀ x : ℝ, qArea γ H {z | z.re = x} = 0) ↔ ∀ n, sectM γ n H ∈ noAtom := by
  simp only [noAtom_iff (sectM_fin γ _ H), sectM_apply]
  refine ⟨fun h1 n x => measure_mono_null inter_subset_left (h1 x), fun h1 x => ?_⟩
  refine measure_mono_null (t := (points quantumStrip)ᶜ ∪ ⋃ n, ({z | z.re = x} ∩ exK n)) (fun z hz => ?_)
    (measure_union_null h.1 (measure_iUnion_null fun n => h1 n x))
  by_cases hs : z ∈ points quantumStrip
  · obtain ⟨n, hn⟩ := exK_cover hs
    exact Or.inr (mem_iUnion.2 ⟨n, hz, hn⟩)
  · exact Or.inl hs

theorem supp_iff {μ : Measure ℂ} (h : ∀ x : ℝ, μ {z | z.re = x} = 0) : diffuseSupport (points quantumStrip) μ ↔
    ∀ B ∈ TopologicalSpace.countableBasis ℂ, B ⊆ points quantumStrip → B.Nonempty → 0 < μ B := by
  constructor
  · exact fun H B hB hs hn => H.2 B hs (TopologicalSpace.isOpen_of_mem_countableBasis hB) hn
  · refine fun H => ⟨fun x => measure_mono_null (fun z hz => ?_) (h x.re), fun B hs ho hn => ?_⟩
    · rw [mem_singleton_iff.1 hz]; rfl
    · obtain ⟨z, hz⟩ := hn
      obtain ⟨C, hC, hzC, hCB⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz ho
      exact (H C hC (hCB.trans hs) ⟨z, hzC⟩).trans_le (measure_mono hCB)

/-- **The event is Borel.** -/
theorem meas_fine (γ : ℝ) : MeasurableSet {H | Fine γ H} := by
  obtain ⟨h1, h2⟩ := (S03A2M.choice_borel γ).1 quantumStrip
  have h3 : MeasurableSet {H : Fld quantumStrip | ∀ n, sectM γ n H ∈ noAtom} := by
    have e : {H : Fld quantumStrip | ∀ n, sectM γ n H ∈ noAtom} = ⋂ n, sectM γ n ⁻¹' noAtom := by ext H; simp
    rw [e]; exact MeasurableSet.iInter fun n => meas_sectM γ n meas_noAtom
  have h4 : MeasurableSet {H : Fld quantumStrip | ∀ B ∈ TopologicalSpace.countableBasis ℂ, B ⊆ points quantumStrip → B.Nonempty →
      0 < qArea γ H B} := by
    have e : {H : Fld quantumStrip | ∀ B ∈ TopologicalSpace.countableBasis ℂ, B ⊆ points quantumStrip → B.Nonempty → 0 < qArea γ H B} =
        ⋂ B ∈ TopologicalSpace.countableBasis ℂ, {H | B ⊆ points quantumStrip → B.Nonempty → 0 < qArea γ H B} := by ext H; simp
    rw [e]
    refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun B hB => ?_
    by_cases hs : B ⊆ points quantumStrip ∧ B.Nonempty
    · have h5 := ((Measure.measurable_coe (TopologicalSpace.isOpen_of_mem_countableBasis hB).measurableSet).comp h1)
        (measurableSet_Ioi (a := (0 : ℝ≥0∞)))
      refine (congrArg MeasurableSet (Set.ext fun H => ?_)).mp h5
      exact ⟨fun h _ _ => h, fun h => h hs.1 hs.2⟩
    · refine (congrArg MeasurableSet (Set.ext fun H => ?_)).mp MeasurableSet.univ
      exact ⟨fun _ h6 h7 => absurd ⟨h6, h7⟩ hs, fun _ => trivial⟩
  refine (congrArg MeasurableSet (Set.ext fun H => ?_)).mp (((S06O2.measurableSet_modeGood.inter h2).inter h3).inter h4)
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
    have a5 := (sect_iff a2).2 a3
    exact ⟨a1, a2, (supp_iff a5).2 a4, a5⟩
  · exact fun a => ⟨⟨⟨a.modes, a.lim⟩, (sect_iff a.lim).1 a.sect⟩, (supp_iff a.sect).1 a.supp⟩

/-- **The event does not depend on the cut.** -/
theorem Fine.slide {γ : ℝ} {H : Fld quantumStrip} (h : Fine γ H) (x : ℝ) : Fine γ (slide x H) := by
  have hm : Measurable fun z : ℂ => z - (x : ℂ) := measurable_id.sub_const _
  have hq := S06P2.qArea_slide x h.lim
  have hs : ∀ c : ℝ, qArea γ (Anc6.slide x H) {z | z.re = c} = 0 := fun c => by
    rw [hq]
    change (qArea γ H).map (fun z : ℂ => z - (x : ℂ)) (Complex.re ⁻¹' {c}) = 0
    rw [Measure.map_apply hm (Complex.measurable_re (measurableSet_singleton c))]
    refine (congrArg (qArea γ H) (Set.ext fun z => ?_)).trans (h.sect (c + x))
    show (z - (x : ℂ)).re = c ↔ z.re = c + x
    rw [Complex.sub_re, Complex.ofReal_re]; exact sub_eq_iff_eq_add
  refine ⟨S06O2.modeGood_moveX h.modes x, by rw [hq]; exact S06P2.isVague_slide x h.lim, (supp_iff hs).2 fun B hB hBs ⟨z, hz⟩ => ?_, hs⟩
  have ho := TopologicalSpace.isOpen_of_mem_countableBasis hB
  rw [hq, Measure.map_apply hm ho.measurableSet]
  refine h.supp.2 _ (fun y hy => ?_) (ho.preimage (continuous_id.sub continuous_const)) ⟨z + x, by simpa using hz⟩
  exact (S06O3.mem_shift x).1 (hBs hy)

end MoT.S08H
