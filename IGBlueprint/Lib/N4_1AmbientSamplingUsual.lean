import IGBlueprint.Lib.N4_1AmbientClockSigma
import InteractingSLE.Spec.Ito.FiltrationBasic

/-! The inverse-clock filtration inherits right continuity and the
initial null sets of the original usual augmentation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE InteractingSLE.Ito.GenCont InteractingSLE.Ito
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {a s : ℝ≥0 → Ω → ℝ≥0}

theorem ambient_sampling_right_continuous
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω = u) :
    (samplingFiltration ha ham).IsRightContinuous := by
  let G := samplingFiltration ha ham
  constructor
  intro u A hA
  rw [Filtration.rightCont_apply,if_pos (show (𝓝[>] u).NeBot from inferInstance)] at hA
  have hAv (v : ℝ≥0) (hv : u<v) : MeasurableSet[(ha v).measurableSpace] A :=
    ((MeasurableSpace.measurableSet_iInf.1 hA) v |> MeasurableSpace.measurableSet_iInf.1) hv
  change MeasurableSet[(ha u).measurableSpace] A
  have hglob : MeasurableSet[⨆ t, F t] A :=
    (ha (u+1)).measurableSpace_le' _ (hAv (u+1) (lt_add_of_pos_right _ zero_lt_one))
  refine ⟨hglob,fun t => ?_⟩
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_apply,if_pos (show (𝓝[>] t).NeBot from inferInstance)]
  apply MeasurableSpace.measurableSet_iInf.2
  intro v
  apply MeasurableSpace.measurableSet_iInf.2
  intro hv
  have he : A ∩ {ω | (a u ω:WithTop ℝ≥0) ≤ t} =
      ⋃ q : {q : ℚ // u < Real.toNNReal q},
        (A ∩ {ω | a (Real.toNNReal q.1) ω < v}) ∩ {ω | (a u ω:WithTop ℝ≥0) ≤ t} := by
    ext ω
    simp only [mem_inter_iff,mem_setOf_eq,mem_iUnion,WithTop.coe_le_coe]
    constructor
    · rintro ⟨hAω,ht⟩
      have hlt : u < s v ω := by rw [← hInv u ω]; exact hs ω (ht.trans_lt hv)
      obtain ⟨q,-,h1,h2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hlt
      refine ⟨⟨q,h1⟩,⟨hAω,?_⟩,ht⟩
      apply (hs ω).lt_iff_lt.1
      rwa [hInv]
    · rintro ⟨q,⟨hAω,-⟩,ht⟩
      exact ⟨hAω,ht⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  let b := Real.toNNReal q.1
  have h1 : MeasurableSet[F v] (A ∩ {ω | a b ω ≤ v}) := by
    simpa only [WithTop.coe_le_coe] using (hAv b q.2).2 v
  have h2 : MeasurableSet[F v] {ω | a b ω < v} := by
    simpa only [WithTop.coe_lt_coe] using (ha b).measurableSet_lt v
  have heq : A ∩ {ω | a b ω < v} =
      (A ∩ {ω | a b ω ≤ v}) ∩ {ω | a b ω < v} := by
    ext ω
    simp only [mem_inter_iff,mem_setOf_eq]
    exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [heq]
  exact (h1.inter h2).inter (F.mono hv.le _ (ha u t))

theorem ambient_sampling_usual_eq
    {P : Measure Ω} (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω = u)
    (hnull : nullSets P ≤ F 0) :
    usualAugmentation (samplingFiltration ha ham) P = samplingFiltration ha ham := by
  let G := samplingFiltration ha ham
  haveI : G.IsRightContinuous := ambient_sampling_right_continuous ha ham hs hInv
  have hn (u : ℝ≥0) : nullSets P ≤ G u := by
    have h := (isStoppingTime_const F (0:ℝ≥0)).measurableSpace_mono (ha u) (fun ω => bot_le)
    rw [IsStoppingTime.measurableSpace_const] at h
    exact hnull.trans h
  have he : nullAugmented G P = G := by
    ext u
    rw [nullAugmented_apply,sup_eq_left.2 (hn u)]
  change usualAugmentation G P = G
  rw [usualAugmentation_eq_rightCont,he,Filtration.IsRightContinuous.eq]

end IGBlueprint.Lib.N4_1
