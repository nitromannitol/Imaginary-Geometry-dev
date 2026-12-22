import IGBlueprint.Lib.N27_4_ReturnRead
import IGBlueprint.Lib.N27_4_ReturnData
import IGBlueprint.Lib.N27_4_RestartMiss
import IGBlueprint.Lib.N27_4_JointMiss
import IGBlueprint.Lib.N4_6Kernel

/-! The point read from the past is missed by the future (Node 27.4, card 90). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK

theorem ae_return_miss {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side)
    {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (Word.one s 0 m).left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin (Word.one s 0 m).right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    {h : Ω → HField}
    (hC : IsOptionalHullCoupling k (Word.one s 0 m).xL (Word.one s 0 m).xR (Word.one s 0 m).ρL
      (Word.one s 0 m).ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {sq : ℝ≥0} (hsq : 0 < sq)
    {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    {R : Measure (Ω × Ξ)} [IsProbabilityMeasure R] (hf : R.map Prod.fst = P)
    {E : Set (Ω × Ξ)} (hE : MeasurableSet E)
    {z : Ω × Ξ → ℝ} (hz : Measurable z)
    (hc : ∀ a ∈ E, ∀ b ∈ E,
      (stageOfC (Word.one s 0 m) W VL VR ζ a.1).segment sq =
      (stageOfC (Word.one s 0 m) W VL VR ζ b.1).segment sq → z a = z b) :
    ∀ᵐ a ∂R, a ∈ E →
      let Q := stageOfC (Word.one s 0 m) W VL VR ζ a.1
      let x := boundaryRead (Q.track sq) (Q.W sq) (z a)
      x ≠ 0 → realPt x ∉ (Q.liftedFuture sq).trace := by
  classical
  set Q : Ω → Stage := fun ω => stageOfC (Word.one s 0 m) W VL VR ζ ω with hQdef
  have hQm : Measurable Q := N4_6.measurable_stageOfC hC
  have hlegal : (Word.one s 0 m).legal := N23_1.legal_one_of_side (mem_insert _ _) hm
  obtain ⟨G, hGm, hGae, hGgood, hGD⟩ := exists_good_set (sq := sq) hk.1 hlegal hC
  set D := drivingData W ζ sq with hDdef
  have hstop : IsStoppingTime (drivingFiltration P hX) fun _ : Ω => (sq : WithTop ℝ≥0) :=
    isStoppingTime_const _ sq
  have hD : Measurable[hstop.measurableSpace] D := measurable_drivingData hX sq hstop
  obtain ⟨sel, hsel, hsel_eq⟩ := measurable_returnRead (Q := fun a : Ω × Ξ => Q a.1)
    (hQm.comp measurable_fst) sq hz
  have hread : ∀ a : Ω × Ξ, a.1 ∈ G →
      sel a = boundaryRead ((Q a.1).track sq) ((Q a.1).W sq) (z a) := by
    intro a ha
    have h1 := (hGgood _ ha).1
    exact hsel_eq a (N2_5.continuous_eta_of_generated h1) h1.1.1
  have hcc : ∀ a ∈ E ∩ Prod.fst ⁻¹' G, ∀ b ∈ E ∩ Prod.fst ⁻¹' G,
      D a.1 = D b.1 → sel a = sel b := by
    intro a ha b hb hab
    obtain ⟨hpt, hseg⟩ := hGD a.1 ha.2 b.1 hb.2 hab
    have h1 : (Q a.1).track sq = (Q b.1).track sq :=
      image_congr fun r hr => (hpt r hr.2).1
    have h2 : (Q a.1).W sq = (Q b.1).W sq := (hpt sq le_rfl).2
    rw [hread a ha.2, hread b hb.2, h1, h2, hc a ha.1 b hb.1 hseg]
  have hmiss := ae_joint_miss (R := R) hf (m := hstop.measurableSpace) hstop.measurableSpace_le
    (D := D) hD (sel := sel) hsel (E := E ∩ Prod.fst ⁻¹' G) (hE.inter (hGm.preimage measurable_fst))
    hcc (miss := fun ω x => x ≠ 0 → realPt x ∉ ((Q ω).liftedFuture sq).trace)
    (fun x hx => ae_restart_miss_realPt hk hm s hC hX hsq hx)
  have hG' : ∀ᵐ a ∂R, a.1 ∈ G := by
    have h1 : ∀ᵐ ω ∂(R.map Prod.fst), ω ∈ G := by rw [hf]; exact hGae
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  filter_upwards [hmiss, hG'] with a h1 h2 haE
  intro Q' x hx
  have h3 := h1 ⟨haE, h2⟩
  rw [hread a h2] at h3
  exact h3 hx

end IGBlueprint.Lib.N27_4
