import IGBlueprint.Lib.ExtYuUnion

/-!
# The means of two marked sets agree along a common piece
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (H)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Sec7

variable {Ω : Type} {ℋ₁ ℋ₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → DistOn upperHalfPlaneOpens} {u : ℂ → ℝ} {Λ₁ Λ₂ : Ω → Set ℂ} {m₁ m₂ : Ω → ℂ → ℝ}

theorem two_means (hX0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens X P) (h₁ : MarkedSet ℋ₁ P X Λ₁)
    (h₂ : MarkedSet ℋ₂ P X Λ₂) (hu : InnerProductSpace.HarmonicOnNhd u H) (hm₁ : IsMeanGiven P X Λ₁ u m₁)
    (hm₂ : IsMeanGiven P X Λ₂ u m₂) :
    ∀ᵐ ω ∂P, ∀ (z₀ : ℂ) (r : ℝ), 0 < r → z₀ ∈ Λ₁ ω → Λ₁ ω ∩ ball z₀ r = Λ₂ ω ∩ ball z₀ r →
      Tendsto (fun z => m₁ ω z - m₂ ω z) (𝓝[H \ (Λ₁ ω ∪ Λ₂ ω)] z₀) (𝓝 0) := by
  have hA₁ : Measurable[mΩ, hittingSigma] Λ₁ := h₁.meas.mono h₁.le le_rfl
  have hA₂ : Measurable[mΩ, hittingSigma] Λ₂ := h₂.meas.mono h₂.le le_rfl
  have hloc : IsHistoryAvoidanceLocal (ℋ₁ ⊔ ℋ₂) (fun ω => Λ₁ ω ∪ Λ₂ ω) X P :=
    Theorem14.WalkLaw.isHistoryAvoidanceLocal_union_of_det hX0.measurable
      (fun U hU => h₁.meas (measurableSet_avoid U.isOpen hU)) (fun U hU => h₂.meas (measurableSet_avoid U.isOpen hU))
      h₁.det h₂.det h₁.loc h₂.loc
  have hBm : Measurable[mΩ, hittingSigma] fun ω => Λ₁ ω ∪ Λ₂ ω := measurable_union_hitting hA₁ hA₂
  have hopen : ∀ ω, IsOpen (H \ (Λ₁ ω ∪ Λ₂ ω)) := fun ω => by
    have e : H \ (Λ₁ ω ∪ Λ₂ ω) = (H \ Λ₁ ω) ∩ (H \ Λ₂ ω) := by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto
    rw [e]; exact (h₁.reg ω).2.inter (h₂.reg ω).2
  have hBl : IsLocalSet (fun ω => Λ₁ ω ∪ Λ₂ ω) X P :=
    ((isLocalSet_tfae hX0 hBm (Eventually.of_forall fun ω =>
      ⟨union_subset (h₁.reg ω).1 (h₂.reg ω).1, hopen ω⟩)).out 1 4).1 hloc.isAvoidanceLocal
  have hl₁ : IsLocalSet Λ₁ X P :=
    ((isLocalSet_tfae hX0 hA₁ (Eventually.of_forall h₁.reg)).out 1 4).1 h₁.loc.isAvoidanceLocal
  have hl₂ : IsLocalSet Λ₂ X P :=
    ((isLocalSet_tfae hX0 hA₂ (Eventually.of_forall h₂.reg)).out 1 4).1 h₂.loc.isAvoidanceLocal
  obtain ⟨g, hg⟩ := IsLocalSet.exists_isLocalSetMean hX0 hBm hBl
  have hg' : IsLocalSetMean (fun ω => Λ₂ ω ∪ Λ₁ ω) X P g := by simpa only [union_comm] using hg
  obtain ⟨g₁, hg₁, hr₁⟩ := hm₁
  obtain ⟨g₂, hg₂, hr₂⟩ := hm₂
  have hd₁ : MeasurableSpace.comap Λ₁ hittingSigma ≤ aeSigma (MeasurableSpace.comap X inferInstance) P :=
    h₁.meas.comap_le.trans h₁.det
  have hd₂ : MeasurableSpace.comap Λ₂ hittingSigma ≤ aeSigma (MeasurableSpace.comap X inferInstance) P :=
    h₂.meas.comap_le.trans h₂.det
  filter_upwards [IsLocalSetMean.ae_tendsto_sub_of_union hX0 hA₁ hA₂
      (Sec6.condIndepEv_of_le_aeSigma hX0.measurable.comap_le hA₂.comap_le hd₁) hl₁ hl₂ h₂.unb hg hg₂,
    IsLocalSetMean.ae_tendsto_sub_of_union hX0 hA₂ hA₁
      (Sec6.condIndepEv_of_le_aeSigma hX0.measurable.comap_le hA₁.comap_le hd₂) hl₂ hl₁ h₁.unb hg' hg₁, hr₁, hr₂]
    with ω ⟨u₂, a2, b2, c2⟩ ⟨u₁, a1, b1, c1⟩ ⟨d1, e1⟩ ⟨d2, e2⟩ z₀ r hr hz hag
  have hz2 : z₀ ∈ Λ₂ ω := (hag.subset ⟨hz, mem_ball_self hr⟩).1
  rw [union_comm (Λ₂ ω)] at a1 b1 c1
  have l1 := c1 z₀ (Or.inl hz) ⟨r, hr, fun y hy => (hag.symm.subset hy).1⟩
  have l2 := c2 z₀ (Or.inl hz2) ⟨r, hr, fun y hy => (hag.subset hy).1⟩
  have hs1 : H \ (Λ₁ ω ∪ Λ₂ ω) ⊆ H \ Λ₁ ω := sdiff_subset_sdiff_right subset_union_left
  have hs2 : H \ (Λ₁ ω ∪ Λ₂ ω) ⊆ H \ Λ₂ ω := sdiff_subset_sdiff_right subset_union_right
  have key := tendsto_sub_of_union_means (hopen ω) hs1 hs2
    (v₁ := fun z => m₁ ω z - u z) (v₂ := fun z => m₂ ω z - u z)
    (fun z hz => (d1 z hz).sub (hu z hz.1)) e1 (fun z hz => (d2 z hz).sub (hu z hz.1)) e2 a1 b1 a2 b2 l1 l2
  refine key.congr fun z => ?_
  ring

end IGBlueprint.Lib.ExtYu
