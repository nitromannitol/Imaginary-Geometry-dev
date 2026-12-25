import MoT.S33P1Def
import MoT.GEN

/-!
# 33.P1, part C: the disk of perimeter `l` in Sections 3 and 4

Almost every disk of the infinite measure `diskField γ 2` has a good length on the two open rays (3.S2, 3.A2, 3.A5). By the disintegration
(4.C3a) the same holds for the disk of perimeter `l`, for almost every `l`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B For

variable {γ l : ℝ}

theorem drift_pos (hγ : γ ∈ Ioo 0 2) : 0 < wedgeDrift γ 2 := by
  obtain ⟨h1, h2⟩ := hγ
  unfold wedgeDrift
  exact div_pos (by nlinarith) h1

/-- Almost every disk has a good length off the opening mark. -/
theorem ae_disk (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂diskField γ 2, Sk03.EdgeGood γ {0}ᶜ h ∧ diffuseSupport {0}ᶜ (qLen γ h) := by
  have hc := ((S03S2.fields hγ).2.2.2.2.2.2.1 _ (drift_pos hγ)).2
  have hJ := flat_half open_zero
  filter_upwards [S03A2.edge_class hγ hWin _ (diskField γ 2) hJ hc, S03A2M.class_test.2.1 hWin _ (diskField γ 2) hJ hc,
    (S03A5.diffuse_support hγ).2 hWin _ (diskField γ 2) hJ hc] with h h1 h2 h3
  rw [edgeLen_zero] at h3
  exact ⟨⟨h1.self.lim, h1.self.bands, h2⟩, h3⟩

theorem ray_union : Side.ray .left ∪ Side.ray .right = ({0}ᶜ : Set ℝ) := by
  ext x
  simp only [Side.ray, Side.sign, mem_union, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro (h | h) rfl <;> simp at h
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · left; linarith
    · right; linarith

theorem qLen_zero {h : HField} (H : EdgeEvent γ {0}ᶜ h) : qLen γ h {0} = 0 := by
  have := H.lim.1
  rwa [edgeLen_zero, compl_compl] at this

/-- The total length is the sum of the banks. -/
theorem qLen_univ {h : HField} (H : EdgeEvent γ {0}ᶜ h) : qLen γ h univ = bankTotal γ h .left + bankTotal γ h .right := by
  rw [bankTotal_eq, bankTotal_eq, ← measure_union]
  · rw [ray_union, ← measure_add_measure_compl (measurableSet_singleton (0 : ℝ)), qLen_zero H, zero_add]
  · rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Side.ray, Side.sign, mem_ofPred_eq] at h1 h2
    linarith
  · exact measurableSet_lt measurable_const (by fun_prop)

/-- **What is known of the disk of perimeter `l`**, for almost every `l`. -/
theorem ae_reg (hγ : γ ∈ Ioo 0 2) : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), Reg γ l := by
  have hW : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have hW' : (2 : ℝ) < 2 + γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨C, hC, hm, hD⟩ := MoT.GEN.diskField_disintegration hγ hW hW'
  have h1 := ae_disk hγ
  rw [hD] at h1
  have hm' : AEMeasurable (diskAt γ 2) ((volume.restrict (Ioi (0 : ℝ))).withDensity fun l =>
      ENNReal.ofReal (C * l ^ (-1 - 2 * wedgeDrift γ 2 / γ))) := hm.mono_ac (withDensity_absolutelyContinuous _ _)
  have h2 := Measure.ae_ae_of_ae_bind hm' h1
  rw [ae_withDensity_iff (by fun_prop)] at h2
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with l hl hl0
  obtain ⟨hp, hper⟩ := MoT.GEN.diskAt_spec hγ hW hW' hl0
  refine ⟨hp, ?_⟩
  have h3 := hl (by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos hC (Real.rpow_pos_of_pos hl0 _))
  filter_upwards [h3, hper] with h h4 h5
  have he : EdgeEvent γ {0}ᶜ h := ⟨h4.1.lim, h4.1.bands⟩
  refine ⟨h4.1, ⟨he, ?_⟩, h4.2⟩
  rw [qLen_univ he]
  unfold perimeter at h5
  have h6 : bankTotal γ h .left + bankTotal γ h .right ≠ ⊤ := fun h7 => by
    rw [h7] at h5
    exact (ne_of_lt (show (0 : ℝ) < l from hl0)) (by simpa using h5)
  rw [← h5, ENNReal.ofReal_toReal h6]

end MoT.S33P1
