import IGBlueprint.Lib.N27_4_CoverDefs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem disk_code {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ} (j : LocalRecSpec p) :
    DifferentiableOn ℂ (diskCode j) j.D.ball ∧ BijOn (diskCode j) j.D.ball H ∧
      DifferentiableOn ℂ (diskBack j) H ∧ BijOn (diskBack j) H j.D.ball ∧
      LeftInvOn (diskBack j) (diskCode j) j.D.ball ∧
      LeftInvOn (diskCode j) (diskBack j) H := by
  have hu : ‖pythUnit j.u‖ = 1 := norm_pythUnit j.u
  have hr : (0:ℝ) < j.D.rad := j.hDv.1
  have hm1 : MapsTo (diskCode j) j.D.ball H := fun z hz => rotMobiusDiskToH_im_pos j.hDv hu hz
  have hm2 : MapsTo (diskBack j) H j.D.ball := fun z hz => rotMobiusHToDisk_mem_ball j.hDv hu hz
  have hpole : ∀ z ∈ j.D.ball, z ≠ rotPole j.D (pythUnit j.u) := by
    rintro z hz rfl
    have h1 : dist (rotPole j.D (pythUnit j.u)) j.D.center < (j.D.rad:ℝ) := hz
    have h2 : dist (rotPole j.D (pythUnit j.u)) j.D.center = (j.D.rad:ℝ) := by
      rw [dist_eq_norm, rotPole, add_sub_cancel_left, norm_mul, hu, mul_one,
        ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact absurd (h1.trans_eq h2.symm) (lt_irrefl _)
  have hl1 : LeftInvOn (diskBack j) (diskCode j) j.D.ball := fun z hz =>
    rotMobiusHToDisk_rotMobiusDiskToH j.hDv hu (hpole z hz)
  have hl2 : LeftInvOn (diskCode j) (diskBack j) H := fun z hz =>
    rotMobiusDiskToH_rotMobiusHToDisk j.hDv hu (ne_neg_I_of_mem_H hz)
  have hbij2 : BijOn (diskBack j) H j.D.ball :=
    ⟨hm2, hl2.injOn, fun z hz => ⟨diskCode j z, hm1 hz, hl1 hz⟩⟩
  have hbij1 : BijOn (diskCode j) j.D.ball H :=
    ⟨hm1, hl1.injOn, fun z hz => ⟨diskBack j z, hm2 hz, hl2 hz⟩⟩
  have hd2 : DifferentiableOn ℂ (diskBack j) H := differentiableOn_rotMobiusHToDisk _ _
  have hd1 : DifferentiableOn ℂ (diskCode j) j.D.ball := by
    have hHo : IsOpen (H : Set ℂ) := isOpen_lt continuous_const Complex.continuous_im
    have := SmallGammaGeodesics.CC.differentiableOn_leftInv hHo hd2 hl2.injOn
      (ψ := diskCode j) hl2
    rwa [hbij2.image_eq] at this
  exact ⟨hd1, hbij1, hd2, hbij2, hl1, hl2⟩

end IGBlueprint.Lib.N27_4
