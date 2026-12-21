import IGBlueprint.Lib.N3_2ProtectedColumnContinuity
import InteractingSLE.Spec.ZhanGT4.A1RectMeasG3

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The total canonical density reads only the two driver prefixes
and the four force values at the queried times. -/
theorem canonicalPrefixDensity_congr {k ρ p s t : ℝ}
    {W₁ W₂ w₁ w₂ V₁ V₂ v₁ v₂ P₁ P₂ p₁ p₂ : ℝ→ℝ}
    (hs : 0≤s) (ht : 0≤t) (hW₁ : EqOn W₁ w₁ (Icc 0 s)) (hW₂ : EqOn W₂ w₂ (Icc 0 t))
    (hV₁ : V₁ s=v₁ s) (hV₂ : V₂ t=v₂ t) (hP₁ : P₁ s=p₁ s) (hP₂ : P₂ t=p₂ t) :
    canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂ P₁ P₂ s t=
      canonicalPrefixDensity k ρ p w₁ w₂ v₁ v₂ p₁ p₂ s t := by
  have hstop {W w : ℝ→ℝ} {u : ℝ} (hu : 0≤u) (h : EqOn W w (Icc 0 u)) :
      A1Ref.stopDrv W u=A1Ref.stopDrv w u := by
    funext r
    apply h
    exact ⟨le_max_left _ _,max_le hu (min_le_right _ _)⟩
  unfold canonicalPrefixDensity intermediateTwoTimeDensity
  rw [hstop hs hW₁,hstop ht hW₂]
  split_ifs <;> simp only [intermediateCornerAt,hV₁,hV₂,hP₁,hP₂]

/-- The seed coordinate persists when the driver is stopped at an
earlier nonnegative time. -/
theorem seed_coordinate_stop {W V : ℝ→ℝ} {T t : ℝ}
    (h : IsSeedCoordinate W V T) (ht : 0≤t) (htT : t≤T) :
    IsSeedCoordinate (A1Ref.stopDrv W t) V t := by
  have he := A1Ref.stopDrv_eqOn W t
  have h' := h.restrict htT
  refine ⟨h'.cont,?_,?_,?_,?_⟩
  · rw [he ⟨le_rfl,ht⟩];exact h'.zero
  · intro u hu
    rw [he (Ioc_subset_Icc_self hu)]
    exact h'.ne u hu
  · intro u hu
    exact (h'.integrable u hu).congr (fun v hv=>by
      rw [uIcc_of_le hu.1] at hv
      rw [he ⟨hv.1,hv.2.trans hu.2⟩])
  · intro u hu
    rw [h'.eq u hu]
    congr 1
    · rw [he ⟨le_rfl,ht⟩]
    · apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      rw [he ⟨hv.1,hv.2.trans hu.2⟩]

end IGBlueprint.Lib.N3_2
