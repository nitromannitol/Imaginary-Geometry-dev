import IGBlueprint.Lib.N4_1CanonicalChartRead

/-! Canonical chart observations agree on two equal driver prefixes.
In particular all initial chart observations depend only on the
initial driver value, independently of the full stopped record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem passiveRead_prefix {a : ℝ} {w w' : ℝ≥0 → ℝ} {t : ℝ≥0}
    (he : EqOn w w' (Icc 0 t)) : passiveRead a w t=passiveRead a w' t := by
  have h (z : ℂ) : fwdMap (fun s : ℝ => w s.toNNReal) t z =
      fwdMap (fun s : ℝ => w' s.toNNReal) t z :=
    InteractingSLE.fwdMap_eq_of_eqOn t.coe_nonneg (fun s hs => he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hs.2⟩)
  unfold passiveRead
  rw [he ⟨bot_le,le_rfl⟩]
  simp_rw [h]

set_option maxHeartbeats 500000 in
theorem canonicalChart_prefix {a : ℝ} {K : Set ℂ} {w w' : ℝ≥0 → ℝ} {t : ℝ≥0}
    (he : EqOn w w' (Icc 0 t)) : canonicalChart a K w t=canonicalChart a K w' t := by
  have hv (s : ℝ≥0) (hs : s≤t) : passiveRead a w s=passiveRead a w' s :=
    passiveRead_prefix (he.mono (Icc_subset_Icc_right hs))
  have hg (u : ℝ) (hu : u∈Icc 0 (t:ℝ)) :
      gap w (passiveRead a w) u=gap w' (passiveRead a w') u := by
    have h := Real.toNNReal_le_iff_le_coe.2 hu.2
    rw [gap,gap,hv _ h,he ⟨bot_le,h⟩]
  have hα (u : ℝ) (hu : u∈Icc 0 (t:ℝ)) :
      alpha a w (passiveRead a w) u=alpha a w' (passiveRead a w') u := by
    have hi : (∫ s in (0:ℝ)..u,(gap w (passiveRead a w) s^2)⁻¹) =
        ∫ s in (0:ℝ)..u,(gap w' (passiveRead a w') s^2)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu.1] at hs
      change (gap w (passiveRead a w) s^2)⁻¹=(gap w' (passiveRead a w') s^2)⁻¹
      rw [hg s ⟨hs.1,hs.2.trans hu.2⟩]
    rw [alpha,alpha,hi]
  have hβ : beta a w (passiveRead a w) t=beta a w' (passiveRead a w') t := by
    have hi : (∫ s in (0:ℝ)..t,alpha a w (passiveRead a w) s/gap w (passiveRead a w) s^3) =
        ∫ s in (0:ℝ)..t,alpha a w' (passiveRead a w') s/gap w' (passiveRead a w') s^3 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.coe_nonneg] at hs
      change alpha a w (passiveRead a w) s/gap w (passiveRead a w) s^3 =
        alpha a w' (passiveRead a w') s/gap w' (passiveRead a w') s^3
      rw [hg s hs,hα s hs]
    rw [beta,beta,hi]
  have hm : mobC a w (passiveRead a w) t=mobC a w' (passiveRead a w') t := by
    funext z
    rw [mobC,mobC,hα t ⟨t.coe_nonneg,le_rfl⟩,hβ,Real.toNNReal_coe,hv t le_rfl]
  have hf (z : ℂ) : fwdMap (fun s : ℝ => w s.toNNReal) t z =
      fwdMap (fun s : ℝ => w' s.toNNReal) t z :=
    InteractingSLE.fwdMap_eq_of_eqOn t.coe_nonneg (fun s hs => he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hs.2⟩)
  have hO : passiveObstaclePoint a (fun s (_ : Unit) => w s) t () =
      passiveObstaclePoint a (fun s (_ : Unit) => w' s) t () := by
    funext z
    unfold passiveObstaclePoint
    dsimp only
    rw [hm]
    congr 1
    rw [gmap,gmap,hf,Real.toNNReal_coe,he ⟨bot_le,le_rfl⟩]
  rw [canonicalChart,canonicalChart,hm,hO]

theorem canonicalChart_at_zero {a : ℝ} {K : Set ℂ} {w : ℝ≥0 → ℝ} (hw : w 0=0) :
    canonicalChart a K w 0=canonicalChart a K (fun _ => 0) 0 :=
  canonicalChart_prefix (fun s hs => by have h : s=0 := le_antisymm hs.2 bot_le; simpa only [h] using hw)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.canonicalChart_prefix
#print axioms IGBlueprint.Lib.N4_1.canonicalChart_at_zero
