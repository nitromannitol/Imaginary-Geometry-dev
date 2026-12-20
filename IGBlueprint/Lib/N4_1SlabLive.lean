import IGBlueprint.Lib.N4_1SlabSlice

/-! The integrated velocity and image drift after stopping in old time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem slice_live {q : ℝ} (hq : 0 < q) (v : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) :
    p.slice q t (p.position q v) - p.slice q 0 (p.position q v) =
      ∫ u in (0 : ℝ)..t, p.sliceSpeed q (cut T u.toNNReal) (cut T v) := by
  rw [p.slice_eq hq,p.slice_eq hq,cut_eq ht,cut_eq (show (0 : ℝ≥0) ≤ T from bot_le),
    NNReal.coe_zero,cut_int ht (fun u => p.sliceSpeed q u (cut T v))]
  exact p.slice_increment q (p.W 0) (cut_mem T v) ⟨t.coe_nonneg,ht⟩

variable [Fintype ι]

theorem comp_live {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (R : ℝ → ℝ)
    {t : ℝ≥0} (ht : t ≤ T) :
    p.compensator q b (cut T t) - p.compensator q b (cut T 0) =
      ∫ u in (0 : ℝ)..t, p.sliceSpeed q (cut T u.toNNReal) (cut T u.toNNReal) +
        p.a (cut T u.toNNReal) * p.drift q b R u + p.curvature q (cut T u.toNNReal) := by
  have h0 : p.compensator q b (cut T 0) = 0 := by simp [compensator,cut,p.start]
  rw [h0,sub_zero,p.image_compensator hq b R (cut_mem T t),cut_eq ht]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.coe_nonneg] at hu
  dsimp only
  rw [cut_real ht hu]

def innovation (q : ℝ) (b : ι → ℝ) (t : ℝ≥0) : ℝ :=
  (p.W (p.s (cut T t)) - p.W 0) / Real.sqrt q - p.compensator q b (cut T t)

theorem innovation_zero (q : ℝ) (b : ι → ℝ) : p.innovation q b 0 = 0 := by
  simp [innovation,compensator,cut,p.start]

theorem image_equation {q : ℝ} (hq : 0 < q) (b : ι → ℝ) {B : ℝ≥0 → ℝ}
    (hB : ∀ t ≤ T, B (p.s t).toNNReal = p.innovation q b t)
    {t : ℝ≥0} (ht : t ≤ T) :
    p.W (p.s t) = p.W 0 + Real.sqrt q * B (p.s t).toNNReal +
      ∫ u in (0 : ℝ)..p.s t, ∑ i, b i / (p.W u - p.V u i) := by
  rw [hB t ht,innovation,cut_eq ht,compensator,intervalIntegral.integral_div,mul_sub,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne',mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']
  ring

end IGBlueprint.Lib.N4_1.SharedSlab
