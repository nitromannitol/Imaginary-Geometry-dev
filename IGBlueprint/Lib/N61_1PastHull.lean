import IGBlueprint.Lib.N61_1NullHull
import IGBlueprint.Lib.N61_1X

/-! A Borel null test for restart landings, varying measurably in the
history. The sections are null even on histories without a valid chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N61_1
open IGBlueprint QuantumZipper InteractingSLE.ZhanGT4

theorem exists_past_null_test (w : Word) (t : ℝ≥0)
    {N : Set ℝ} (hN : volume N = 0) :
    ∃ E : Set (PSt w t × ℝ), MeasurableSet E ∧
      (∀ a, volume (Prod.mk a ⁻¹' E) = 0) ∧
      ∀ a : Stage, (t : ℝ≥0∞) < a.life → Continuous a.W →
        ∀ x ∈ N, x ∈ alive a.toDrive.realDriver t →
          (toP w t a, bmap a.toDrive.realDriver t x) ∈ E := by
  choose f hf he using exists_measurable_bmap_past w t
  let F : PSt w t → ℝ → ℝ := fun a x => f x a
  obtain ⟨E,hE,hvol,hmem⟩ := measurable_null_envelope hN F (fun z => hf z)
  refine ⟨E,hE,hvol,?_⟩
  intro a hL hW x hx hal
  have hEq (z : ℝ) (hz : z ∈ alive a.toDrive.realDriver t) :
      F (toP w t a) z = bmap a.toDrive.realDriver t z := he z a hL hW hz
  rw [← hEq x hal]
  apply hmem _ x hx
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  obtain ⟨u,hu⟩ := hal
  obtain ⟨δ,hδ,hlow,hxx⟩ := exists_aliveDisc_self hu t.2
  refine ⟨aliveRad t δ,aliveRad_pos hδ,Real.exp (2 / δ^2 * t),?_⟩
  intro z hz
  have hz' : (z : ℂ) ∈ ball (x : ℂ) (aliveRad t δ) := by
    rw [mem_ball,Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real]
    exact hz
  obtain ⟨v,hv,-⟩ := exists_sol_aliveDisc hc hu hδ hlow hz'
  have hbd := norm_fwdMap_sub_le_aliveDisc hc hu hδ hlow hxx hz'
    (show (t : ℝ) ∈ Icc (0 : ℝ) t from ⟨t.2,le_rfl⟩)
  rw [hEq z ⟨v,hv⟩,hEq x ⟨u,hu⟩,bmap,bmap,Real.dist_eq,← Complex.sub_re]
  rw [← Complex.ofReal_sub,Complex.norm_real,mul_comm] at hbd
  exact (Complex.abs_re_le_norm _).trans hbd

end IGBlueprint.Lib.N61_1
