import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.Lib.N27_3K2Rec

/-!
# Node 28.2, piece P3: the opened chart, read from the record

`exists_phys`: the physical position of a point of the half-plane of the opening at the tip is jointly measurable in the
record of the past and the point, and so is the event that it lies in a given open set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N24_3Fin (mapOf hull_trace mem_punc)
open IGBlueprint.Lib.N27_3K2 (GoodR HS hullR meas_hullR coe_hullR drv meas_drv exists_chart_read)

/-- The disc point of a point of the half-plane, read from the driver. -/
def dsc (r u : ℝ) (z : ℂ) : ℂ := cis (-u) * star (seat r) / seat r * (z - seat r) / (z - star (seat r))

theorem meas_dsc (r : ℝ) : Measurable fun p : ℝ × ℂ => dsc r p.1 p.2 := by
  have h1 : Continuous cis := by unfold cis; fun_prop
  have h2 : Measurable fun p : ℝ × ℂ => cis (-p.1) := h1.measurable.comp measurable_fst.neg
  unfold dsc
  exact (((h2.mul_const _).div_const _).mul (measurable_snd.sub_const _)).div (measurable_snd.sub_const _)

/-- **The chart of the opening is measurable** in the record and the point. -/
theorem exists_phys {ρ r : ℝ} (hr : r ∈ Ioo 0 fullTurn) (s : Side) {D : Set ℂ} (hD : IsOpen D) {T : Set Rcd}
    (hT : ∀ y ∈ T, y ∈ GoodR ∧ y.2.geometricTo y.1) :
    ∃ f : T × ℂ → ℂ, Measurable f ∧
      (∀ t : T, ∀ z ∈ Hp (opn ρ r s t.1.2 t.1.1), f (t, z) = phys (t.1.2.trace t.1.1) (opn ρ r s t.1.2 t.1.1) z) ∧
      MeasurableSet {q : T × ℂ | q.2 ∈ seen D (q.1.1.2.trace q.1.1.1) (opn ρ r s q.1.1.2 q.1.1.1)} := by
  let _ := N21_3.ncSigma
  have _ := N21_3.ncBorel
  obtain ⟨ψ, hψ, hψe⟩ := exists_chart_read
  have hm : Measurable fun q : T × ℂ => (ψ (hullR q.1.1, dsc r (drv q.1.1) q.2))⁻¹ := by
    have h1 : Measurable fun q : T × ℂ => q.1.1 := measurable_subtype_coe.comp measurable_fst
    exact (hψ.comp ((meas_hullR.comp h1).prodMk
      ((meas_dsc r).comp ((meas_drv.comp h1).prodMk measurable_snd)))).inv
  have he : ∀ t : T, ∀ z ∈ Hp (opn ρ r s t.1.2 t.1.1), (ψ (hullR t.1, dsc r (drv t.1) z))⁻¹ =
      phys (t.1.2.trace t.1.1) (opn ρ r s t.1.2 t.1.1) z := fun t z hz => by
    obtain ⟨h1, h2⟩ := hT t.1 t.2
    have hzi : 0 < (opn ρ r s t.1.2 t.1.1).z.im := one_pos
    have hK := coe_hullR h1 h2
    have hH := hull_trace h2 le_rfl
    have hd : drv t.1 = t.1.2.U t.1.1 := ite_eq_left h1
    have hf : dsc r (drv t.1) z = (opn ρ r s t.1.2 t.1.1).f z := by rw [hd]; rfl
    have hD : (opn ρ r s t.1.2 t.1.1).f z ∈ ball (0 : ℂ) 1 := N24_1Fin.f_mem_D hzi hz.1
    have h0 : (opn ρ r s t.1.2 t.1.1).f z ≠ 0 := fun h => hz.2 (by
      rw [← N24_1Fin.f_center (o := opn ρ r s t.1.2 t.1.1)] at h
      have h3 := congrArg (opn ρ r s t.1.2 t.1.1).inv h
      rwa [N24_1Fin.inv_f hzi (show 0 < z.im from hz.1).le, N24_1Fin.inv_f hzi hzi.le] at h3)
    have h3 := hψe (hullR t.1, (opn ρ r s t.1.2 t.1.1).f z)
      ⟨⟨by rw [hK]; exact hH.zero, _, by rw [hK]; exact hH.spec⟩, hD⟩
    rw [hf, h3, hK, N21_3.recipChart_eq hH.spec (mem_punc.2 ⟨mem_ball_zero_iff.1 hD, h0⟩), inv_inv]
    rfl
  refine ⟨_, hm, he, ?_⟩
  have h1 : {q : T × ℂ | q.2 ∈ seen D (q.1.1.2.trace q.1.1.1) (opn ρ r s q.1.1.2 q.1.1.1)} =
      Prod.snd ⁻¹' (H \ {seat r}) ∩ (fun q : T × ℂ => (ψ (hullR q.1.1, dsc r (drv q.1.1) q.2))⁻¹) ⁻¹' D := by
    ext q
    refine and_congr_right fun hq => ?_
    rw [mem_preimage, he q.1 q.2 hq]
  rw [h1]
  exact ((N27_1Fin.isOpen_H.sdiff isClosed_singleton).measurableSet.preimage measurable_snd).inter
    (hm hD.measurableSet)

end IGBlueprint.Lib.N28_2P3
