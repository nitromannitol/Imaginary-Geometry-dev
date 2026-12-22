import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.RadGen

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

/-- 34.2/13. -/
theorem Compose (e : Inward) (he : e.chain) (s : ℝ) (t : ℝ≥0) (i : ℤ) :
    let r := e.future s i
    (∀ z ∈ D, localCoord (e.f (s+t)) z = localCoord (e.f s) (r.inv t z)) ∧
    localCoord (e.f s) '' r.dom t = points (e.U (s+t)) := by
  intro r
  set r0 := e.future s 0 with hr0
  have hcis : ∀ u : ℝ≥0, cis (-(r.W u)) = cis (-(r0.W u)) := by
    intro u
    have h1 : Complex.exp (-((i:ℂ) * (2 * π)) * Complex.I) = 1 := by
      rw [show -((i:ℂ) * (2*π)) * Complex.I = ((-i : ℤ) : ℂ) * (2*π*Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    show cis (-(e.w (s+u) + i*fullTurn)) = cis (-(e.w (s+u) + ((0:ℤ):ℝ)*fullTurn))
    rw [Int.cast_zero, zero_mul, add_zero]
    unfold cis fullTurn
    push_cast
    rw [neg_add, add_mul, Complex.exp_add, h1, mul_one]
  have hS : DiskSol r.W = DiskSol r0.W := by
    funext u z y
    unfold DiskSol
    simp only [hcis]
  have hinv : r.inv t = r0.inv t := by
    funext v
    show radialInv r.W t v = radialInv r0.W t v
    simp only [radialInv, radialDomain, radialMap, hS]
  have hdom : r.dom t = radialDomain r0.W t := by
    show radialDomain r.W t = radialDomain r0.W t
    simp only [radialDomain, hS]
  have hw : Continuous e.w := continuousOn_univ.1 he.2.1.1
  have hW : ContinuousOn (fun u : ℝ => r0.W u.toNNReal) (Icc 0 (t : ℝ)) := by
    have h : Continuous (fun u : ℝ => e.w (s + (u.toNNReal : ℝ)) + ((0:ℤ):ℝ)*fullTurn) :=
      (hw.comp (continuous_const.add
        (NNReal.continuous_coe.comp continuous_real_toNNReal))).add continuous_const
    exact h.continuousOn
  have hcomp : ∀ z ∈ D, localCoord (e.f (s+t)) z = localCoord (e.f s) (r.inv t z) := by
    intro z hz
    rw [hinv]
    rcases eq_zero_or_pos t with rfl | ht
    · have hsol : DiskSol r0.W 0 z (fun _ => z) := by
        refine ⟨rfl, fun _ _ => hz, fun u hu => ?_⟩
        have hsub : (Icc (0:ℝ) ((0:ℝ≥0):ℝ)).Subsingleton := by
          rw [NNReal.coe_zero, Icc_self]; exact subsingleton_singleton
        exact HasFDerivWithinAt.of_subsingleton hsub
      have hzdom : z ∈ radialDomain r0.W 0 := ⟨_, hsol⟩
      have hmap : radialMap r0.W 0 z = z := by
        unfold radialMap
        exact (Classical.epsilon_spec (p := DiskSol r0.W 0 z) ⟨_, hsol⟩).1
      have h := (RadGen.invOn_radial hW).2 hzdom
      rw [hmap] at h
      show localCoord (e.f (s + ((0:ℝ≥0):ℝ))) z = localCoord (e.f s) (radialInv r0.W 0 z)
      rw [h, NNReal.coe_zero, add_zero]
    · have h := he.2.2.2.2 s (s+t) (lt_add_of_pos_right s (NNReal.coe_pos.2 ht)) z hz
      rwa [add_sub_cancel_left, Real.toNNReal_coe] at h
  refine ⟨hcomp, ?_⟩
  have himg : r.dom t = r.inv t '' D := by
    rw [hdom, hinv]
    exact (RadGen.bijOn_radialInv hW).image_eq.symm
  rw [himg, image_image, ← image_congr hcomp]
  have hb : e.f (s+t) '' disc = onSphere (e.U (s+t)) :=
    (he.2.2.2.1 (s+t)).1.2.2.1.image_eq
  show (value ∘ e.f (s+t) ∘ pt) '' D = points (e.U (s+t))
  rw [image_comp, image_comp, show pt '' D = disc from rfl, hb, onSphere, image_image]
  exact image_id' _

end IGBlueprint.Lib.N34_2
