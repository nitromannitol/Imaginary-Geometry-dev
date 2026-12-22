import IGBlueprint.Lib.N33_1FinDefs
import IGBlueprint.Lib.N16_1FinClock
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 33.1: the map of the real targets

`targetMap e` is the Möbius map `z ↦ z/(1+z/e)` of node 16.1, continuous on the sphere, with inverse `targetMap (-e)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (mob continuous_mob)

theorem exchange_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  show dilation (-1) (invert (pt z)) = _
  have : invert (pt z) = pt z⁻¹ := ite_eq_right hz
  rw [this]
  show pt (((-1 : ℝ) : ℂ) * z⁻¹) = _
  congr 1; push_cast; ring

theorem exchange_zero : exchange (pt 0) = pole := by
  have : invert (pt 0) = pole := ite_eq_left rfl
  show dilation (-1) (invert (pt 0)) = _
  rw [this]; rfl

theorem exchange_pole : exchange pole = pt 0 := by
  show dilation (-1) (pt 0) = _
  show pt (((-1 : ℝ) : ℂ) * 0) = _
  rw [mul_zero]

theorem targetMap_eq {e : ℝ} (he : e ≠ 0) : targetMap e = mob e⁻¹ := by
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he
  funext x
  induction x using OnePoint.rec with
  | infty =>
    show realPt e = exchange (translate (-((e⁻¹ : ℝ) : ℂ)) (exchange pole))
    rw [exchange_pole]
    show realPt e = exchange (pt (0 + -((e⁻¹ : ℝ) : ℂ)))
    rw [exchange_pt (by simpa using hc)]
    show pt _ = pt _
    congr 1; push_cast; simp
  | coe z =>
    show (if z = -(e : ℂ) then pole else pt (e * z / (e + z))) =
      exchange (translate (-((e⁻¹ : ℝ) : ℂ)) (exchange (pt z)))
    by_cases hz : z = 0
    · subst hz
      rw [exchange_zero, ite_eq_right (by simpa [eq_comm] using hc)]
      show _ = exchange pole
      rw [exchange_pole]; simp
    rw [exchange_pt hz]
    show _ = exchange (pt (-z⁻¹ + -((e⁻¹ : ℝ) : ℂ)))
    split_ifs with h
    · have : -z⁻¹ + -((e⁻¹ : ℝ) : ℂ) = 0 := by rw [h]; push_cast; field_simp; ring
      rw [this, exchange_zero]
    · have h1 : (e : ℂ) + z ≠ 0 := fun h0 => h (by linear_combination h0)
      have h2 : -z⁻¹ + -((e⁻¹ : ℝ) : ℂ) ≠ 0 := fun h0 => h1 (by
        push_cast at h0; field_simp at h0; linear_combination -h0)
      rw [exchange_pt h2]
      congr 1
      have h3 : -z⁻¹ + -((e⁻¹ : ℝ) : ℂ) = -((e + z) / (e * z)) := by push_cast; field_simp; ring
      rw [h3, inv_neg, neg_neg, inv_div]

theorem continuous_targetMap {e : ℝ} (he : e ≠ 0) : Continuous (targetMap e) := by
  rw [targetMap_eq he]; exact continuous_mob _

theorem targetMap_inv {e : ℝ} (he : e ≠ 0) (x : Sph) : targetMap e (targetMap (-e) x) = x := by
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have hpole : ∀ d : ℝ, targetMap d (pt (-(d : ℂ))) = pole := fun d => ite_eq_left rfl
  have hpt : ∀ (d : ℝ) (z : ℂ), z ≠ -(d : ℂ) → targetMap d (pt z) = pt (d * z / (d + z)) := fun d z h => ite_eq_right h
  induction x using OnePoint.rec with
  | infty =>
    show targetMap e (realPt (-e)) = pole
    have := hpole e
    rwa [show realPt (-e) = pt (-(e : ℂ)) by unfold realPt; push_cast; rfl]
  | coe z =>
    show targetMap e (targetMap (-e) (pt z)) = pt z
    by_cases hz : z = e
    · have h1 : targetMap (-e) (pt z) = pole := ite_eq_left (by rw [hz]; push_cast; ring)
      rw [h1, hz]; rfl
    · have h0 : -(e : ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
      rw [hpt (-e) z (by push_cast; rwa [neg_neg])]
      push_cast
      rw [hpt e _ (fun h => by
        rw [div_eq_iff h0] at h
        have : (e : ℂ) * e = 0 := by linear_combination -h
        exact hc (by simpa using this))]
      congr 1
      have h4 : (e : ℂ) + -(e : ℂ) * z / (-(e : ℂ) + z) ≠ 0 := fun h => by
        field_simp at h
        have : (e : ℂ) * e = 0 := by linear_combination -h
        exact hc (by simpa using this)
      rw [div_eq_iff h4]
      field_simp
      ring

theorem map_id_curve (c : Curve) : c.map id = c := by
  rw [N17_2Chart.map_eq (K := univ) isCompact_univ (subset_univ _) continuousOn_id]
  exact N17_2Chart.ofRaw_rep c

/-- Reading a curve in the chart of a real target and back. -/
theorem map_targetMap_inv {e : ℝ} (he : e ≠ 0) (c : Curve) :
    (c.map (targetMap (-e))).map (targetMap e) = c := by
  have h1 := continuous_targetMap he
  have h2 := continuous_targetMap (neg_ne_zero.2 he)
  rw [N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _) h2.continuousOn
    (mapsTo_univ _ _) h1.continuousOn]
  have : (targetMap e ∘ targetMap (-e)) = id := funext fun x => targetMap_inv he x
  rw [this, map_id_curve]

end IGBlueprint.Lib.N33_1Fin
