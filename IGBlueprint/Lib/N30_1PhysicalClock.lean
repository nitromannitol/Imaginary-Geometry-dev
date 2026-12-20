import IGBlueprint.Lib.N30_1CanonicalPartClock
import IGBlueprint.Lib.N30_1NonconstantLift

/-! Every interior point of an actual positive-cut record or of a
nondegenerate canonical part has a genuine continuous strictly
increasing parameter in the physical ray clock. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1PhysicalClock

open N30_1PrefixParts

/-- Converting a directed unit-interval subclock to logarithmic time
identifies actual positive physical times on its interior. -/
theorem exists_physical_clock {η : ℝ → ℂ} {z : ℂ} {T : ℝ}
    {hη : ContinuousOn η (Iic T)} {hlim : Tendsto η atBot (𝓝 z)}
    {c : Curve} {G : unitInterval → unitInterval} (hGc : Continuous G) (hGi : StrictMono G)
    (hRun : ∀ t : unitInterval, c.run t = prefixRaw η z T hη hlim (G t)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioo 0 1) ∧ StrictMonoOn g (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, g t < T ∧ value (c.run t) = η (g t) := by
  let A := projIcc (0 : ℝ) 1 zero_le_one
  let p (t : ℝ) : ℝ := (G (A t) : ℝ)
  have hpC : Continuous p := continuous_subtype_val.comp (hGc.comp continuous_projIcc)
  have hpM : StrictMonoOn p (Ioo 0 1) := by
    intro a ha b hb hab
    have hA : A a < A b := by
      change ((A a : unitInterval) : ℝ) < ((A b : unitInterval) : ℝ)
      change ((projIcc 0 1 zero_le_one a : unitInterval) : ℝ) <
        ((projIcc 0 1 zero_le_one b : unitInterval) : ℝ)
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ha),projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hb)]
      exact hab
    exact hGi hA
  have hpPos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < p t := by
    have hA : (0 : unitInterval) < A t := by
      change (0 : ℝ) < ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ)
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
      exact ht.1
    exact (G 0).2.1.trans_lt (hGi hA)
  have hpLt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : p t < 1 := by
    have hA : A t < (1 : unitInterval) := by
      change ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) < 1
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
      exact ht.2
    exact (show p t < (G 1 : ℝ) from hGi hA).trans_le (G 1).2.2
  let g (t : ℝ) := T + Real.log (p t)
  refine ⟨g,?_ ,?_ ,?_⟩
  · intro t ht
    exact (continuousAt_const.add ((Real.continuousAt_log (hpPos t ht).ne').comp hpC.continuousAt)).continuousWithinAt
  · intro a ha b hb hab
    dsimp [g]
    linarith [Real.strictMonoOn_log (hpPos a ha) (hpPos b hb) (hpM ha hb hab)]
  · intro t ht
    refine ⟨by dsimp [g]; linarith [Real.log_neg (hpPos t ht) (hpLt t ht)],?_⟩
    have he := hRun (A t)
    change c.run ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) = pt (prefixParam η z T (p t)) at he
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht),prefixParam,if_neg (hpPos t ht).not_ge] at he
    rw [he]
    rfl

/-- The entire actual stopped record admits its physical time coordinate
on the interior of its canonical parameter. -/
theorem exists_prefix_physical_clock {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T)
    (hlog : e.simpleLiftTo T) (z : ℂ) :
    let c := (e.prefixTo T).map (translate z)
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioo 0 1) ∧ StrictMonoOn g (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, g t < T ∧ value (c.run t) = e.η (g t)+z := by
  obtain ⟨w,hwc,hwi,hw⟩ := hlog
  have hη : ContinuousOn (fun t => e.η t+z) (Iic T) := hgeo.2.2.1.add continuousOn_const
  have hlim : Tendsto (fun t => e.η t+z) atBot (𝓝 z) := by simpa using hgeo.1.add_const z
  have hlog' : ∀ t ≤ T, e.η t+z = Complex.exp (w t)+z := fun t ht => congrArg (·+z) (hw t ht).symm
  have hp := N30_1RayPrefix.prefixTo_map_eq_raw hgeo z
  dsimp at hp ⊢
  rw [hp]
  obtain ⟨E,hE,hEi,-,-,hEr⟩ := N30_1RawClock.exists_raw_clock
    (N30_1NonconstantLift.prefixRaw_no_constant hη hlim hwc hwi hlog')
  apply exists_physical_clock (η := fun t => e.η t+z) (T := T) (z := z) (hη := hη) (hlim := hlim)
    (G := E.symm) E.symm.continuous hEi
  intro t
  simpa only [E.apply_symm_apply] using hEr (E.symm t)

/-- Any nondegenerate actual canonical subpart has a physical time
coordinate, even when the full ray is nonsimple. -/
theorem exists_part_physical_clock {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T)
    (hlog : e.simpleLiftTo T) (z : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    let d := ((e.prefixTo T).map (translate z)).part a b
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioo 0 1) ∧ StrictMonoOn g (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, g t < T ∧ value (d.run t) = e.η (g t)+z := by
  obtain ⟨w,hwc,hwi,hw⟩ := hlog
  have hη : ContinuousOn (fun t => e.η t+z) (Iic T) := hgeo.2.2.1.add continuousOn_const
  have hlim : Tendsto (fun t => e.η t+z) atBot (𝓝 z) := by simpa using hgeo.1.add_const z
  have hlog' : ∀ t ≤ T, e.η t+z = Complex.exp (w t)+z := fun t ht => congrArg (·+z) (hw t ht).symm
  have hp := N30_1RayPrefix.prefixTo_map_eq_raw hgeo z
  dsimp at hp ⊢
  rw [hp]
  obtain ⟨G,hGc,hGi,hRun⟩ := N30_1CanonicalPartClock.exists_part_raw_clock
    (N30_1NonconstantLift.prefixRaw_no_constant hη hlim hwc hwi hlog') ha hab hb
  exact exists_physical_clock (η := fun t => e.η t+z) (T := T) (z := z) hGc hGi hRun

end IGBlueprint.Lib.N30_1PhysicalClock
