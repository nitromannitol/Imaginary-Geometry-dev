import IGBlueprint.Lib.N29_4DriverFlat
import InteractingSLE.Spec.Sec6.Prop65DDSFlat

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito
open InteractingSLE.Sec6.Prop65

/-- A continuous original-clock driver that is constant on capacity flats
descends to a continuous driver on the actual capacity range, whether
that range has a finite endpoint or is unbounded. -/
theorem capContinuous_of_flat {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (hf : ∀ s t, s ≤ t → a.cap s = a.cap t → W s = W t) :
    a.capContinuous W := by
  let V := fun u : ℝ≥0 => W (sInf {s : ℝ≥0 | u ≤ a.cap s})
  let A := fun (T : ℝ≥0) (t : ℝ≥0) (_ : Unit) => (a.cap (min t T) : ℝ)
  let ρ := fun (T : ℝ≥0) (_ : Unit) => T
  let Y := fun (T : ℝ≥0) (t : ℝ≥0) (_ : Unit) => W (min t T)
  have hc (T : ℝ≥0) : IsClockAt (A T) (ρ T) () := by
    refine ⟨NNReal.continuous_coe.comp ((n29_3 a ha).2.2.1.comp
      (continuous_id.min continuous_const)),?_,?_,?_⟩
    · intro s t hst
      exact_mod_cast (n29_3 a ha).2.2.2.1 (min_le_min_right _ hst)
    · simp [A,(n29_3 a ha).2.1]
    · intro t ht
      simp [A,ρ,min_eq_right ht]
  have hY (T : ℝ≥0) : Continuous fun u : ℝ≥0 => Y T (lvl (A T) (ρ T) (fun _ => (u : ℝ)) ()) () := by
    apply continuous_comp_lvl (hc T) (hW.comp (continuous_id.min continuous_const))
    intro s t hst he
    exact hf _ _ (min_le_min_right _ hst) (by exact_mod_cast (show (a.cap (min s T) : ℝ) = (a.cap (min t T) : ℝ) from he))
  have he (T u : ℝ≥0) (hu : u ≤ a.cap T) :
      Y T (lvl (A T) (ρ T) (fun _ => (u : ℝ)) ()) () = V u := by
    let l := lvl (A T) (ρ T) (fun _ => (u : ℝ)) ()
    have hl : l ≤ T := IsClockAt.lvl_le _
    have hl' : l = sInf {s : ℝ≥0 | u ≤ a.cap s} := by
      have h1 : (u : ℝ) ≤ A T T () := by simpa [A] using hu
      unfold l lvl
      rw [if_pos h1]
      congr 1
      ext s
      simp only [mem_setOf_eq,A]
      constructor
      · intro h
        have h' : u ≤ a.cap (min s T) := by exact_mod_cast h
        exact h'.trans ((n29_3 a ha).2.2.2.1 (min_le_left _ _))
      · intro hs
        by_cases hst : s ≤ T
        · simpa [min_eq_left hst] using (show (u : ℝ) ≤ (a.cap s : ℝ) by exact_mod_cast hs)
        · simpa [min_eq_right (le_of_not_ge hst)] using (show (u : ℝ) ≤ (a.cap T : ℝ) by exact_mod_cast hu)
    change W (min l T) = V u
    rw [min_eq_left hl,hl']
  refine ⟨V,?_,?_⟩
  · intro u hu
    obtain ⟨T,rfl⟩ := hu
    by_cases h : ∃ t, a.cap T < a.cap t
    · obtain ⟨t,ht⟩ := h
      apply ((hY t).continuousAt.continuousWithinAt (s := range a.cap)).congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with v hv
        exact (he t v hv.le).symm
      · exact (he t (a.cap T) ht.le).symm
    · have hbound : range a.cap ⊆ Iic (a.cap T) := by
        rintro _ ⟨t,rfl⟩
        exact le_of_not_gt (fun ht => h ⟨t,ht⟩)
      have hc' : ContinuousOn V (range a.cap) :=
        (hY T).continuousOn.congr (fun v hv => (he T v (hbound hv)).symm)
      exact hc' _ (mem_range_self T)
  · funext t
    let l := lvl (A t) (ρ t) (fun _ => (a.cap t : ℝ)) ()
    have hl : l ≤ t := IsClockAt.lvl_le _
    have hcap : a.cap l = a.cap t := by
      have h := (hc t).clock_lvl (L := fun _ => (a.cap t : ℝ)) (by positivity)
      simpa [A,ρ,l,min_eq_left hl] using h
    change W t = V (a.cap t)
    rw [←he t (a.cap t) le_rfl]
    change W t = W (min l t)
    rw [min_eq_left hl]
    exact (hf l t hl hcap).symm

end IGBlueprint.Lib.N29_4
