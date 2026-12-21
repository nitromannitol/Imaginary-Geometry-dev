import IGBlueprint.Lib.N21_1PairCodeAt
import Mathlib.Probability.Process.Stopping

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad exists_dyad_btwn)

/-- First dyadic failure, capped at a deterministic finite horizon. -/
def diskDyadStopTop (T : ℝ≥0) (bad : ℝ≥0 → Prop) : WithTop ℝ≥0 :=
  min (T:WithTop ℝ≥0) (⨅ j : ℕ × ℕ,if bad (dyad j.1 j.2) then (dyad j.1 j.2:WithTop ℝ≥0) else ⊤)

theorem diskDyadStopTop_ne_top (T : ℝ≥0) (bad : ℝ≥0 → Prop) : diskDyadStopTop T bad≠⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)

def diskDyadStop (T : ℝ≥0) (bad : ℝ≥0 → Prop) : ℝ≥0 :=
  (diskDyadStopTop T bad).untop (diskDyadStopTop_ne_top T bad)

@[simp] theorem diskDyadStop_coe (T : ℝ≥0) (bad : ℝ≥0 → Prop) :
    (diskDyadStop T bad:WithTop ℝ≥0)=diskDyadStopTop T bad := WithTop.coe_untop _ _

theorem diskDyadStop_le (T : ℝ≥0) (bad : ℝ≥0 → Prop) : diskDyadStop T bad≤T := by
  exact_mod_cast (show (diskDyadStop T bad:WithTop ℝ≥0)≤(T:WithTop ℝ≥0) by rw [diskDyadStop_coe];exact min_le_left _ _)

theorem diskDyadStop_le_bad (T : ℝ≥0) (bad : ℝ≥0 → Prop) (j k : ℕ) (h : bad (dyad j k)) :
    diskDyadStop T bad≤dyad j k := by
  have hh : diskDyadStopTop T bad≤(dyad j k:WithTop ℝ≥0) := by
    apply (min_le_right _ _).trans
    exact (iInf_le _ (j,k)).trans (by rw [if_pos h])
  exact_mod_cast (show (diskDyadStop T bad:WithTop ℝ≥0)≤(dyad j k:WithTop ℝ≥0) by rwa [diskDyadStop_coe])

theorem diskDyadStop_good_before (T : ℝ≥0) (bad : ℝ≥0 → Prop) (j k : ℕ)
    (h : dyad j k<diskDyadStop T bad) : ¬bad (dyad j k) := fun hb =>
  (not_le_of_gt h) (diskDyadStop_le_bad T bad j k hb)

theorem le_diskDyadStop_of_good (T : ℝ≥0) (bad : ℝ≥0 → Prop) {t : ℝ≥0} (ht : t≤T)
    (h : ∀ j k : ℕ,dyad j k<t → ¬bad (dyad j k)) : t≤diskDyadStop T bad := by
  have hh : (t:WithTop ℝ≥0)≤diskDyadStopTop T bad := by
    apply le_min (by exact_mod_cast ht)
    apply le_iInf
    intro j
    by_cases hj : bad (dyad j.1 j.2)
    · rw [if_pos hj]
      exact_mod_cast le_of_not_gt (fun ht => h j.1 j.2 ht hj)
    · rw [if_neg hj]
      exact le_top
  exact_mod_cast (show (t:WithTop ℝ≥0)≤(diskDyadStop T bad:WithTop ℝ≥0) by rwa [diskDyadStop_coe])

/-- Dyadic failure is a genuine stopping time when each failure event
is measurable at its sampled clock. -/
theorem isStoppingTime_diskDyadStop {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    [F.IsRightContinuous] (T : ℝ≥0) (bad : Ω → ℝ≥0 → Prop)
    (hbad : ∀ j k : ℕ,MeasurableSet[F (dyad j k)] {ω | bad ω (dyad j k)}) :
    IsStoppingTime F (fun ω => (diskDyadStop T (bad ω):WithTop ℝ≥0)) := by
  simp only [diskDyadStop_coe]
  have hτ (j : ℕ × ℕ) : IsStoppingTime F (fun ω => if bad ω (dyad j.1 j.2) then (dyad j.1 j.2 : WithTop ℝ≥0) else ⊤) := by
    intro t
    by_cases ht : dyad j.1 j.2≤t
    · have he : {ω | (if bad ω (dyad j.1 j.2) then (dyad j.1 j.2:WithTop ℝ≥0) else ⊤)≤t}=
        {ω | bad ω (dyad j.1 j.2)} := by
          ext ω
          by_cases hω : bad ω (dyad j.1 j.2)
          · simp only [mem_setOf_eq,if_pos hω,hω,ite_true,iff_true]
            exact_mod_cast ht
          · simp only [mem_setOf_eq,if_neg hω,hω,iff_false]
            exact fun h => WithTop.coe_ne_top (top_le_iff.1 h)
      rw [he]
      exact F.mono ht _ (hbad j.1 j.2)
    · have he : {ω | (if bad ω (dyad j.1 j.2) then (dyad j.1 j.2:WithTop ℝ≥0) else ⊤)≤t} = ∅ := by
        ext ω
        by_cases hω : bad ω (dyad j.1 j.2)
        · simp only [mem_setOf_eq,if_pos hω,mem_empty_iff_false,iff_false]
          exact_mod_cast ht
        · simp only [mem_setOf_eq,if_neg hω,mem_empty_iff_false,iff_false]
          exact fun h => WithTop.coe_ne_top (top_le_iff.1 h)
      rw [he]
      exact @MeasurableSet.empty _ (F t)
  exact (isStoppingTime_const F T).min (IsStoppingTime.iInf hτ)

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskDyadStopTop
#print axioms IGBlueprint.Lib.N21_1Pair.diskDyadStop_coe
#print axioms IGBlueprint.Lib.N21_1Pair.diskDyadStop_le
#print axioms IGBlueprint.Lib.N21_1Pair.diskDyadStop_le_bad
#print axioms IGBlueprint.Lib.N21_1Pair.diskDyadStop_good_before
#print axioms IGBlueprint.Lib.N21_1Pair.le_diskDyadStop_of_good
#print axioms IGBlueprint.Lib.N21_1Pair.isStoppingTime_diskDyadStop
