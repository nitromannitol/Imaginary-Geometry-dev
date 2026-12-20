import IGBlueprint.Lib.N21_1PairValidity
import IGBlueprint.Lib.N21_1DiskTraceWindow

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew

/-- Rationally cut paths inherit the whole countable window certificate,
including all rational starts in the restarted clock. -/
theorem radialValidityEvent_rest {N : ℕ} {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (h : radialValidityEvent N r) {s : ℚ} (hs : 0≤ s) : radialValidityEvent N (r.rest (s:ℝ).toNNReal) := by
  let s' := (s:ℝ).toNNReal
  have hrc : Continuous (r.rest s').W ∧ ∀ i,Continuous ((r.rest s').V i) :=
    ⟨hc.1.comp (continuous_const.add continuous_id),fun i => (hc.2 i).comp (continuous_const.add continuous_id)⟩
  intro v T x
  rw [decodeRadial_encode hrc]
  have hv : (((max v 0:ℚ):ℝ).toNNReal)=(v:ℝ).toNNReal := by
    by_cases hv : 0≤ v
    · rw [max_eq_left hv]
    · have hv' : (v:ℝ)≤0 := by exact_mod_cast (not_le.1 hv).le
      rw [max_eq_right (not_le.1 hv).le,Rat.cast_zero,Real.toNNReal_zero,Real.toNNReal_of_nonpos hv']
  have hm : (((s+max v 0:ℚ):ℝ).toNNReal)=s'+(v:ℝ).toNNReal := by
    rw [Rat.cast_add,Real.toNNReal_add (by exact_mod_cast hs) (by exact_mod_cast le_max_right v 0),hv]
  have he : (r.rest s').rest (v:ℝ).toNNReal = r.rest (s'+(v:ℝ).toNNReal) := by
    cases r
    simp [Radial.rest,add_assoc,tsub_tsub,ENNReal.coe_add]
  have hh := h (s+max v 0) T x
  rw [decodeRadial_encode hc,hm] at hh
  change wordWindowEvent N (T:ℝ).toNNReal x ((r.rest s').rest (v:ℝ).toNNReal)
  rwa [he]

/-- The certificate gives a traced window at each rational start with
positive rational length strictly within the lifetime. -/
theorem radialValidityEvent_traced {N : ℕ} {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (h : radialValidityEvent N r) {s T x : ℚ} (hs : 0≤ s) (hT : 0<T)
    (hsl : (((s+T:ℚ):ℝ).toNNReal:ℝ≥0∞)<r.life)
    (hav : ∀ i : Fin N,AvoidsMod x (r.V i.val (s:ℝ).toNNReal)) :
    WinTracedE r.W (s:ℝ).toNNReal T x := by
  let s' := (s:ℝ).toNNReal
  let T' := (T:ℝ).toNNReal
  have hs0 : (0:ℝ)≤(s:ℝ) := by exact_mod_cast hs
  have hT0 : (0:ℝ)≤(T:ℝ) := by exact_mod_cast hT.le
  have hst : ((s'+T':ℝ≥0):ℝ≥0∞)<r.life := by
    rwa [Rat.cast_add,Real.toNNReal_add hs0 hT0] at hsl
  have hTl : (T':ℝ≥0∞)<(r.rest s').life := by
    change (T':ℝ≥0∞)<r.life-s'
    rw [lt_tsub_iff_left,← ENNReal.coe_add]
    exact hst
  have hRest : Continuous (r.rest s').W ∧ ∀ i,Continuous ((r.rest s').V i) :=
    ⟨hc.1.comp (continuous_const.add continuous_id),fun i => (hc.2 i).comp (continuous_const.add continuous_id)⟩
  have hcert := h s T x
  rw [decodeRadial_encode hc] at hcert
  have hwin := wordWindowEvent_traced hRest hcert hTl (fun i => by simpa only [Radial.rest,add_zero,s'] using hav i)
  rw [show (T':ℝ)=T from Real.coe_toNNReal _ hT0] at hwin
  have hwin' : WinTracedE (shiftW r.W s') 0 T x := hwin
  simpa only [add_zero,s'] using IGBlueprint.Lib.RMk.winTracedE_shift.1 hwin'

end IGBlueprint.Lib.N21_1Pair
