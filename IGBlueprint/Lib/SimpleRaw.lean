import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N1_1DilStage

/-!
# The curve of an injective map is simple
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.SimpleRaw

open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N1_1

/-- The curve of an injective map. -/
theorem simple_ofRaw {p : RawCurve} (hp : Function.Injective p) :
    (Curve.ofRaw p).Simple ∧ (Curve.ofRaw p).start = p 0 ∧ (Curve.ofRaw p).finish = p 1 ∧
      (Curve.ofRaw p).openTrace ⊆ p '' {u | u ≠ 0 ∧ u ≠ 1} := by
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · have h01 := eq_of_clock_eq p (zero_le_one : (0 : unitInterval) ≤ 1) (by rw [clock_zero, ← h])
      exact absurd (hp h01) zero_ne_one
  have key : ∀ t (ht : t ∈ unitInterval), ∃ u, Phi p u = ⟨t, ht⟩ ∧ (Curve.ofRaw p).run t = p u := by
    intro t ht
    obtain ⟨u, hu⟩ := Phi_surj p hL ⟨t, ht⟩
    refine ⟨u, hu, ?_⟩
    rw [run_mk _ ht, rep_ofRaw hL, ← hu, q_Phi p hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    obtain ⟨u, hu, hu'⟩ := key s hs
    obtain ⟨v, hv, hv'⟩ := key t ht
    have h1 : (Curve.ofRaw p).run s = (Curve.ofRaw p).run t := hst
    rw [hu', hv'] at h1
    rw [hp h1, hv] at hu
    exact (congrArg Subtype.val hu).symm
  · obtain ⟨u, hu, hu'⟩ := key 0 (by simp)
    have : p u = p 0 := eq_of_Phi_eq p hL (by rw [hu, Phi_zero p hL]; rfl)
    exact hu'.trans this
  · obtain ⟨u, hu, hu'⟩ := key 1 (by simp)
    have : p u = p 1 := eq_of_Phi_eq p hL (by rw [hu, Phi_one p hL]; rfl)
    exact hu'.trans this
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, hu'⟩ := key t ⟨ht.1.le, ht.2.le⟩
    refine ⟨u, ⟨?_, ?_⟩, hu'.symm⟩
    · rintro rfl
      rw [Phi_zero p hL] at hu
      exact ht.1.ne (congrArg Subtype.val hu)
    · rintro rfl
      rw [Phi_one p hL] at hu
      exact ht.2.ne' (congrArg Subtype.val hu)

end IGBlueprint.Lib.SimpleRaw
