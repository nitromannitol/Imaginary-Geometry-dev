import IGBlueprint.Lib.N79_1FsvTxt
import IGBlueprint.Lib.N79_1FstHgt

/-!
# Node 79.1, second line: `BaseStep`

The proof of `N79_1Fst.foreHeightStep`, where the field is centred because of `Starts` and not because of `JointAt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fsv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fst

variable {p : PairParameters}

/-- The field of the disc is centred by the word of the gap. -/
theorem centred_of_starts (hp : p.good) {E : Set DiskField} (hEa : Full E) {v : ℝ} {φ : Smp p → DiskField} (h : Starts p v φ) :
    ∀ᵐ k ∂wpField (ps p).r, φ k - fmean p v (gap p k) ∈ E := by
  have i0 := N79_1Fst.prob_wp hp
  have hz : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points dWin) := continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet
  have h3 := ((N25_2.gff_iff hz).1 (noise hp h)).2.2
  filter_upwards [hEa h3] with k hk
  simpa only [N25_2.regular_zero, sub_zero] using hk

/-- **`BaseStep`.** -/
theorem baseStep : BaseStep := by
  intro p hp v φ hφ
  have hs := ps_good hp
  obtain ⟨E, hE, hEa, hsep⟩ := exists_centred
  obtain ⟨b, φ₁, hP⟩ := exists_parts hp v hE hEa
  filter_upwards [centred_of_starts hp hEa hφ, centred_of_starts hp hEa hP.starts, hφ.matches', hP.starts.matches', hP.eq, hP.red, hP.cen,
    N79_1For.ae_one hp (level_one hs hE hEa), N79_1For.ae_one hp (N40_2Rep.ae_generated hs)] with k a1 a2 a3 a4 a5 a6 a7 a8 a9 i hi
  obtain ⟨j, hj⟩ := N79_1Fst.sheets a3 a4
  have h0 := hsep _ _ _ _ a1 a2 hj
  rw [hj, h0, N25_2Pin.shift_zero, a5]
  obtain ⟨b₁, hb₁, hc₁⟩ := a8 i hi
  exact read_turn a9 (level_b hsep a6 a7 hb₁ hc₁)

end IGBlueprint.Lib.N79_1Fsv
