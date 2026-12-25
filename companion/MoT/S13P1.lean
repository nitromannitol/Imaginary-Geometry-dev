import MoT.S13P1G
import MoT.S13P1H
import MoT.S13P1E

/-!
# 13.P1: the middle sector is a regular chain (`17-splits.tex` 90 to 131)

The, word for word. The cut `(2, w)` of a thick wedge shows the right bank of the chain of `P_w`, the cut `(w, 2)` the left
bank (part G). Both cuts give the same chain of surfaces (part H), and what is known of one bank depends on this chain only (part E, 13.R1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint

namespace MoT.S13P1

open MoT.Anc MoT.Sk13

/-- **13.P1.** For `0 < w ≤ k/2` the law `P_w` is represented by a probability law on regular chains with infinite banks; for `w < k/2` these are
chains of finite disks (`ThinChain`). -/
theorem middle_regular {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w ≤ γ ^ 2 / 2) :
    ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ Represents γ w ρ ∧ (∀ᵐ r ∂ρ, RegChain γ r ∧ InfBanks γ r) ∧
      (w < γ ^ 2 / 2 → ∀ᵐ r ∂ρ, ThinChain γ r) := by
  have h2 : γ ^ 2 / 2 < 2 := by have := hγ.1; have := hγ.2; nlinarith
  have hR := fun s => exists_side hγ two_pos hw (by linarith) s
  have hL := fun s => exists_side hγ hw two_pos (by linarith) s
  have hlaw := middle_law hγ hw (fun v hv => (raw_thick hγ hv.le).mono fun r hr => hr.reg)
    (fun i => by fin_cases i; exacts [(hL .left).1, (hL .right).1]) (fun i => by fin_cases i; exacts [(hR .left).1, (hR .right).1])
  obtain ⟨-, ρ, iρ, e, h⟩ := hR .right
  obtain ⟨-, ρ', iρ', e', h'⟩ := hL .left
  have heq : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ) := e.trans (hlaw.trans e'.symm)
  have hall : ∀ᵐ r ∂ρ, RegChain γ r ∧ InfBanks γ r ∧ (w < γ ^ 2 / 2 → ThinChain γ r) := by
    filter_upwards [h, S13R1.lift_plain heq (h'.mono fun r hr => hr.1.good) (h'.mono fun r hr => hr.2)] with r hr ⟨r', hr', er⟩
    exact regular hr.1 fun s => by
      cases s
      exacts [hr'.congr er, hr.2]
  exact ⟨ρ, iρ, ⟨(measurable_plainBeads γ).aemeasurable, e⟩, hall.mono fun r hr => ⟨hr.1, hr.2.1⟩, fun hlt => hall.mono fun r hr => hr.2.2 hlt⟩

end MoT.S13P1
