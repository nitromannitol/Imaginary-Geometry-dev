import InteractingSLE.Foundations.Loewner.Capacity

/-!
# Words for the reverse half-plane flow with a marked point (text §7, "Half-plane", 7.1)

The driver `U` and the force point `V` are functions `ℝ → ℝ` of which only the values on the time
interval in question count. The flow itself is `QuantumZipper.revMap`, the forward flow is
`QuantumZipper.fwdMap`; compact hulls are `InteractingSLE.IsHPHull`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open QuantumZipper (H revMap)

namespace MoT.S07A

/-- The centered reverse map `F_{s,t}(z) = g_{s,t}(z + U_s) - U_t` of the text: the reverse flow
driven by the increments of `U` after time `s`, run for the time `t - s`. -/
def FRev (U : ℝ → ℝ) (s t : ℝ) : ℂ → ℂ := revMap (fun r => U (s + r) - U s) (t - s)

/-- The uncentered reverse map `g_{s,t}`: the solution of `∂_t g = -2 / (g - U_t)`, `g_{s,s} = id`
(this is proved in `MoT.S07A.reverse_flow`). -/
def gRev (U : ℝ → ℝ) (s t : ℝ) (z : ℂ) : ℂ := FRev U s t (z - U s) + U t

/-- `F_{s,t}(z) = g_{s,t}(z + U_s) - U_t`. -/
theorem FRev_eq (U : ℝ → ℝ) (s t : ℝ) (z : ℂ) : FRev U s t z = gRev U s t (z + U s) - U t := by
  simp [gRev]

/-- The driver of `[s,t]` read backwards and started at `0`: `v ↦ U_{t-v} - U_t` for
`0 ≤ v ≤ t - s`, constant outside this interval. -/
def revDrive (U : ℝ → ℝ) (s t : ℝ) : ℝ → ℝ := QuantumZipper.B2.vrev (fun r => U (s + r)) (t - s)

/-- **Marked reverse driver** on `[s,t]`: driving point `U`, force point `V`, with a gap `V - U` of
one weak sign, whose zeros form a null set and whose inverse is integrable, and with
`V_r = V_s - 2 ∫_s^r dx / (V_x - U_x)`. (At a zero of the gap `2/0 = 0`, as in the text.) -/
structure RevMarked (U V : ℝ → ℝ) (s t : ℝ) : Prop where
  le : s ≤ t
  contU : ContinuousOn U (Icc s t)
  contV : ContinuousOn V (Icc s t)
  side : (∀ r ∈ Icc s t, 0 ≤ V r - U r) ∨ (∀ r ∈ Icc s t, V r - U r ≤ 0)
  null : volume {r ∈ Icc s t | V r - U r = 0} = 0
  int : IntegrableOn (fun r => |V r - U r|⁻¹) (Icc s t)
  eq : ∀ r ∈ Icc s t, V r = V s - 2 * ∫ x in s..r, (V x - U x)⁻¹

/-- **Marked forward driver** on `[0,T]`: the same with the forward equation
`O_v = O_0 + 2 ∫_0^v dx / (O_x - W_x)`, for a driver `W` started at `0`. -/
structure FwdMarked (W O : ℝ → ℝ) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  zero : W 0 = 0
  contW : ContinuousOn W (Icc 0 T)
  contO : ContinuousOn O (Icc 0 T)
  side : (∀ r ∈ Icc 0 T, 0 ≤ O r - W r) ∨ (∀ r ∈ Icc 0 T, O r - W r ≤ 0)
  null : volume {r ∈ Icc 0 T | O r - W r = 0} = 0
  int : IntegrableOn (fun r => |O r - W r|⁻¹) (Icc 0 T)
  eq : ∀ v ∈ Icc 0 T, O v = O 0 + 2 * ∫ x in (0 : ℝ)..v, (O x - W x)⁻¹

end MoT.S07A
