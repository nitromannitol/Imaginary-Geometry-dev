import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.LevBasic
import MoT.S07ADef

/-! # Definitions and lemmas for `Anc_7_1` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc7

/-- The path of a real process as a function on the real line (constant before time zero). -/
def line {Ω : Type} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ := U t.toNNReal ω

/-- **The marked reverse driver `eq:chordrev`** through the finite stopping time `T`: the force `V` and
the driving point `U` are adapted, `dV = -2 dt/Z`, `dU = γ dB - r dt/Z` with `Z = V - U`; the gap has one
weak sign, `1/Z` is integrable and the zeros of `Z` form a null set (`S07A.RevMarked`). -/
structure Driver (γ r : ℝ) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (B U V : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) : Prop where
  brown : IsBrownianReal B P
  filt : Lev.IsIncrFilt 𝓕 B P
  adaptedU : ∀ t, Measurable[𝓕 t] (U t)
  adaptedV : ∀ t, Measurable[𝓕 t] (V t)
  stop : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)
  marked : ∀ᵐ ω ∂P, S07A.RevMarked (line U ω) (line V ω) 0 (T ω)
  drive : ∀ᵐ ω ∂P, ∀ t ≤ T ω,
    U t ω = U 0 ω + γ * B t ω - r * ∫ x in (0 : ℝ)..t, (line V ω x - line U ω x)⁻¹

end MoT.Anc7
