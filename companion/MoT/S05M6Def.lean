import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# Word for piece 5.M6: a function which is known from a σ-algebra up to a null set

`IGBlueprint.Known P 𝒟 A` is the word for one event `A`; `KnownBy 𝒟 P f` is the same for a function.
Charts of the text are conformal only almost surely, so their readings are known only up to null sets,
and a null set need not lie in `𝒟`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace MoT.S05M6

/-- `f` is almost surely equal to a `𝒟`-measurable function. For `𝒟` the σ-algebra of the
probability space this is `AEMeasurable f P` (`knownBy_self`). -/
def KnownBy {Ω α : Type} [MeasurableSpace α] (𝒟 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → α) : Prop := ∃ g : Ω → α, Measurable[𝒟] g ∧ f =ᵐ[P] g

end MoT.S05M6
