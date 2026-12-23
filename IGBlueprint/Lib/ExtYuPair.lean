import IGBlueprint.Lib.ExtYuPairLaw

/-!
# Yu's proposition for zero powers

The two orders of sampling the pair of curves give the same measure of every rectangle.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint

/-- **Yu's identity for zero powers.** -/
theorem pairStatement : N5_3Fin.PairStatement :=
  fun _ _ hk _ hw _ _ hρ ht _ _ hA hB => rectangle hk hw hρ ht hA hB

end IGBlueprint.Lib.ExtYu
