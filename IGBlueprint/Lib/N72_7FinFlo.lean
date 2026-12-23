import IGBlueprint.Lib.N72_7FinFloAsm
import IGBlueprint.Lib.N72_7FinFlkAsm

/-!
# Node 72.7, `OnceStep`, from two laws

`onceStep_of_steps`: `OnceStep` from 42.2, the band from the root (`N72_3Fin.RootStep`, which `flankStep_of` also has), `CutStep` and `LeftStep`. `flankStep_of_once`: `FlankStep` from these four, with the
three proved parts of U7SF and U7IM left as arguments.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Flk (OnceStep DenseStep InjStep MarkStep nic_ae flankStep_of)

/-- **`OnceStep` from its two parts.** -/
theorem onceStep_of_steps (h42 : N72_2Fin.Open42_2L) (hR : N72_3Fin.RootStep) (s1 : CutStep) (s2 : LeftStep) : OnceStep :=
  onceStep_of h42 (fun _ _ _ hK h1 h2 => nic_ae hR hK h1 h2) s1 s2

/-- `FlankStep` with `OnceStep` replaced by its two parts. -/
theorem flankStep_of_once (h42 : N72_2Fin.Open42_2L) (hR : N72_3Fin.RootStep) (t1 : DenseStep) (t2 : InjStep) (t3 : MarkStep) (s1 : CutStep) (s2 : LeftStep) : Fnr.FlankStep :=
  flankStep_of h42 hR t1 t2 t3 (onceStep_of_steps h42 hR s1 s2)

end IGBlueprint.Lib.N72_7Fin.Flo
