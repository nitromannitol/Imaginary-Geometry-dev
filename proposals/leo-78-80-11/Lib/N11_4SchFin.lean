import IGBlueprint.Lib.N11_4SchRoot
import IGBlueprint.Lib.N11_4SchEnv

/-! # Node 11.4, the middle of a walk: `ChainPart` from its ten other parts

`CodeStep` is the theorem `codeStep` (`N11_4SchEnv`). -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **`ChainPart` from the parts which are still open.** -/
theorem chainPart_ofC {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (bed : BedStep i k p) (ready : ReadyStep i k p)
    (next : NextStep i k p) (first : FirstStep i k p) (idle : IdleStep i k p) (ker : KerStep) (whole : WholeStep) (rule : RuleStep i k p)
    (back : BackStep i k p) (law : LawPart i k p) : N11_4Sdm.ChainPart N11_4Gek.AdmUsedK i k p :=
  chainPart_of hk hp h1 ⟨bed, ready, next, first, idle, codeStep, ker, whole, rule, back, law⟩

end IGBlueprint.Lib.N11_4Sch
