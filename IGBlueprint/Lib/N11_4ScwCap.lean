import IGBlueprint.Lib.N11_4ScwAsm
import IGBlueprint.Lib.N11_4ScwRea

/-! # Node 11.4, the middle of a walk: `CapWish` from its open parts

`Ready.clean` has the corrected clause, so every state is `Neat`. -/

set_option autoImplicit false
open Set

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm

theorem Neat.of_ready {A : Scheme} {Φ : N11_4Sde.Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} (h : Ready Φ N₀ B₀ z) : Neat Φ z := fun hb v hv h0 hw =>
  ((h.clean v hv h0).1 hw).resolve_right fun k => hb k.1

/-- **`CapWish` from the six steps on one gate, the gates, and the two laws.** -/
theorem capWish_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k)
    (s₁ : ShutStep) (s₂ : NextStep) (s₃ : RunStep) (s₄ : N11_4Sqh.LocStepF) (s₅ : N11_4Sqh.SealStepF) (s₆ : FamStep)
    (w₁ : GateStep Adm i k p) (w₃ : LawStep Adm i k p) (w₄ : RecStep Adm i k p) : CapWish Adm i k p :=
  capWish_of_neat (fun _ _ _ _ _ => Neat.of_ready) (capWishN_of hk s₁ s₂ s₃ s₄ s₅ s₆ w₁ (readStep Adm i k p) w₃ w₄)

end IGBlueprint.Lib.N11_4Scw
