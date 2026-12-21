import IGBlueprint.Lib.N29_6ExitTransfer

/-!
# Node 29.6 (Stage 4): Root Assembly (`n29_6_of_exitUnique`)

Provides the exact root theorems for Node 29.6 (`IGBlueprint.n29_6`), strictly `S29Banks`-free
and `S22`-free:
1. **`n29_6_rayLaw`** (100% unconditional): exact Clause 1 of `IGBlueprint.n29_6`.
2. **`n29_6_of_exitUnique`**: exact full `IGBlueprint.n29_6` conclusion, parameterized only by
   the sole open upstream premise `∀ U m, properData U m → ExitUniquePremise p U m` (verbatim
   supplied by `fun U m hU V hV => ((n22_1 p U m hp hU).1 V hV).1` once `IGBlueprint.n22_1` lands).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_6

open IGBlueprint

/-- Exact Clause 1 of `IGBlueprint.n29_6` (100% unconditional; zero open upstream premises). -/
theorem n29_6_rayLaw (p : Seed) (hp : p.good) (hk : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∀ t, FreshTip e t → BanksAt e t :=
  ae_banksAt_rayLaw p hp hk

/-- Exact full root theorem for `IGBlueprint.n29_6`, parameterized only by `n22_1` exit-law
uniqueness (`ExitUniquePremise`). -/
theorem n29_6_of_exitUnique (p : Seed) (hp : p.good) (hk : p.q < 4)
    (hUniq : ∀ U m, properData U m → ExitUniquePremise p U m) :
    (∀ᵐ e ∂p.rayLaw, ∀ t, FreshTip e t → BanksAt e t) ∧
    ∀ U m, properData U m → ∀ V, exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, FreshTip x.1 t → BanksAt x.1 t :=
  ⟨ae_banksAt_rayLaw p hp hk, fun U m hU V hV =>
    ae_banksAt_exitJoint_of_exitUnique p hp hk hU (hUniq U m hU) hV⟩

end IGBlueprint.Lib.N29_6
