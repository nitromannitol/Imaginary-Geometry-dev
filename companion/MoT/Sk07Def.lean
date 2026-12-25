import MoT.Anc_7_1Def
import MoT.LevRegenDef

/-!
# Words for the pieces 7.4 and 7.5 (text §7, "Half-plane", the two uses of the elementary identity)

The reverse driver is `Anc7.Driver`, a forward chord with its driver is a stage `a : IGBlueprint.Stage`.
* `Killed`: case 1, the reverse driver from a separated force up to the first collision;
* `Block`: case 2, the recurrent reverse driver from zero up to the inverse local time of a fixed label;
* `revPath`: the marked driver read backwards; `fwdPath`: the marked driver of a stage, stopped;
* `lastAt`: the last time at which the gap of a stage has a given size;
* `OneForce`: the two words of the library for a chord with one force at the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk07

/-- The marked driver `(U, V)` on `[0,T]` read backwards and centered at `U_T`:
`t ↦ (U_{T-t} - U_T, V_{T-t} - U_T)`, constant after `T`. The first coordinate is `S07A.revDrive U 0 T`. -/
def revPath (U V : ℝ≥0 → ℝ) (T t : ℝ≥0) : ℝ × ℝ := (U (T - min t T) - U T, V (T - min t T) - U T)

/-- The driver and the force point of a stage, on the side `s`, constant after the time `L`. -/
def fwdPath (s : Side) (a : Stage) (L t : ℝ≥0) : ℝ × ℝ := (a.W (min t L), a.V s 0 (min t L))

/-- The last time at which the gap between the driver and the force point on the side `s` has the size `z`.
(`Anc.lastVisit` is the case `s = left`, `z = 1`.) -/
def lastAt (s : Side) (z : ℝ) (a : Stage) : ℝ≥0 := sSup {t : ℝ≥0 | |a.V s 0 t - a.W t| = z}

/-- The two words for a chord with one force of weight `ρ` at `0`, on the side `s`: one mark, or two marks
of which the other one has weight zero (`adjLaw k ρ 0` for the left side, `adjLaw k 0 ρ` for the right side). -/
inductive OneForce (s : Side) (ρ : ℝ) : Word → Prop
  | one : OneForce s ρ (.one s 0 ρ)
  | adjacent : OneForce s ρ (.adjacent (s.select ρ 0) (s.select 0 ρ))

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Case 1.** The reverse driver `eq:chordrev` with `r = k + 2 - w`, from `U_0 = 0`, `V_0 = ± z₀` (the sign
of the side `s`), through its first collision `T`. -/
structure Killed (γ w : ℝ) (s : Side) (z₀ : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (B U V : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) : Prop where
  driver : Anc7.Driver γ (γ ^ 2 + 2 - w) P 𝓕 B U V T
  startU : ∀ᵐ ω ∂P, U 0 ω = 0
  startV : ∀ᵐ ω ∂P, V 0 ω = s.sign * z₀
  hit : ∀ᵐ ω ∂P, V (T ω) ω = U (T ω) ω ∧ ∀ t < T ω, V t ω ≠ U t ω

/-- **Case 2.** The recurrent reverse driver `eq:chordrev` with `r = w + 2`, from `U_0 = V_0 = 0`, with
`Z = V - U ≥ 0`, for all times; `ℓ` is the local time of its zero set, normalized by the count of gaps (the
normalization of `Anc8.ChordPair`), and the stopping time `T` is the inverse local time of the label `u`. -/
structure Block (γ w : ℝ) (u : ℝ≥0) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (B U V : ℝ≥0 → Ω → ℝ) (ℓ : Ω → ℝ≥0 → ℝ≥0) (T : Ω → ℝ≥0) : Prop where
  driver : ∀ N : ℝ≥0, Anc7.Driver γ (w + 2) P 𝓕 B U V fun _ => N
  start : ∀ᵐ ω ∂P, U 0 ω = 0 ∧ V 0 ω = 0
  side : ∀ᵐ ω ∂P, ∀ t, U t ω ≤ V t ω
  clock : ∀ᵐ ω ∂P, Lev.IsClock {t | V t ω = U t ω} (ℓ ω) ∧
    Lev.GapClock (1 / 2 - w / γ ^ 2) {t | V t ω = U t ω} (ℓ ω)
  stop : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)
  label : ∀ᵐ ω ∂P, T ω = Lev.invR (ℓ ω) u

end MoT.Sk07
