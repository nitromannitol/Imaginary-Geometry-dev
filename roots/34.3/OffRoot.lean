/-
Root file, not part of the library: it derives `off_reading` from the pieces below; the open ones carry `sorry`.

Open: `off_window`, `off_transport` (not refereed).
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N34_3_NoiseDefs`.
-/
import IGBlueprint.S29Cones
import IGBlueprint.Lib.N34_3_NoiseDefs

/-! Sub-root of `off_reading` (piece of `NoiseGivenRoot.lean`, node 34.3, card 14, step 7).

In the full slit coordinates the disk is the left pocket of the chord. Its closure
holds the chord and the whole grounded ray, so the complement window of the disk is
the image of the right pocket (`off_window`). The field there is the inverse
coordinate change of the right pocket field, measurably in the grounded ray and the
chord (`off_transport`). `off_reading_of` is derived from the two. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- The image in the plane of the right pocket, translated to `z`. -/
def otherWindow (k : ℝ) (z : ℂ) (γ : Ω → Fin 2 → Ray)
    (q : Side → Ray × Curve → Pocket) (x : Ω) : Window :=
  win ((fun w => w + z) '' ((fullLens k (rayA γ x)).project ''
    points (q .right (rayA γ x, chordT k γ x)).dom))

/-- Piece G: the complement window of the disk is the image of the right pocket. -/
theorem off_window (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) (w : ℂ)
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    ∀ᵐ x ∂rightEvent k P z h w,
      win (closure (points ((rightLens k z w L R x).window z)))ᶜ =
        otherWindow k z γ q x := by
  sorry

/-- Piece T: the field on that window is a measurable function of the grounded ray,
the chord and the right pocket field. -/
theorem off_transport (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) (w : ℂ)
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    ∃ Φ : Ray × Curve × HField → Patch, Measurable Φ ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        (⟨otherWindow k z γ q x,
          restrictField (otherWindow k z γ q x) (wallSection k L h x)⟩ : Patch) =
          Φ (rayA γ x, chordT k γ x, pocketV k γ H q .right x) := by
  sorry

theorem off_reading_of (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) (w : ℂ)
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    ∃ Φ : Ray × Curve × HField → Patch, Measurable Φ ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        offDisk (rightLens k z w L R x) z (wallSection k L h x) =
          Φ (rayA γ x, chordT k γ x, pocketV k γ H q .right x) := by
  obtain ⟨Φ, hΦ, hT⟩ := off_transport k P z h L R H γ S h29_7 h29_8 hfull w q hq
  have hG := off_window k P z h L R H γ S h29_7 h29_8 hfull w q hq
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [hG, hT] with x h1 h2
  rw [← h2]
  unfold offDisk
  dsimp only
  rw [h1]

end IGBlueprint.Lib.N34_3

end

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself, and every non-standard axiom. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  let mut blind : Array Name := #[]
  while !st.isEmpty do
    let m := st.back!
    st := st.pop
    let some ci := env.find? m | continue
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains m do out := out.push m
    if let .thmInfo t := ci then
      if t.value.hasSyntheticSorry then blind := blind.push m
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then out := out.push m
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open, {seen.size} constants seen\n{"\n".intercalate (out.toList.map toString)}\nERRORS {blind.toList}"

#leftovers IGBlueprint.Lib.N34_3.off_reading_of
