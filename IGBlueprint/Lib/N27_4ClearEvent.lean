import IGBlueprint.Lib.N27_4ClearFamily
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N62_4StageGraph

/-!
# Node 27.4: truly clear caps, and the three facts about them

Interface between the pieces of 27.4. `clearEvent j` is the event on which the visible cap `j`
is read off (`localRec_Bobs`), its image avoids the whole reference receiver (`CapClear`), and it
lies in the sector between the later receiver and the incoming curve (`CapSide`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- Stage of the receiver (`S_x`) in the reference pair. -/
def refReceiver (k : ℝ) (e : Side) (g : GatePair) (h : HField) : Stage :=
  let d := e.sign * g.height k
  e.select (N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d)))
    (N62_4.uniformStageGraph ((k, refWordL k d), h))

/-- Stage of the incoming curve (`S_y`) in the reference pair. -/
def refIncoming (k : ℝ) (e : Side) (g : GatePair) (h : HField) : Stage :=
  let d := e.sign * g.height k
  e.select (N62_4.uniformStageGraph ((k, refWordL k d), h))
    (N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d)))

/-- The visible field of the corridor (`T_p` in the older files). -/
def refVisible {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ) (h : HField) : Fld p.obsWin :=
  coordField p.obsWin (f₀ h) (a₀ h) (chi k)
    (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))

/-- The open cap avoids the whole receiver. Its boundary lies partly on the receiver, so there is
no positive distance. -/
def CapClear (f : ℂ → ℂ) (S : Stage) (F : ℂ → ℂ) : Prop :=
  ∀ z ∈ halfDisk 4, ∀ t : ℝ≥0, f (F z) ≠ S.η t

def clearEvent {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ)
    (j : LocalRecSpec p) : Set HField :=
  {h | refVisible k e g p f₀ a₀ h ∈ localRec_Bobs Ψ e j ∧
    CapClear (f₀ h) (refReceiver k e g h) (localRec_F Ψ j (refVisible k e g p f₀ a₀ h)) ∧
    CapSide Ψ j (refVisible k e g p f₀ a₀ h)}

/-- Reference measure on the corridor event. -/
def refLaw (k : ℝ) (e : Side) (g : GatePair) (E : Set HField) : Measure HField :=
  ((refWordL k (e.sign * g.height k)).field k).restrict E

/-- Piece 3, first conclusion. -/
def ClearNull {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) (E : Set HField) (f₀ : HField → ℂ → ℂ)
    (a₀ : HField → ℂ → ℝ) : Prop :=
  ∀ (j : LocalRecSpec p) (S : Set (Curve × Fld (hCap 2))), MeasurableSet S →
    localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) S = 0 →
    ∀ᵐ h ∂refLaw k e g E, h ∈ clearEvent k e g p Ψ f₀ a₀ j →
      localRec_segObs Ψ e k j (refVisible k e g p f₀ a₀ h) ∉ S

/-- Piece 3, second conclusion. -/
def ClearValid {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) (E : Set HField) (f₀ : HField → ℂ → ℂ)
    (a₀ : HField → ℂ → ℝ) : Prop :=
  ∀ j : LocalRecSpec p, ∀ᵐ h ∂refLaw k e g E, h ∈ clearEvent k e g p Ψ f₀ a₀ j →
    let w := refVisible k e g p f₀ a₀ h
    (localRec_Robs Ψ j w).valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2)

/-- Piece 5, conclusion. -/
def ClearCover {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) (E : Set HField) (f₀ : HField → ℂ → ℂ)
    (a₀ : HField → ℂ → ℝ) : Prop :=
  ∀ᵐ h ∂refLaw k e g E,
    let w := refVisible k e g p f₀ a₀ h
    let a := boundaryPassage k g.α (Ψ w).1
    let b := boundaryPassage k g.β (Ψ w).2
    ∀ q ∈ a.gateContacts b, p.captures a b q →
      ∃ j, h ∈ clearEvent k e g p Ψ f₀ a₀ j ∧ (localRec_Robs Ψ j w).covers a b q.1 q.2

end IGBlueprint.Lib.N27_4
