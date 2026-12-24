import IGBlueprint.Lib.N78_MucVer

/-!
# Node 78.1, `means_exist`: leaves in their exact words, nothing assumed

`side_lower`, `heldTurn_unique` (`HeldRoot.lean`), `heldValue_unique`, `held_harmonic`, `held_measurable`, `held_aemeasurable`, `held_version`
(`MeansFlowRoot.lean`) of the other group, commit 8e0a8bb3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.E3

open IGBlueprint.Lib

section
variable (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
  (D : Chamber) (hD : D ∈ I.disks A second)
include hI hA hD

/-- **`side_lower`**: only the lower lift carries an arc of the positive side. -/
theorem side_lower (E : Curve) (hE : E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) (x : ℝ)
    (hx : 0 < x) (harc : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) : E = (I.pieces A second).1 :=
  N78_Mxs.sideLowerStep I hI A second hA D hD E hE x hx harc

end

/-- **`heldTurn_unique`**: the turn of a chamber is unique. -/
theorem heldTurn_unique (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
    (D : Chamber) (hD : D ∈ I.disks A second) (τ τ' : ℂ → ℝ)
    (h : HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ)
    (h' : HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ') : EqOn τ τ' QuantumZipper.H :=
  N78_Mua.turnStep_low N78_Mxs.sideLowerStep I hI A second hA D hD τ τ' h h'

variable (p : PairParameters)

/-- **`heldValue_unique`**. -/
theorem heldValue_unique (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (x : ℂ) (y y' : ℝ) (h : HeldValueAt p I A second x y)
    (h' : HeldValueAt p I A second x y') : y = y' :=
  N78_Mua.heldUnique hp I hI A second hA x y y' h h'

/-- **`held_harmonic`**. -/
theorem held_harmonic (hp : p.good) (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve)
    (hA : HeldCross I j F A) (o : OuterObservation) :
    Harmonic (heldDomain (o, I, F)) (heldValue p I A (!j)) :=
  N78_Mua.heldHarm hp I hI j F A hA o

/-- **`held_measurable`**. -/
theorem held_measurable (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) : Measurable (heldValue p I A second) ∧
      ∃ c : ℝ, ∀ x ∉ (fun z => value (I.logPoint z)) '' I.openStrip, heldValue p I A second x = c :=
  N78_Mua.held_measurable_end hp I hI A second hA

/-- **`held_aemeasurable`**. -/
theorem held_aemeasurable (hp : p.good) (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, z.2.1.marked ∧ z.2.1.stubMark ∧ z.2.2 ∈ properCurves ∧
      HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2)
      (M.prod volume) :=
  N78_Muc.held_aemeasurable p N78_Mxs.sideLowerStep hp j M h

/-- **`held_version`**. -/
theorem held_version (hp : p.good) (second : Bool) (τ : Measure (AnnularCut × Curve)) [SFinite τ] :
    ∃ g : (AnnularCut × Curve) × ℂ → ℝ, Measurable g ∧
      ∀ᵐ w ∂τ, w.1.marked → HeldPath w.1 w.2 second → ∀ᵐ x, g (w, x) = heldValue p w.1 w.2 second x :=
  N78_Muc.held_version p N78_Mxs.sideLowerStep hp second τ

end IGBlueprint.E3
