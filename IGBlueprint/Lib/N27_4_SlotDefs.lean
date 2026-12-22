import IGBlueprint.Lib.N27_4_SlitDefs
import IGBlueprint.Lib.N27_4_SlotField
import IGBlueprint.Lib.N27_4_WallTest

/-! Launches at the wall, plain words, the slots of a gate pair and their boundary data (Node 27.4). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def wallEmbed (F : ℂ → ℂ) := atInfinity (N4_6LaunchGeometry.closedValue F)

def bareCut (a : Stage) (t : ℝ≥0) (f : ℂ → ℂ) (α : ℂ → ℝ) (x : ℝ) : Launch :=
  ⟨Word.bare, wallEmbed (cutTransition a t f x), postCutArg a t f α x⟩

def ThinLaunch (N : Nest) (r : ℝ) (X : Launch) : Prop :=
  X.valid N ∧ X.word = Word.bare ∧
  (∀ t ∈ N.outer.flat, X.wall t ∈ Ioo (-r) r) ∧
  ∀ t ∈ Ioo N.outer.l N.outer.r, Tendsto X.arg (𝓝[H] (t : ℂ)) (𝓝 0)

def PlainWord (k r : ℝ) (w : Word) : Prop :=
  w.ready ∧ ∀ t ∈ Ioo (-r) r, t ≠ 0 →
    t ∉ w.marks ∧ w.heights k t = if t < 0 then -lam k else lam k

def openingLaw (k : ℝ) (N : Nest) (X : Launch) :=
  (paired k X.word).map fun p => X.localField N k p.2

def SlitPath (k : ℝ) (w : Word) (a : Stage) : Prop :=
  ∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
    (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life

def lateContact (G : Set HField) (a b : HField → Curve) (B : HField → Stage)
    (s : ℝ≥0) (T : HField → ℝ) : Set HField :=
  {x | x ∈ G ∧ T x ∈ Ioo (0 : ℝ) 1 ∧ (a x).run (T x) ∈ (b x).trace ∧
    value ((a x).run (T x)) ∉ (B x).track s}

def SlotBoundary (a : Stage) (s : ℝ≥0) (x : ℝ) (f : ℂ → ℂ) (α : ℂ → ℝ) : Prop :=
  MapsTo f H (H \ fillH (a.track s)) ∧ Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (a.η s)) ∧
    ∃ δ > 0, ∃ τ : ℂ → ℂ, EqOn τ (fun z => slitForward a s (f z)) H ∧
      R16.IsRealBoundaryConformal τ x δ ∧ τ (x : ℂ) = 0 ∧
      ∀ u ∈ Ioo (-δ) δ, Tendsto (postCutArg a s f α x) (𝓝[H] (u : ℂ)) (𝓝 0)

def SlotTest (G E : Set HField) (N : Nest) (δ : ℝ) (F : HField → ℂ → ℂ)
    (V C : HField → Curve) : Prop :=
  MeasurableSet E ∧ E ⊆ G ∧ (∀ h ∈ E, WallTest δ (F h) ∧
    (C h).start = pt 0 ∧ (C h).trace ⊆ closure half) ∧
    ∀ h ∈ G, WallTest δ (F h) → (C h).start = pt 0 → (C h).trace ⊆ closure half →
      ∀ L : Launch, L.valid N →
        (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ QuantumZipper.Hbar ∧
          Tendsto (fun u => pt (F h u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
        (h ∈ E ↔ V h = L.segment N (C h))

def gateSlots {δ : ℝ} {g : GatePair} (k : ℝ) (p : CorridorNestSpec g δ)
    (G : Fld p.nx.toNest.middle.inside → Curve) (J : Fld p.ny.toNest.middle.inside → Curve)
    (v : Fld p.obsWin) : Curve × Curve :=
  ((G (slotField p.obsWin p.nx.toNest g.x g.α k v)).map (translate g.x),
   (J (slotField p.obsWin p.ny.toNest g.y g.β k v)).map (translate g.y))

end IGBlueprint.Lib.N27_4
