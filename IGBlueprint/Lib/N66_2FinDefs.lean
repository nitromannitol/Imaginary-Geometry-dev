import IGBlueprint.S66CarriedData
import IGBlueprint.Lib.N64_8FinDefs
import IGBlueprint.Lib.N23_1FinMono

/-!
# Node 66.2: the statement, and the steps

The proof works for one realization and does not need the hypothesis on the fusion.
* `Loc W L R w σ G`: what is used of one traversal, read in the local capacity `t`: the local driver `W` and the edges `L`, `R`, the global
  driver `w`, the global time `σ t`, and the inclusion `G t` of the local half-plane in the disk.
* `GrowStep`: 64.8 gives `Loc`.
* `CoreStep`: in `Loc`, no force of `w` is read by a point between the edges.
* `RadStep` (random): the radial path is generated at all its restarts, and each mark of the word is a force of its driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
export IGBlueprint.Lib.N64_8Fin (Tra Tra.mk)

/-! ### The statement -/

section Rep

/-- `Transit.rawTime`. -/
def rawTime (j : Tra) (t : ℝ≥0) := Function.invFun j.cap t
/-- `Transit.globalTime`. -/
def globalTime (j : Tra) (t : ℝ≥0) := j.radialTime (rawTime j t)
/-- `Transit.edge`. -/
def edge (j : Tra) (e : Side) (t : ℝ≥0) := j.raw.edge e (rawTime j t)
/-- `Transit.opening`. -/
def opening (j : Tra) (t : ℝ≥0) := j.inc (rawTime j t)

/-- `Transit.untouched`. -/
def untouched (j : Tra) (t : ℝ≥0) :=
  let s := globalTime j t
  let L := edge j .left t
  let R := edge j .right t
  let I := opening j t '' (realPt '' Ioo L R)
  L < R ∧ I ⊆ unitCircle ∧
    ∀ i : j.d.a.Idx, cpt ((Fusion.r j.d).V i.val s + j.d.a.offset i) ∉ I

/-- **66.2**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, ∀ C F, let j := Tra.mk (fusedAt K w g u) C F
      j.valid → globalTime j 0 < Fusion.time j.d → ∀ t > 0, untouched j t

end Rep

/-! ### One traversal in local time -/

/-- A solution of the chordal equation of `W` on `[s,t]`. -/
def Flow (W : ℝ≥0 → ℝ) (s t : ℝ≥0) (X : ℝ → ℂ) : Prop := ∀ r ∈ Icc (s : ℝ) t,
  X r ≠ W r.toNNReal ∧ HasDerivWithinAt X (2 / (X r - W r.toNNReal)) (Icc (s : ℝ) t) r

/-- A real solution of the chordal equation of `W` on `[s,t]`, on the right of the driver. -/
def RFlow (W : ℝ≥0 → ℝ) (s t : ℝ≥0) (X : ℝ → ℝ) : Prop := ∀ r ∈ Icc (s : ℝ) t,
  W r.toNNReal < X r ∧ HasDerivWithinAt X (2 / (X r - W r.toNNReal)) (Icc (s : ℝ) t) r

/-- One traversal, read in the local capacity. -/
structure Loc (W L R : ℝ≥0 → ℝ) (w : Angle) (σ : ℝ≥0 → ℝ≥0) (G : ℝ≥0 → ℂ → ℂ) : Prop where
  driver : Continuous W
  gen : AllGen w
  clock : StrictMono σ
  clockC : Continuous σ
  cont : ∀ t, ContinuousOn (G t) {z | 0 ≤ z.im}
  diff : ∀ t, DifferentiableOn ℂ (G t) H
  inD : ∀ t, MapsTo (G t) H D
  tip : ∀ t, G t (W t) = cis (w (σ t))
  step : ∀ s t, s ≤ t → ∀ X : ℝ → ℂ, Flow W s t X → (∀ r ∈ Icc (s : ℝ) t, X r ∈ H) →
    G s (X s) = radialInv (RadSew.shiftW w (σ s)) (σ t - σ s) (G t (X t))
  circ : ∀ t, ∀ y ∈ Ioo (L t) (R t), G t y ∈ circle
  mid : ∀ t, W t ∈ Icc (L t) (R t)
  start : W 0 = 0 ∧ L 0 = 0 ∧ R 0 = 0
  right : ∀ s t, s ≤ t → ∀ X : ℝ → ℝ, RFlow W s t X → X t < R t → X s ≤ R s
  left : ∀ s t, s ≤ t → ∀ X : ℝ → ℝ, RFlow (fun r => -W r) s t X → X t < -L t → X s ≤ -L s

/-! ### The steps -/

/-- **No force is read between the edges.** -/
def CoreStep : Prop := ∀ (W L R : ℝ≥0 → ℝ) (w : Angle) (σ : ℝ≥0 → ℝ≥0) (G : ℝ≥0 → ℂ → ℂ), Loc W L R w σ G →
  ∀ v : Angle, ForceEq w v → ∀ t > 0, ∀ y ∈ Ioo (L t) (R t), G t y ≠ cis (w (σ t) + v (σ t))

/-- **A traversal as in 64.8 read in local capacity.** -/
def GrowStep : Prop := ∀ j : Tra, j.d.u ∈ H → AllGen (Fusion.r j.d).W → j.growth → ∃ W : ℝ≥0 → ℝ,
  Loc W (edge j .left) (edge j .right) (Fusion.r j.d).W (globalTime j) (fun t z => value (opening j t (pt z))) ∧
  ∀ t > 0, edge j .left t < edge j .right t ∧ ∀ y ∈ Ioo (edge j .left t) (edge j .right t), opening j t (realPt y) ∈ unitCircle

/-- **The marks of the word are forces of the global driver.** -/
def RadStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  AllGen (Fusion.r d).W ∧ ∀ i : d.a.Idx, ForceEq (Fusion.r d).W ((Fusion.r d).gap d.a i)

/-! ### The assembly -/

/-- **66.2 from the steps and 64.8.** -/
theorem statement_of_steps (h1 : CoreStep) (h2 : GrowStep) (h3 : RadStep) (h648 : N64_8Fin.Statement) : Statement := by
  intro K w u hK hw hu
  filter_upwards [h3 K w u hK hw hu, h648 K w u hK hw hu] with g g1 g2 C F
  intro j hv _ t ht
  obtain ⟨W, hL, hE⟩ := h2 j hu g1.1 (g2.2.2.2 C F hv)
  obtain ⟨e1, e2⟩ := hE t ht
  refine ⟨e1, ?_, fun i => ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact e2 y hy
  · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
    refine h1 _ _ _ _ _ _ hL _ (g1.2 i) t ht y hy ?_
    show value (opening j t (realPt y)) = _
    rw [he]
    show cis _ = cis _
    congr 1
    show _ = (Fusion.r j.d).W (globalTime j t) + ((Fusion.r j.d).V i.val (globalTime j t) + j.d.a.offset i - (Fusion.r j.d).W (globalTime j t))
    ring

end IGBlueprint.Lib.N66_2Fin
