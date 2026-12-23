import IGBlueprint.Lib.N69_1FinDefs
import IGBlueprint.Lib.N47_4FinDefs

/-!
# Node 69.1 with programs that reach their tests: definitions, for any dense alphabet

`Alph A`: the alphabet `A` is a countable dense set of strict angles. The definitions of `N69_1FinDefs` for the programs with angles in `A`; the case
`A = rationalAngles` gives back those of the node. New in `GapGood`: the programs which reach all their tests are dense on the chord of the gap.
`StrongA A`: 69.1 for the alphabet `A`, for one family `W`, with one more clause: the programs that reach their tests before `x` are dense in all of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.HitProgram (pending)
export IGBlueprint (commonInterior)
export IGBlueprint.Lib.N69_1Fin (Chart wallB runG wayG chordG Before held rayD)
export IGBlueprint.HitBook (reached)
export IGBlueprint (radialTarget)
export IGBlueprint (jointGraph)
export IGBlueprint.Lib.N47_2Fin (Open42_2)
export IGBlueprint.HitProgram (origin)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks)
export IGBlueprint.RoundCell (tracesGap)
export IGBlueprint (coverGraphs properProduct)
export IGBlueprint.Lib.N50_1Fin (Open66_3)

/-- The alphabets: countable dense sets of strict angles. -/
class Alph (A : Set ℝ) : Prop where
  count : A.Countable
  strict : A ⊆ strictAngles
  dense : strictAngles ⊆ closure A

/-- The programs with a last angle, all angles from the alphabet. -/
def Pool (A : Set ℝ) : Set HitProgram := {p | (p.letters ≠ [] ∧ ∀ θ ∈ p.letters, θ ∈ A) ∧ p.last.isSome}

/-- `HitProgram.dictionary` for the alphabet `A`. -/
def dicA (A : Set ℝ) (D : HitBook) : Set HitProgram :=
  {p | (p.letters ≠ [] ∧ ∀ θ ∈ p.letters, θ ∈ A) ∧ p.last.isSome ∧ p.avoids D (pt 0)}

theorem pool_rat : Pool rationalAngles = N69_1Fin.Pool := rfl
theorem dic_rat (D : HitBook) : dicA rationalAngles D = HitProgram.dictionary D := rfl

/-- The programs which are still whole when they come to the gap: the first test is inside the image. -/
def Fresh (A : Set ℝ) (D : HitBook) (F : SphereMap) : Set HitProgram :=
  {p ∈ dicA A D | ∀ i l, p.tests = i::l → pt '' D.tests i.2 ⊆ F '' half}

/-- **What is used about the programs in one gap.** -/
structure GapGood (A : Set ℝ) (D : HitBook) (K : ℝ) (F : SphereMap) (h : HField) : Prop where
  done : ∀ q ∈ Pool A, (runG D K F q h).state.done = true
  simple : ∀ q ∈ Pool A, (wayG D K F q h).Simple
  start : ∀ q ∈ Pool A, (wayG D K F q h).start = pt 0
  finish : ∀ q ∈ Pool A, (wayG D K F q h).finish = pole
  chord : ∀ q ∈ Pool A, (wayG D K F q h).trace ⊆ (chordG K h).trace
  half : (chordG K h).trace ⊆ closure half
  same : ∀ q ∈ Pool A, ∀ θ i l, q.tests = (θ,i)::l →
    Disjoint ((wayG D K F (held θ) h).map F).trace (pt '' D.tests i) ∨ Disjoint ((wayG D K F q h).map F).trace (pt '' D.tests i) →
      wayG D K F q h = wayG D K F (held θ) h
  dense : (chordG K h).trace ⊆ closure (⋃ q ∈ Fresh A D F, ⋃ (_ : reached D ((wayG D K F q h).map F) q.tests), (wayG D K F q h).trace)

/-- The cell of a gap which has all properties of `GapGood`. `Q` is a further almost sure property of the field. -/
structure Cell (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (Q : HField → Prop) (g : HField) (C : Chamber) (d : RoundCell) : Prop where
  valid : d.coverValid K w u (geometricBanks K w u g) C
  draws : tracesGap d K u C (fullLift K w u g) g
  data : d.b = wallB K
  good : GapGood A D K (coverDisk u ∘ d.f) (d.coverField K u g)
  typ : Q (d.coverField K u g)

/-- The curve `B` in the cover goes from the target to the contact `x` along the path of the angle `θ` of each gap between. -/
structure Threads (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (Q : HField → Prop) (θ : ℝ) (g : HField) (x : Sph) (B : Curve) : Prop where
  simple : B.Simple
  start : B.start = pt 0
  finish : B.finish = x
  trace : ∀ d : Chamber → RoundCell, (∀ C, Before (geometricBanks K w u g) C x → Cell A D K w u Q g C (d C)) →
    B.trace = {z ∈ (geometricBanks K w u g).contacts | (geometricBanks K w u g .left).precedes z x} ∪
      ⋃ C ∈ {C | Before (geometricBanks K w u g) C x},
        ((wayG D K (coverDisk u ∘ (d C).f) (held θ) ((d C).coverField K u g)).map (d C).f).trace

/-! ### The statement -/

/-- `precedingRead` for the alphabet `A`. -/
def precedingA (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) (x : Sph) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  (∀ p ∈ dicA A D,
    let T := W p
    let B := T.through {x}
    x ∈ T.trace ∧ B.start = pt 0 ∧ B.finish = x ∧
    (x ≠ pt 0 → B.Simple ∧ B.openTrace ⊆ half ∧
      ContinuousOn (coverDisk u) B.trace ∧
      (B.map (coverDisk u)).initialAgreement (origin p K w u g))) ∧
  ∀ C ∈ Z.disks, X.firstTime {x} ≤ C.first X →
    ∃ d : RoundCell, d.coverValid K w u Z C ∧ tracesGap d K u C X g ∧
      ∀ p ∈ dicA A D,
        let B := (W p).through {x}
        let q := pending p D u (B.through {C.leave})
        let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
        let v := q.result D (coverDisk u ∘ d.f) k c
        B.precedes C.leave C.enter ∧ v.state.done = true ∧
          B.between C.leave C.enter = v.state.past.map d.f

/-- `reachCommon` for the alphabet `A`. -/
def reachA (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  (∀ x ∈ commonInterior Z,
    (∀ p ∈ dicA A D, x ∈ (W p).trace) ∧
    closure (⋃ p ∈ dicA A D, ((W p).through {x}).trace) = (X.after (X.through {x})).trace) ∧
  ((∀ s, Disjoint (Z s).openTrace (frontier half)) →
    closure (⋃ x ∈ commonInterior Z, (X.after (X.through {x})).trace) = X.trace)

/-- **The programs that reach their tests before `x` are dense in all programs before `x`.** -/
def exhausts (A : Set ℝ) (D : HitBook) (u : ℂ) (W : HitProgram → Curve) (x : Sph) : Prop :=
  ∀ p ∈ dicA A D, ((W p).through {x}).trace ⊆ closure (⋃ q ∈ dicA A D,
    ⋃ (_ : reached D (((W q).through {x}).map (coverDisk u)) q.tests), ((W q).through {x}).trace)

/-- **69.1 for the alphabet `A`**, with the further clause, for one family `W`. -/
def StrongA (A : Set ℝ) : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∃ W, reachA A D K w u g W ∧
    ∀ x ∈ commonInterior (geometricBanks K w u g), precedingA A D K w u g W x ∧ exhausts A D u W x

theorem reach_rat {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {W : HitProgram → Curve} :
    reachA rationalAngles D K w u g W = N69_1Fin.reachCommon D K w u g W := rfl
theorem preceding_rat {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {W : HitProgram → Curve} {x : Sph} :
    precedingA rationalAngles D K w u g W x = N69_1Fin.precedingRead D K w u g W x := rfl

/-! ### Alphabets -/

theorem Alph.exists_mem (A : Set ℝ) [h : Alph A] : ∃ θ, θ ∈ A := by
  have h1 : π ∈ strictAngles := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact closure_nonempty_iff.1 ⟨_, h.dense h1⟩

/-- The alphabet of the node. -/
instance Alph.rat : Alph rationalAngles := by
  refine ⟨(countable_range _).mono inter_subset_right, inter_subset_left, fun θ hθ => ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h : θ ∈ Ioo (π / 2) (3 * π / 2) := hθ
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : θ < θ + ε) h.2)
  refine ⟨q, ⟨⟨h.1.trans hq1, hq2.trans_le (min_le_right _ _)⟩, q, rfl⟩, ?_⟩
  have h4 := hq2.trans_le (min_le_left _ _)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The mirrored alphabet. -/
instance Alph.mirror (A : Set ℝ) [h : Alph A] : Alph ((fun θ => 2 * π - θ) '' A) := by
  have hs : ∀ θ ∈ strictAngles, 2 * π - θ ∈ strictAngles := fun θ hθ => by
    have h1 : θ ∈ Ioo (π / 2) (3 * π / 2) := hθ
    show 2 * π - θ ∈ Ioo (π / 2) (3 * π / 2)
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨h.count.image _, ?_, fun θ hθ => ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩; exact hs θ (h.strict hθ)
  · have h1 := h.dense (hs θ hθ)
    have h2 := image_closure_subset_closure_image (f := fun θ : ℝ => 2 * π - θ) (by fun_prop) (mem_image_of_mem _ h1)
    simpa using h2

end IGBlueprint.Lib.N69_1Rch
