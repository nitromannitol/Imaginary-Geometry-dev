import IGBlueprint.Lib.N11_4SdmPar
import IGBlueprint.Lib.N11_4SgcTop

/-! # Node 11.4, the middle of a walk: `ChainPart` cut into parts (words)

The walk is the picture of a pass along the wall `w` in the chart `φ` (`Bd`, from `envStep`). A state (`Live`) is a cursor of the pass whose path is the path
so far: at the start of a stroke (`launch`), or in the first stroke at the second gate of a boxed end (`fresh`; the words `Under` for the strand `frs Φ`,
whose far box is the one at the first end, with the second gate as gate). `leg`: the way along the flank. The parts are in `N11_4SchPar`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see Rule wal rdg ded wnd core Way Sofar Over)
open IGBlueprint.Lib.N11_4Sdg (Under BedOf Cht sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before ThinAt)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open IGBlueprint.Lib.N11_4Strokes (upLaw)
open Strand (Based)

variable {A : Scheme}

/-! ### The second gate at the first end as a far gate -/

/-- The box `B` in other coordinates: its gate `v` is the gate `w` of `B`. -/
def shBox (B : EndBox) : EndBox := ⟨fun z => B.F ⟨2 + z.re/2, z.im⟩⟩

/-- The strand whose far box is the box at the first end, with its second gate as the gate. -/
def frs (Φ : Strand A) : Strand A :=
  { Φ with J₁ := { Φ.J₀ with edge := fun h s => { Φ.J₀.edge h s with box := shBox (Φ.J₀.edge h s).box } }, D₁ := Φ.D₀ }

/-! ### The flank -/

/-- The point of the flank with the parameter `r`. -/
def fp (t : Side) (φ : SphereMap) (r : ℝ) : Sph := φ (realPt (t.sign * r))

/-- The way along the flank from `r` to `r'`. -/
def leg (t : Side) (φ : SphereMap) (r r' : ℝ) : Curve := (linePiece (t.sign * r) (t.sign * r')).map φ

section
variable (Φ : Strand A) (w : Wall) (φ : SphereMap)

/-- From `r` the pass follows the flank up to `r'`: there a stroke begins, or it is at the first gate of the other end. -/
structure Stop (r r' : ℝ) : Prop where
  le : r ≤ r'
  mem : 0 < w.val r' ∨ fp (sd Φ) φ r' ∈ Φ.V Φ.b
  first : ∀ q, r ≤ q → q < r' → w.val q ≤ 0 ∧ fp (sd Φ) φ q ∉ Φ.V Φ.b

/-- The pass beside `x` (and `y`): the wall has at most `n` marks, values up to `B`, and off its marks the values which the flank tells. -/
structure Bd (n : ℕ) (B : ℝ) (x y : Curve) : Prop where
  bed : BedOf Φ x y w φ
  bdd : w.bounded n B
  read : ∀ r : ℝ, 0 < r → (∀ i, r ≠ w.pos i) → w.val r = rdg Φ (fp (sd Φ) φ r) + 2

/-! ### The states -/

/-- What `Ready.launch` asks of the path. -/
structure Far (y : Curve) (u : Curve × Curve) (m : Curve) : Prop where
  fin : m.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b
  sofar : Sofar Φ y u m
  off : Disjoint m.trace (core Φ Φ.b)

/-- The paths after which one draws on: the point on the box, or the start of a later stroke in a walk which can still become an arc. -/
def Keep (y : Curve) (u : Curve × Curve) (m : Curve) : Prop := (Boxed Φ.i Φ.a Φ.u ∧ m = Curve.const u.1.finish) ∨ Far Φ y u m

/-- The path is the one of a cursor of the pass. -/
def Rests (P : Curve) : Prop := ∃ c, N11_4Sdg.Runs Φ.k (sd Φ) w c ∧ strokePath φ c = P

/-- **A state of the walk.** -/
structure Live (x y : Curve) (u : Curve × Curve) (m : Curve) (z : Pt) : Prop where
  env : z.x = x ∧ z.y = y ∧ z.u = u ∧ z.m = m
  way : Way Φ x y u m
  /-- the path begins where the crossing ends -/
  link : m.start = u.1.finish
  /-- no stroke runs along the wall near a boxed end -/
  thin : Boxed Φ.i Φ.a Φ.u → ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (N11_4Sda.way u m)
  mode : (z.μ = .fresh ∧ Boxed Φ.i Φ.a Φ.u ∧ m = Curve.const u.1.finish ∧ ∃ c z' b, Under (sd Φ) w φ (frs Φ) (N11_4Sda.way u m) c z' b z.d) ∨
    (z.μ = .launch ∧ ¬(Boxed Φ.i Φ.a Φ.u ∧ m = Curve.const u.1.finish) ∧ Far Φ y u m ∧ ∃ c, N11_4Sdg.Runs Φ.k (sd Φ) w c ∧ c.w.ready ∧ strokePath φ c = N11_4Sda.way u m ∧ z.d = tidyData φ c)

end

section
variable (Φ : Strand A)

/-- The clauses of `N11_4Sdm.Stroke` which do not see the domain. -/
structure Cut (x y : Curve) (u : Curve × Curve) (m σ : Curve) : Prop where
  simple : σ.Simple
  start : σ.start = m.finish
  mid : Disjoint σ.trace x.openTrace
  meet : σ.trace ∩ ((way u m).through {m.finish}).trace ⊆ {σ.start}
  first : σ.trace ∩ (Φ.V Φ.b ∪ (wal Φ y ∩ (ded Φ y \ {σ.start}))) ⊆ {σ.finish}
  sofar : Sofar Φ y u (m.join σ)
  stop : (Boxed Φ.i Φ.b Φ.u ∧ σ.finish ∈ Φ.V Φ.b ∧ Φ.Mid y (way u (m.join σ)) ∧ Φ.arc (way u (m.join σ)) = m.join σ) ∨
    (σ.finish ∈ wal Φ y ∧ σ.finish ∈ ded Φ y ∧ σ.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧ Disjoint σ.trace (core Φ Φ.b))

/-- The paths of the rule `r` in the environment `y`, after `n` strokes. -/
inductive Hist (r : Rule Ref) (y : Env) : ℕ → Curve → Prop
  | zero : Hist r y 0 (r.ini (see y))
  | succ (n : ℕ) (m σ : Curve) : Hist r y n m → m.finish ∉ Φ.V Φ.b → Keep Φ (resY Φ.i y.1) y.2 m → Cut Φ (resX y.1) (resY Φ.i y.1) y.2 m σ →
      Hist r y (n + 1) (r.nx ((see y, m), σ))

/-! ### The families -/

/-- The wall and the chart for almost every environment. -/
structure Fam (n : ℕ) (B : ℝ) (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap) (f : View × Sph → Sph) : Prop where
  ana : Ana G
  mw : Measurable w
  mf : Measurable f
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (x, y) ∈ G ∧ Φ.run x y = (upLaw Φ.k (sd Φ) (w (Φ.view x y))).map fun c => c.map (φ (Φ.view x y))
  bed : ∀ v ∈ goodV Φ G, Bd Φ (w v) (φ v) n B (resX v) (resY Φ.i v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half)

variable (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap)

/-- `z` is a state of the walk in the environment `q.1` with the path `q.2`. -/
def LiveAt (q : Env × Curve) (z : Pt) : Prop := Live Φ (w q.1.1) (φ q.1.1) (resX q.1.1) (resY Φ.i q.1.1) q.1.2 q.2 z

/-- The points at which there is a state. -/
def liveS : Set (Env × Curve) := {q | q.1.1 ∈ goodV Φ G ∧ ∃ z, LiveAt Φ w φ q z}

/-- The environments: at a boxed end the first stroke is under way at the second gate; at any other end the walk has followed the flank up to its first
point at the gate. -/
def envS : Set Env := {y | y.1 ∈ goodV Φ G ∧ (Boxed Φ.i Φ.a Φ.u → (y, Curve.const y.2.1.finish) ∈ liveS Φ G w φ) ∧
  (¬Boxed Φ.i Φ.a Φ.u → ∃ r : ℝ, 0 ≤ r ∧ fp (sd Φ) (φ y.1) r ∈ Φ.W Φ.a ∧ (∀ q, 0 ≤ q → q < r → fp (sd Φ) (φ y.1) q ∉ Φ.W Φ.a) ∧
    Φ.front (leg (sd Φ) (φ y.1) 0 r) = y.2)}

/-- **The rule of the walk**, read from what the reference sees. `F`: the paths which are arcs. -/
structure RuleOK (r : Rule Ref) (F : Set (Ref × Curve)) : Prop where
  mF : MeasurableSet F
  disj : ∀ z ∈ F, z ∉ r.Lv
  box : Boxed Φ.i Φ.a Φ.u → ∀ y : Env, r.ini (see y) = Curve.const y.2.1.finish
  free : ¬Boxed Φ.i Φ.a Φ.u → ∀ y ∈ envS Φ G w φ, ∀ r₀, 0 ≤ r₀ → fp (sd Φ) (φ y.1) r₀ ∈ Φ.W Φ.a →
    (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) (φ y.1) q ∉ Φ.W Φ.a) → ∃ r₁, Stop Φ (w y.1) (φ y.1) r₀ r₁ ∧ r.ini (see y) = leg (sd Φ) (φ y.1) r₀ r₁
  gate : ∀ y ∈ envS Φ G w φ, ∀ m σ, σ.finish ∈ Φ.V Φ.b → r.nx ((see y, m), σ) = m.join σ
  foot : ∀ y ∈ envS Φ G w φ, ∀ m σ, σ.finish ∈ wal Φ (resY Φ.i y.1) → σ.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b → ∃ r₀ r₁, 0 ≤ r₀ ∧
    fp (sd Φ) (φ y.1) r₀ = σ.finish ∧ Stop Φ (w y.1) (φ y.1) r₀ r₁ ∧ r.nx ((see y, m), σ) = (m.join σ).join (leg (sd Φ) (φ y.1) r₀ r₁)
  live : ∀ y ∈ envS Φ G w φ, ∀ n m, Hist Φ r y n m → ((see y, m) ∈ r.Lv ↔ m.finish ∉ Φ.V Φ.b ∧ Keep Φ (resY Φ.i y.1) y.2 m)
  arcs : ∀ y ∈ envS Φ G w φ, ∀ n m, Hist Φ r y n m → ((see y, m) ∈ F ↔ Over Φ (resY Φ.i y.1) y.2 m)

/-- The live points of the rule. -/
def ptS (r : Rule Ref) : Set (Env × Curve) := {q | q ∈ liveS Φ G w φ ∧ q.1 ∈ envS Φ G w φ ∧ (see q.1, q.2) ∈ r.Lv ∧ ∃ n, Hist Φ r q.1 n q.2}

/-- The strokes after which the walk is at a gate of the other box or at the end of a whole stroke of the pass. -/
structure Whole (z : Env × Curve) (σ : Curve) : Prop where
  rest : σ.finish ∈ Φ.V Φ.b ∨ Rests Φ (w z.1.1) (φ z.1.1) (way z.1.2 (z.2.join σ))
  thin : Boxed Φ.i Φ.a Φ.u → ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (way z.1.2 (z.2.join σ))

end

end IGBlueprint.Lib.N11_4Sch
