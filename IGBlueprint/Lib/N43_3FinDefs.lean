import IGBlueprint.Lib.Stm43_2
import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.Stm43_3
import IGBlueprint.S43MatchingData
import IGBlueprint.Lib.N43_2FinDefs

/-!
# Node 43.3: the statement with a free mirrored field, and the steps

In our frozen copy `flipField` returns one fixed field, so 43.3 is false there. The repository of the other group has the
repaired `flipField`. All definitions of 43.3 which read `flipField` are repeated here with the mirrored field `F` as a
parameter; the text is otherwise that of `HighSlit.lean`, `HighCodes.lean` and `S43Matching.lean`. `Statement F` is the
statement of 43.3; `statement_frozen` checks that `Statement flipField` is the frozen text. The target is `Statement flip`,
and `flip` is word for word the `flipField` of the other group.

Steps (each stands alone):
* `VertexStep`: the first landing is not at a break and not at the pole;
* `InnerStep`: the first arc is simple and inside the half-plane up to its landing;
* `GapStep`: the gap at the first landing, and which cumulatives are possible at a wrong landing (from 27.6);
* `MirrorStep`, `ExchangeStep`: the ray in the mirrored and in the exchanged field;
* `PositiveStep`: the second stage after a wrong landing of the positive colour with negative cumulative. It follows from
  `SlitStep` (deterministic), `RestartStep` (the field in the slit, given the ray), `ChordStep` (the chord of the outgoing
  word) and `JoinStep` (deterministic);
* `MeasStep`: the two arms are measurable functions of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint

/-! ### The definitions of 43.3 with a free mirrored field -/

/-- Word for word the `flipField` of the other group. -/
def flip (h : HField) : HField :=
  Classical.epsilon fun G : HField => ∀ φ : Test hWin,
    G φ = -h (asTest hWin (fun z => φ (-star z)))

section Param

variable (F : HField → HField)

def mirrored (a : ArmInput) : ArmInput :=
  ⟨a.K,a.w.swap,-star a.z,F a.h⟩

def exchangedPositive (a : ArmInput) := mirrored F a.reversed

def asLeft (a : ArmInput) (s : Side) := s.select a (mirrored F a)

def launch (a : ArmInput) (s : Side) :=
  let b := asLeft F a s
  if b.large then exchangedPositive F b else b

def restore (a : ArmInput) (s : Side) : SphereMap :=
  ArmInput.flipMap s ∘ if (asLeft F a s).large then antiExchange else id

def arm (a : ArmInput) (s : Side) : MatchedArm :=
  let g := a.contactGap s
  let i := a.incoming s
  let c := a.initial s
  if a.land s ∈ s.ray then ⟨i,g,none,c,g⟩ else
    let b := launch F a s
    let l := b.slit
    let z := c.join ((l.tail b).map (restore F a s))
    ⟨i,g,some (l.word b,l.second b),z,-a.w.cum s |(value z.finish).re| * lam a.K⟩

def reentry (a : ArmInput) (s : Side) :=
  let b := launch F a s
  let l := b.slit
  let y := l.stage b
  let t := l.hit b
  let x := (y.η t).re
  b.wrong ∧ b.w.cum .right b.x < 0 ∧ b.first.map (restore F a s) = a.initial s ∧
    l.valid b ∧ (l.steps b).valid ∧ (l.word b).ready ∧
    IsLeast (l.matchTimes b) t ∧ 0 < t ∧ l.q < x ∧
    lam a.k-period a.k-(1+l.cum b x)*lam a.k =
      if (asLeft F a s).large then -crit a.K*lam a.K-(arm F a s).finalGap else (arm F a s).finalGap

def atLanding (a : ArmInput) (s : Side) :=
  let i := a.incoming s
  let x := a.land s
  let v := Passage.ray hWin a.z i a.k s.θ
  let e := s.opp
  Ray.closedAt hWin a.z i (a.initial s) ∧ (a.initial s).finish = realPt x ∧
  v.wallGap a.k x (a.b.value x) e (e.sign*a.contactGap s) ∧
    (x ∈ s.ray ∨ x ∈ s.opp.ray ∧ (a.w.cum s.opp |x| < 0 ∨
      crit a.K < a.w.cum s.opp |x|) ∧ reentry F a s)

def matchesShore (a : ArmInput) (s : Side) (extra : Finset ℝ) :=
  let c := (arm F a s).path
  atLanding F a s ∧ c.Simple ∧ c.start = pt a.z ∧ c.finish ∈ s.physicalRay ∧
  c.openTrace ⊆ half ∪ s.opp.physicalRay ∧
  Disjoint c.trace (insert pole (realPt '' (a.w.breaks ∪ extra : Finset ℝ)))

def arms (a : ArmInput) := (arm F a Side.left,arm F a Side.right)

def matchingPair (K : ℝ) (w : Word) (z : ℂ) (g : HField) :=
  arms F (atLabel K w z g)

def exchangesCode (a : ArmInput) (s : Side) :=
  let b := a.reversed
  let r := arm F b s.opp
  let c := arm F a s
  (a.initial s).map exchange = b.initial s.opp ∧
    c.path.map exchange = r.path ∧ c.restart.isSome = r.restart.isSome ∧
    c.gap+r.gap = -crit a.K*lam a.K ∧ c.finalGap+r.finalGap = -crit a.K*lam a.K

/-- The statement of 43.3. -/
def Statement : Prop :=
  ∀ (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap) (z : ℂ)
    (extra : Finset ℝ) (_hK : 8 ≤ K) (_hw : w.twoEnded K) (_hz : z ∈ H)
    (_hb : Bornology.IsBounded (points U)) (_hf : StripChart f (onSphere U) a b),
    let P := w.field K
    let j := w.complement K
    j.twoEnded K ∧ HasLawOn P (exchangeSigned K) (j.field K) ∧
    Recovers P id (matchingPair F K w z) ∧
    (∀ s : Side, HalfVersion (dual K) s.θ (w.unsigned K) z
      (halfRay (dual K) s.θ (w.unsigned K) z)) ∧
    ∀ᵐ g ∂P, ∀ s : Side,
      let d := atLabel K w z g
      let c := (arm F d s).path.map f
      matchesShore F d s extra ∧ exchangesCode F d s ∧
        c.Simple ∧ c.start = f (pt z) ∧ c.finish ∈ bank f s

end Param

/-- With the frozen `flipField` this is the frozen text of 43.3. -/
theorem statement_frozen : Statement flipField ↔ IGBlueprint.Lib.Stm.n43_3 := Iff.rfl

/-! ### The open inputs -/

def Frozen27_6 : Prop := IGBlueprint.Lib.Stm.n27_6
def Frozen43_2 : Prop := IGBlueprint.Lib.Stm.n43_2

/-! ### The first landing -/

/-- The input in the field `h` of the unsigned heights. -/
def inp (K : ℝ) (w : Word) (z : ℂ) (h : HField) : ArmInput := ⟨K, w, z, h⟩

/-- **The first landing is not at a break and not at the pole.** -/
def VertexStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H → ∀ s : Side,
    ∀ᵐ h ∂(w.unsigned K).law, ((inp K w z h).initial s).finish ∉ insert pole (realPt '' (w.breaks : Set ℝ))

/-- **The first arc is simple** and stays in the half-plane before its landing. -/
def InnerStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ), 0 < k → k ≤ 2 → b.valid → z ∈ H →
    ∀ᵐ h ∂b.law, (halfPath k θ b z h).Simple ∧ (halfPath k θ b z h).openTrace ⊆ half

/-- **The gap at the first landing.** -/
def GapStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H → ∀ s : Side,
    ∀ᵐ h ∂(w.unsigned K).law, let a := inp K w z h
      ∀ x : ℝ, x ∉ w.breaks → (a.initial s).finish = realPt x →
        (Passage.ray hWin z (a.incoming s) a.k s.θ).wallGap a.k x (a.b.value x) s.opp (s.opp.sign * a.contactGap s) ∧
        (x ∈ s.opp.ray → w.cum s.opp |x| < 0 ∨ crit K < w.cum s.opp |x|)

/-! ### Two symmetries of the rays -/

/-- **The ray in the mirrored field** is the mirrored ray. -/
def MirrorStep : Prop :=
  ∀ (k θ : ℝ) (b b' : Steps) (z : ℂ), flowing k → b.valid → b'.valid → z ∈ H →
    (∀ x, -x ∈ b'.changes ↔ x ∈ b.changes) → (∀ x ∉ b.changes, b'.value (-x) = -b.value x) →
    ∀ᵐ h ∂b.law, halfPath k (-θ) b' (-star z) (flip h) = (halfPath k θ b z h).map mirror

/-- **The ray in the exchanged field** is the exchanged ray, at the angles `θ + π` and `θ - π`. -/
def ExchangeStep : Prop :=
  ∀ (k θ θ' : ℝ) (b b' : Steps) (z : ℂ), flowing k → b.valid → b'.valid → z ∈ H →
    (θ' = θ + π ∨ θ' = θ - π) → (0 : ℝ) ∈ b.changes → (0 : ℝ) ∈ b'.changes →
    (∀ x ≠ 0, -x⁻¹ ∈ b'.changes ↔ x ∈ b.changes) →
    (∀ x ∉ b.changes, b'.value (-x⁻¹) = b.value x + (if x < 0 then -1 else 1) * (period k / 2)) →
    ∀ᵐ h ∂b.law, halfPath k θ' b' (-z⁻¹) (exchangeField k h) = (halfPath k θ b z h).map exchange

/-! ### The second stage -/

/-- The positive colour has landed on the wrong shore at a point of negative cumulative. -/
def Wrong (a : ArmInput) : Prop := a.wrong ∧ a.w.cum .right a.x < 0

/-- What the second stage does: the slit chart exists, the stage reaches the matching interval at a regular first time,
and the whole arc is a simple arc to the matching shore. -/
structure Second (a : ArmInput) (extra : Finset ℝ) : Prop where
  valid : a.slit.valid a
  steps : (a.slit.steps a).valid
  ready : (a.slit.word a).ready
  least : IsLeast (a.slit.matchTimes a) (a.slit.hit a)
  pos : 0 < a.slit.hit a
  beyond : a.slit.q < ((a.slit.stage a).η (a.slit.hit a)).re
  start : (a.slit.tail a).start = a.first.finish
  finish : (a.slit.tail a).finish = realPt (a.slit.realAt ((a.slit.stage a).η (a.slit.hit a)).re)
  shore : a.slit.realAt ((a.slit.stage a).η (a.slit.hit a)).re < 0
  simple : (a.first.join (a.slit.tail a)).Simple
  inside : (a.first.join (a.slit.tail a)).openTrace ⊆ half ∪ Side.right.physicalRay
  avoids : Disjoint (a.first.join (a.slit.tail a)).trace (insert pole (realPt '' (a.w.breaks ∪ extra : Finset ℝ)))

/-- **The second stage after a wrong landing of the positive colour.** -/
def PositiveStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ) (extra : Finset ℝ), 8 ≤ K → w.twoEnded K → z ∈ H →
    ∀ᵐ h ∂(w.unsigned K).law, Wrong (inp K w z h) → Second (inp K w z h) extra

/-- A first arc which is simple and lands on the wrong shore, away from the breaks. -/
structure Arc (a : ArmInput) : Prop where
  seed : a.z ∈ H
  start : a.first.start = pt a.z
  finish : a.first.finish = realPt a.x
  simple : a.first.Simple
  inside : a.first.openTrace ⊆ half
  pos : 0 < a.x
  off : a.x ∉ a.w.breaks

/-- **The slit chart** (deterministic). -/
def SlitStep : Prop := ∀ a : ArmInput, Arc a → ∃ l : ArmSlit, l.valid a

/-- **The field in the slit, given the first arc**, has the heights of the outgoing word. -/
def RestartStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H →
    let k := dual K
    let R := halfRay k (Side.θ .left) (w.unsigned K) z
    let P := (w.unsigned K).law.restrict {h | Wrong (inp K w z h)}
    ∃ (W : Ray → Word) (T : Ray → ArmSlit), Given P R (fun h => (T (R h)).actual (inp K w z h)) (fun γ => (W γ).field k) ∧
      ∀ᵐ h ∂P, T (R h) = (inp K w z h).slit ∧ W (R h) = (inp K w z h).slit.word (inp K w z h)

/-- What the chord of the outgoing word does before it reaches the interval beyond `q`. The points of `S` are avoided. -/
structure Reaches (y : Stage) (m q : ℝ) (S : Finset ℝ) (t : ℝ≥0) : Prop where
  least : IsLeast {t : ℝ≥0 | (t : ℝ≥0∞) ≤ y.life ∧ y.η t ∈ Complex.ofReal '' Ici q} t
  pos : 0 < t
  beyond : q < (y.η t).re
  zero : y.η 0 = 0
  cont : Continuous y.η
  inj : InjOn y.η (Icc 0 t)
  before : ∀ s ∈ Ioo 0 t, y.η s ∈ H ∨ ∃ x : ℝ, y.η s = x ∧ (x < 0 ∨ x ∈ Ioo m q)
  avoids : ∀ s ∈ Icc 0 t, 0 < s → ∀ x ∈ S, y.η s ≠ (x : ℂ)

/-- **The chord of the outgoing word** reaches the matching interval. -/
def ChordStep : Prop :=
  ∀ (a : ArmInput) (l : ArmSlit) (S : Finset ℝ), 8 ≤ a.K → a.w.twoEnded a.K → Arc a → l.valid a → a.w.cum .right a.x < 0 →
    (l.steps a).valid ∧ (l.word a).ready ∧
      ∀ᵐ y ∂stageLaw a.k (l.word a), ∃ t, Reaches y (l.M l.other) l.q S t

/-- **The two arcs together** (deterministic). -/
def JoinStep : Prop :=
  ∀ (a : ArmInput) (extra : Finset ℝ), 8 ≤ a.K → Arc a → a.x ∉ extra → a.slit.valid a →
    (a.slit.steps a).valid → (a.slit.word a).ready → ∃ S : Finset ℝ, ∀ t,
      Reaches (a.slit.stage a) (a.slit.M a.slit.other) a.slit.q S t → Second a extra

/-! ### Measurability -/

/-- **The two arms are functions of the field.** -/
def MeasStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H →
    AEMeasurable (matchingPair flip K w z) (w.field K)

end IGBlueprint.Lib.N43_3Fin
