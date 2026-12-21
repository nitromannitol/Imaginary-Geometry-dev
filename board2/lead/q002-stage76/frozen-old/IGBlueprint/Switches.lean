import IGBlueprint.Walk
import IGBlueprint.Inherited

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A finite ordinary word in an active half-plane chart. As in
InteractingSLE.ExplState.launch retain the stopped driver, duration and
whether this was the lifetime. We include the trace and force images
in the observation. At an available tip both come from the driver.
The chart is composed in physical order, including at a boundary hit. -/

abbrev SwitchRecord := List (ℝ × Stage)
abbrev OwnTest := SwitchRecord → Stage → ℝ≥0∞

def Stage.readAt (a : Stage) (t : ℝ≥0) :=
  (a.W ∘ min t, fun s i => a.V s i ∘ min t, a.η ∘ min t,
    if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤)

def OwnTest.valid (T : OwnTest) :=
  Measurable (Function.uncurry T) ∧ ∀ r a b (t : ℝ≥0), Stage.readAt a t = b.readAt t →
    (T r a ≤ (t : ℝ≥0∞) ↔ T r b ≤ (t : ℝ≥0∞))

abbrev Switch := ℝ × OwnTest
def hold (θ : ℝ) : Switch := (θ,fun _ _ => ⊤)

structure SwitchState extends Cursor where
  last : ℝ
  record : SwitchRecord

namespace SwitchState

def start (k : ℝ) (b : Steps) (x : ℝ) (h : HField) : SwitchState :=
  ⟨⟨translate x,b.word k x 0,pullAdd hWin (fun z => z+x) (fun _ => 0) h,
      .const (realPt x),false⟩,0,[]⟩

/-- Store h unshifted. Only the weight word includes the last angle.
Add two zero-position labels even on a resumption of the same angle. -/
def turn (c : SwitchState) (k θ : ℝ) : Word :=
  let δ := (θ-c.last)*chi k/lam k
  ⟨(0,-δ)::c.w.left,(0,δ)::c.w.right⟩

def strand (c : SwitchState) (k θ : ℝ) :=
  sampleStage (k,c.turn k θ,shift c.h (θ*chi k))

def runs (c : SwitchState) (k θ : ℝ) :=
  c.done = false ∧ (c.turn k θ).ready

def advance (c : SwitchState) (k : ℝ) (i : Switch) (a : Stage) : SwitchState :=
  let τ := i.2 c.record a
  let d := min τ a.life
  let terminal := decide (a.life ≤ τ)
  if d = ⊤ then ⟨c.complete a.path,i.1,c.record ++ [(i.1,a)]⟩
  else
    let t := d.toNNReal
    ⟨⟨c.chart ∘ a.zipChart t,a.reword (c.turn k i.1) t,a.active k c.h t,
      c.past.join ((a.segment t).map c.chart),terminal⟩, i.1,
      c.record ++ [(i.1,RootData.stopped a t)]⟩

/-- GW2. A failed launch is a threshold at time zero. -/
def step (k : ℝ) (c : SwitchState) (i : Switch) :=
  if c.runs k i.1 then c.advance k i (c.strand k i.1) else {c with done := true}

def run (c : SwitchState) (k : ℝ) (p : List Switch) := p.foldl (step k) c

def available (c : SwitchState) (k : ℝ) (i : Switch) :=
  let a := c.strand k i.1
  let s := i.2 c.record a
  c.runs k i.1 ∧ 0 < s ∧ s < a.life ∧ a.η s.toNNReal ∈ H

def interior (c : SwitchState) (k : ℝ) (p : List Switch) :=
  ∀ u i v, p = u ++ i::v → v ≠ [] →
    let d := c.run k u
    d.runs k i.1 →
      i.2 d.record (d.strand k i.1) < (d.strand k i.1).life →
        d.available k i

/-- Only an open exposed bank of the earlier pieces counts. A transported
vertex and an original real interval are not such a bank. -/
def protectedAt (c : SwitchState) (k θ : ℝ) :=
  ∀ s : Side, ∀ x ∈ s.ray, x ∉ (c.turn k θ).sites s →
    c.chart (realPt x) ∈ half ∩ c.past.trace → avoid k ≤ (c.turn k θ).cum s |x|

def protects (c : SwitchState) (k : ℝ) (p : List Switch) :=
  ∀ u i v, p = u ++ i::v → let d := c.run k u
                           d.done = false → d.protectedAt k i.1

end SwitchState

/-- The dictionary can depend on the outgoing angle and on the
whole list of retained data, even for earlier cuts on this strand. -/
abbrev ChordDictionary := ℝ → ℕ → OwnTest

namespace ChordDictionary

def letters (D : ChordDictionary) (A : Set ℝ) : Set Switch :=
  {i | i.1 ∈ A ∧ ∃ n, i.2 = D i.1 n}

def valid (D : ChordDictionary) (A : Set ℝ) :=
  ∀ θ ∈ A, ∀ n, (D θ n).valid

def fullAt (D : ChordDictionary) (c : SwitchState) (k θ : ℝ) :=
  let a := c.strand k θ
  c.runs k θ → ∀ u v : ℝ≥0∞, u < v → v ≤ a.life →
    ∃ n, D θ n c.record a ∈ Ioo u v ∧ c.available k (θ,D θ n)

def dense (D : ChordDictionary) (c : SwitchState) (k : ℝ) (A : Set ℝ) :=
  ∀ p : List Switch, (∀ i ∈ p, i ∈ D.letters A) →
    (∀ u i v, p = u ++ i::v → (c.run k u).available k i) →
      ∀ θ ∈ A, D.fullAt (c.run k p) k θ

def programs (D : ChordDictionary) (A : Set ℝ) :=
  {p | ∃ (u : List Switch), (∀ i ∈ u, i ∈ D.letters A) ∧ ∃ θ ∈ A, p = u ++ [hold θ]}

end ChordDictionary

def ordinaryRanges (c : SwitchState) (k : ℝ) (C : Set (List Switch)) : Region :=
  closure {z | ∃ p ∈ C, c.interior k p ∧ z ∈ (c.run k p).past.trace}

end IGBlueprint
