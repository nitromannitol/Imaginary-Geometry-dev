import IGBlueprint.S37TwoData
import IGBlueprint.S04Local

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Preterminal half-plane graphs. A Stage is used only strictly
before its lifetime. Nothing is prescribed about a terminal limit
at a singular part of the original boundary. -/

def reflectsOn (I : Set ℝ) (u : ℂ → ℝ) :=
  ∀ x ∈ I, ∃ r : ℝ, 0 < r ∧ oddAcross r (fun z => u (z+x))

def awayEnergy (A : Set ℝ) (u : ℂ → ℝ) :=
  ∃ ψ, plateau (Complex.ofReal '' A) ⊤ ψ 1 ∧
    dirichletMember hWin (fun z => (1-ψ z)*u z)

structure RootData where
  k : ℝ
  l : ℝ
  r : ℝ
  I : Set ℝ
deriving Inhabited

namespace RootData

def word (d : RootData) := Word.adjacent d.l d.r

def valid (d : RootData) (u : ℂ → ℝ) :=
  flowing d.k ∧ IsOpen d.I ∧ OrdConnected d.I ∧ 0 ∈ d.I ∧
  -2 < d.l ∧ -2 < d.r ∧ Harmonic H u ∧ reflectsOn d.I (u - d.word.mean d.k)

def region (d : RootData) := H ∪ Complex.ofReal '' d.I

def crosses (_d : RootData) (a : Stage) (B : Cap) :=
  ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ B.edge.trace

def exit (a : Stage) (B : Cap) := sInf {s | pt (a.η s) ∈ B.edge.trace}

def edge (_d : RootData) (a : Stage) (B : Cap) := a.segment (exit a B)

def stopped (a : Stage) (s : ℝ≥0) : Stage :=
  ⟨⟨a.toDrive.stopW s,fun e j => a.V e j ∘ min s, s⟩,a.η ∘ min s⟩

def trace (d : RootData) (a : Stage) :=
  0 < a.life ∧ a.η 0 = 0 ∧ a.W 0 = 0 ∧
  a.toDrive.transports d.word ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
    (stopped a t).generated ∧ (stopped a t).toDrive.frozen d.word ∧ a.η t ∈ d.region) ∧
  ∀ B : Cap, B.valid → B.flat ⊆ d.I → d.crosses a B

def span (a : Stage) (s : ℝ≥0) :=
  Icc (a.V .left 0 s - a.W s) (a.V .right 0 s - a.W s)

/-- M is the harmonic mean after mapping to H. The new word
has its two jumps at the transported root marks. -/
def carried (d : RootData) (u : ℂ → ℝ) (a : Stage) (s : ℝ≥0) (M : ℂ → ℝ) :=
  let v := hvalue (a.active d.k (regular hWin u) s)
  Harmonic H M ∧ reflectsOn (span a s) (M - (a.reword d.word s).mean d.k) ∧
    awayEnergy (span a s) (M-v)

def history (a : Stage) (t : ℝ≥0) :=
  (a.η ∘ min t, if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤)

def kernel (d : RootData) (u : ℂ → ℝ) (G : HField → Stage) :=
  let P := gffLaw hWin u
  ∀ S : Stage → ℝ≥0, RecordStop (P.map G) history S →
    let Q := P.restrict {h | (↑(S (G h)) : ℝ≥0∞) < (G h).life}
    let Z := fun h => stopped (G h) (S (G h))
    Recovers Q (fun h => (S (G h),history (G h) (S (G h)))) Z ∧
    ∃ M : Stage → ℂ → ℝ, (∀ᵐ a ∂Q.map Z, d.carried u a a.life.toNNReal (M a)) ∧
      Given Q Z (fun h => (G h).active d.k h (S (G h)))
        (fun a => gffLaw hWin (M a))

def localLaw (d : RootData) (u : ℂ → ℝ) (G : HField → Stage) (N : Nest) :=
  (gffLaw hWin u).map fun h => (d.edge (G h) N.inner,restrictField N.middle.inside h)

def reference (d : RootData) (N : Nest) :=
  (paired d.k d.word).map fun x =>
    (x.1.through N.inner.edge.trace,restrictField N.middle.inside x.2)

def graph (d : RootData) (u : ℂ → ℝ) (G : HField → Stage) :=
  Measurable G ∧ (∀ᵐ h ∂gffLaw hWin u, d.trace (G h)) ∧ d.kernel u G ∧
  ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I →
    Equivalent (d.localLaw u G N) (d.reference N) ∧
      Recovers (d.reference N) Prod.snd Prod.fst

def version (d : RootData) (u : ℂ → ℝ) := Classical.epsilon (d.graph u)

end RootData

end IGBlueprint
