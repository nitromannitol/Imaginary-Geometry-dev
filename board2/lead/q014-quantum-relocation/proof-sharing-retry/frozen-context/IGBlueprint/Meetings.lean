import IGBlueprint.Traversals

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Traversals and incident sectors, IG.tex 10972–11010.
The first passage a is the receiver. b is incoming. Short pieces
are always compared in their own order, without identifying times. -/

def PairLift (U : Set ℂ) (f : ℂ → ℂ) (L : ℂ → ℂ → ℝ) :=
  ContinuousOn (Function.uncurry L) {z | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2} ∧
  ∀ z ∈ U, ∀ w ∈ U, z ≠ w →
    ArgOf (L z w) ((f w - f z)/(w-z)) ∧ L z w = L w z

/-- The divided-difference lift is on distinct pairs. Existence is
equivalent to positive orientation for plane homeomorphisms. -/
structure Flattening where
  F : ℂ ≃ₜ ℂ
  L : ℂ → ℂ → ℝ

namespace Flattening

def straight (f : Flattening) (a : Passage) (s : ℝ) :=
  PairLift univ f.F f.L ∧ f.F (a.pos s) = 0 ∧
    ∃ N ∈ 𝓝 s, StrictMonoOn (fun t => (f.F (a.pos t)).re) N ∧
      ∀ t ∈ N, (f.F (a.pos t)).im = 0

def height (f : Flattening) (e : Side) (b : Passage) (u : ℝ) :=
  -e.sign * (f.F (b.pos u)).im

def fromSide (f : Flattening) (e : Side) (b : Passage) (t : ℝ) :=
  (∀ᶠ u in 𝓝[<] t, 0 ≤ f.height e b u) ∧ (∃ᶠ u in 𝓝[<] t, 0 < f.height e b u)

def toSide (f : Flattening) (e : Side) (b : Passage) (t : ℝ) :=
  (∀ᶠ u in 𝓝[>] t, 0 ≤ f.height e b u) ∧ (∃ᶠ u in 𝓝[>] t, 0 < f.height e b u)

def switched (f : Flattening) (e : Side) (b : Passage) (t : ℝ) :=
  (∃ᶠ u in 𝓝[<] t, 0 < f.height e b u) ∧
  (∃ᶠ u in 𝓝[>] t, 0 < f.height e.opp b u)

def angle (f : Flattening) (a : Passage) (s t : ℝ) :=
  a.arg s t + f.L (a.pos s) (a.pos t)

def halfArg (e : Side) (z : ℂ) := e.select (-(star z).arg) z.arg

/-- At a limiting contact the secant may be horizontal. On
the upper (resp. lower) closed half-plane use [0,π] (resp. [-π,0]). -/
def branches (f : Flattening) (e : Side) (a b : Passage) (s t : ℝ) (m n : ℤ) :=
  (∀ᶠ u in 𝓝[>] s, f.angle a s u = fullTurn*m) ∧
  (∀ᶠ u in 𝓝[<] t, f.angle b u t = halfArg e (-f.F (b.pos u)) + fullTurn*n)

def gap (f : Flattening) (e : Side) (a b : Passage) (k s t d : ℝ) :=
  ∃ m n : ℤ, f.branches e a b s t m n ∧
    d = b.offset - a.offset + ((n-m : ℤ) : ℝ)*period k

end Flattening

namespace Passage

def crossesAt (a b : Passage) (s t : ℝ) (e : Side) :=
  a.pairedAt b s t ∧ ∃ f : Flattening, f.straight a s ∧ f.switched e b t

def crossPairs (a b : Passage) :=
  {p : ℝ × ℝ | ∃ e, a.crossesAt b p.1 p.2 e}

def selfCrossings (a : Passage) := {p ∈ a.crossPairs a | p.1 < p.2}

def onSide (a b : Passage) (s t : ℝ) (e : Side) :=
  a.pairedAt b s t ∧ ∃ f : Flattening, f.straight a s ∧
    ∀ᶠ u in 𝓝 t, 0 ≤ f.height e b u

def noCommonNear (a b : Passage) (s t : ℝ) :=
  ∃ N ∈ 𝓝 s, ∃ V ∈ 𝓝 t, ∀ p ∈ N, ∀ q ∈ V, ¬ a.sameOut b p q

def signed (a b : Passage) (k s t : ℝ) (e : Side) (d : ℝ) :=
  a.pairedAt b s t ∧ ∃ f : Flattening,
    f.straight a s ∧ f.fromSide e b t ∧ f.gap e a b k s t d

def raises (a b : Passage) (k d : ℝ) :=
  ∃ j : ℤ, d = b.offset - a.offset + j*period k

def matchedOut (a b : Passage) (k s t : ℝ) :=
  ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ t < v ∧ a.agreesOn b k s u t v

def matchedIn (a b : Passage) (k s t : ℝ) :=
  ∃ u ∈ a.I, ∃ v ∈ b.I, u < s ∧ v < t ∧ a.agreesOn b k u s v t

def rule (a b : Passage) (k s t : ℝ) :=
  (∃ e d, a.signed b k s t e d) ∧
  (∀ e d, a.signed b k s t e d →
    let Δ := e.sign * d
    Δ ∈ Ioo (-π*chi k) (2*lam k - π*chi k) ∧
    a.raises b k d ∧
    (Δ < 0 ↔ a.crossesAt b s t e) ∧
    (Δ = 0 ↔ a.matchedOut b k s t) ∧
    (0 < Δ ↔ a.onSide b s t e ∧ a.noCommonNear b s t)) ∧
  ∀ e, a.crossesAt b s t e → ∃ d, a.signed b k s t e d ∧ e.sign*d ∈ Ioo (-π*chi k) 0

end Passage

end IGBlueprint
